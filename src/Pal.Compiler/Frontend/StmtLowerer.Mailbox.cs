using System.Collections.Immutable;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Pal.Compiler.Ir;

namespace Pal.Compiler.Frontend;

/// <summary>
/// §36. Mailboxes. Each construct has one statement form, translated whole (R36.2):
/// <c>var (w, r) = Mailbox.Create&lt;T&gt;(n);</c>, <c>w.Post(x);</c>, <c>w.Complete();</c> and
/// <c>while (r.Receive(out var m)) S</c>. Every other use of a mailbox member is refused here.
/// </summary>
public sealed partial class StmtLowerer
{
    /// <summary>
    /// R36.2. A mailbox statement, a refused use of a mailbox member in statement position,
    /// or null when the statement has nothing to do with mailboxes.
    /// </summary>
    private IrStmt? MailboxStatement(ExpressionStatementSyntax node, IrLoc loc)
    {
        // var (writer, reader) = Mailbox.Create<T>(capacity);
        if (node.Expression is AssignmentExpressionSyntax
            {
                Left: DeclarationExpressionSyntax
                {
                    Designation: ParenthesizedVariableDesignationSyntax
                    {
                        Variables: [SingleVariableDesignationSyntax writer, SingleVariableDesignationSyntax reader],
                    },
                },
                Right: InvocationExpressionSyntax { ArgumentList.Arguments: [var capacity] } create,
            } &&
            model.GetSymbolInfo(create).Symbol is IMethodSymbol { Name: "Create", TypeArguments: [var messageType] } made &&
            WellKnown.IsMailbox(made.ContainingType))
        {
            if (Message(messageType, loc) is not { } message) return Nothing(loc);
            return new IrMailboxCreate(loc, writer.Identifier.ValueText, reader.Identifier.ValueText, message,
                _code.Lower(capacity.Expression));
        }

        if (node.Expression is not InvocationExpressionSyntax call ||
            model.GetSymbolInfo(call).Symbol is not IMethodSymbol member ||
            !(WellKnown.IsMailbox(member.ContainingType) || WellKnown.IsEndpoint(member.ContainingType)))
            return null;

        if (WellKnown.IsMailbox(member.ContainingType)) return CreateElsewhere(loc);
        if (member.Name == "Receive") return ReceiveElsewhere(loc);
        // R36.9. `tag.Post(x);`: the post, its result unused. ExprLowerer checks the form.
        if (WellKnown.IsMailboxTag(member.ContainingType)) return new IrExprStmt(loc, _code.Lower(call));
        if (member.Name == "Tag") { TagElsewhere(diagnostics, loc); return Nothing(loc); }
        if (call.Expression is not MemberAccessExpressionSyntax { Expression: var receiver } || !IsEndpointName(receiver))
            return EndpointNotLocal(loc);

        // writer.Post(message);   writer.Complete();
        var endpoint = _code.Lower(receiver);
        return (member.Name, call.ArgumentList.Arguments) switch
        {
            ("Post", [var message]) => new IrPost(loc, endpoint, _code.Lower(message.Expression)),
            ("Complete", []) => new IrComplete(loc, endpoint),
            _ => EndpointNotLocal(loc),
        };
    }

    /// <summary>
    /// R36.5. <c>while (reader.Receive(out var m)) S</c> is
    /// <c>while (true) { if (receive) { var m = received; S } else break; }</c>, so that R5.10's
    /// break flag is the loop's exit and every pass sees an ordinary loop. Null when the
    /// statement is not a receive loop.
    /// </summary>
    private IrStmt? ReceiveLoop(WhileStatementSyntax node, IrLoc loc)
    {
        if (node.Condition is not InvocationExpressionSyntax
            {
                Expression: MemberAccessExpressionSyntax { Expression: var receiver },
                ArgumentList.Arguments: [{ RefKindKeyword.ValueText: "out", Expression: var target }],
            } call ||
            model.GetSymbolInfo(call).Symbol is not IMethodSymbol { Name: "Receive" } receive ||
            !WellKnown.IsMailboxReader(receive.ContainingType))
            return null;
        if (!IsEndpointName(receiver)) return EndpointNotLocal(loc);
        if (target is not DeclarationExpressionSyntax { Designation: SingleVariableDesignationSyntax declared } ||
            model.GetDeclaredSymbol(declared) is not ILocalSymbol local)
            return ReceiveElsewhere(loc);
        // The reader's message type, not the local's: C# gives an `out var` of a class type
        // its nullable form.
        if (Message(receive.ContainingType.TypeArguments[0], loc) is not { } message) return Nothing(loc);
        if (Writes(local, node.Statement).Any())
        {
            diagnostics.Error("PALCS0761", loc,
                $"`{local.Name}` is the message `Receive` declared, and is assigned in the loop. It names the " +
                "message received, which the loop's body owns; declare another local to assign " +
                "(doc/translation.md R36.5).");
            return Nothing(loc);
        }

        var reader = _code.Lower(receiver);
        return AfterLoop(() =>
        {
            var (invariants, decreases, body) = ExtractLoopSpecs(node.Statement);
            var statements = body is IrBlock b ? b.Statements : [body];
            var received = new IrBlock(loc,
                [new IrLocalDecl(loc, local.Name, message, new IrReceived(loc, message) { Type = message }), .. statements]);
            var test = new IrIf(loc, new IrReceive(loc, reader, message) { Type = IrPrim.Bool }, received, new IrBreak(loc));
            return new IrWhile(loc, new IrLiteral(loc, true) { Type = IrPrim.Bool }, invariants, decreases,
                new IrBlock(loc, [test])) { Divergent = true };
        }, loc);
    }

    /// <summary>
    /// R36.9. <c>if (tag.Post(m)) A else B</c>, or <c>if (!tag.Post(m)) B else A</c>, where
    /// the message is owned (an array, or an owned object): <c>A</c> runs where it was posted,
    /// and <c>B</c> where the mailbox was complete and handed it back, so <c>B</c> owns
    /// <c>m</c> again. Null for any other <c>if</c>, including one posting a value or a shared
    /// object, which loses nothing and takes the ordinary path.
    /// </summary>
    private IrStmt? ReclaimingIf(IfStatementSyntax node, IrLoc loc)
    {
        var negated = node.Condition is PrefixUnaryExpressionSyntax { RawKind: (int)Microsoft.CodeAnalysis.CSharp.SyntaxKind.LogicalNotExpression };
        var test = node.Condition is PrefixUnaryExpressionSyntax { Operand: var operand } && negated ? operand : node.Condition;
        while (test is ParenthesizedExpressionSyntax p) test = p.Expression;
        if (test is not InvocationExpressionSyntax
            {
                Expression: MemberAccessExpressionSyntax { Expression: var receiver },
                ArgumentList.Arguments: [var argument],
            } call ||
            model.GetSymbolInfo(call).Symbol is not IMethodSymbol { Name: "Post" } post ||
            !WellKnown.IsMailboxTag(post.ContainingType) ||
            !OwnedMessage(post.ContainingType.TypeArguments[0]))
            return null;
        if (!IsEndpointName(receiver) || argument.Expression is not IdentifierNameSyntax named ||
            model.GetSymbolInfo(named).Symbol is not (ILocalSymbol or IParameterSymbol))
        {
            LossyPost(diagnostics, loc);
            return Nothing(loc);
        }
        var posted = new IrTagPost(loc, _code.Lower(receiver), _code.Lower(named)) { Type = IrPrim.Bool, Keeps = true };
        var (taken, handedBack) = negated ? (node.Else?.Statement, node.Statement) : (node.Statement, node.Else?.Statement);
        IrStmt Arm(StatementSyntax? s) => s is null ? new IrBlock(loc, []) : Lower(s);
        var back = Arm(handedBack);
        var reclaimed = new IrBlock(back.Loc,
            [new IrReclaim(loc, named.Identifier.ValueText), .. back is IrBlock b ? b.Statements : [back]]);
        return new IrIf(loc, posted, Arm(taken), reclaimed);
    }

    /// <summary>R36.9. A message type a failed post would lose: an array, or an owned object.</summary>
    private bool OwnedMessage(ITypeSymbol type) =>
        known.MapType(type) is IrArrayType or IrClassType && !(type is INamedTypeSymbol n && known.IsSharedClass(n));

    /// <summary>R36.9. PALCS0765: an owned message posted through a tag where a failure would lose it.</summary>
    internal static void LossyPost(Pal.Compiler.Diagnostics.DiagnosticBag diagnostics, IrLoc loc) =>
        diagnostics.Error("PALCS0765", loc,
            "An owned message (an array or an owned object) is posted through a tag only as " +
            "`if (tag.Post(m)) { … } else { … }` (or `if (!tag.Post(m))`), with `m` a local or a parameter. " +
            "A tag's post fails once the mailbox is complete, and then the message is handed back: the " +
            "arm where it failed owns `m` again. Anywhere else the message would be silently discarded " +
            "(doc/translation.md R36.9).");

    /// <summary>R36.2. An endpoint is named by a local or a parameter.</summary>
    private bool IsEndpointName(ExpressionSyntax e) =>
        e is IdentifierNameSyntax && model.GetSymbolInfo(e).Symbol is ILocalSymbol or IParameterSymbol;

    /// <summary>R36.4. A message type with a predicate, or PALCS0762.</summary>
    private IrType? Message(ITypeSymbol type, IrLoc loc)
    {
        if (known.MapType(type) is { } message && known.SendableMessage(type, message)) return message;
        diagnostics.Error("PALCS0762", loc,
            $"A mailbox of `{type}` has no message rule. A message is a value of a primitive type, which " +
            "carries nothing, an array of one or a sealed `[Model]` object, which the receiver then " +
            "owns outright, or a shared object, of which the receiver gets a copy " +
            "(doc/translation.md R36.4).");
        return null;
    }

    private IrStmt CreateElsewhere(IrLoc loc)
    {
        diagnostics.Error("PALCS0760", loc,
            "A mailbox is created only as `var (writer, reader) = Mailbox.Create<T>(capacity);`. The writer " +
            "and the reader are two names for one mailbox, and that declaration is where both are " +
            "given their resources (doc/translation.md R36.2, R36.3).");
        return Nothing(loc);
    }

    private IrStmt ReceiveElsewhere(IrLoc loc)
    {
        diagnostics.Error("PALCS0761", loc,
            "`Receive` is used only as `while (reader.Receive(out var message)) { … }`. What a receive gives " +
            "depends on whether it returned true, and the loop is the one form whose body is exactly " +
            "the code that owns the message (doc/translation.md R36.5).");
        return Nothing(loc);
    }

    private IrStmt EndpointNotLocal(IrLoc loc)
    {
        diagnostics.Error("PALCS0763", loc,
            "A mailbox endpoint is used here through something other than a local or a parameter, or in " +
            "a form with no rule. An endpoint is posted to, completed or received from directly by " +
            "its local or parameter name (doc/translation.md R36.2).");
        return Nothing(loc);
    }

    /// <summary>R36.9. PALCS0764: a tag operation outside its forms.</summary>
    internal static void TagElsewhere(Pal.Compiler.Diagnostics.DiagnosticBag diagnostics, IrLoc loc) =>
        diagnostics.Error("PALCS0764", loc,
            "A mailbox tag is made only as `var tag = writer.Tag();`, and `tag.Post(message)` is used only " +
            "as a local's initializer, an `if` condition or a statement, on a tag named by a local or a " +
            "parameter. A post may block and its result is the one thing that says whether the message " +
            "was taken, so it stands where the translation can see both (doc/translation.md R36.9).");

    private static IrStmt Nothing(IrLoc loc) => new IrBlock(loc, ImmutableArray<IrStmt>.Empty);
}
