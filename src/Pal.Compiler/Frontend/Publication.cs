using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;
using Pal.Compiler.Diagnostics;

namespace Pal.Compiler.Frontend;

/// <summary>
/// R34.8. A shared class's constructor runs before the object is published, so `this` may
/// only reach its own fields. The rule is an allow-list of where an instance reference
/// stands, not an analysis of where it flows, so aliasing never needs tracking.
/// </summary>
internal static class Publication
{
    /// <summary>
    /// Reports PALCS0746 at every use of `this`, and every `Wait()` or `Release()`, that the
    /// allow-list does not admit. Returns true when there is none.
    /// </summary>
    public static bool Check(SyntaxNode constructor, SemanticModel model, INamedTypeSymbol shared, DiagnosticBag diagnostics)
    {
        if (model.GetOperation(constructor) is not { } root) return true;
        var ok = true;
        foreach (var op in root.DescendantsAndSelf())
        {
            if (op is IInstanceReferenceOperation self)
            {
                if (Why(self) is not { } why) continue;
                ok = false;
                diagnostics.Error("PALCS0746", Locations.From(At(self)),
                    $"`this` {why} in a constructor of the shared class `{shared.Name}`. The object is " +
                    "published, and its lock created, only when the constructor returns, so until then " +
                    "`this` may only read and write its own fields (doc/translation.md R34.8).");
            }
            else if (op is IInvocationOperation { TargetMethod: { Name: "Wait" or "Release" } lockOp } &&
                     WellKnown.IsSemaphoreSlim(lockOp.ContainingType))
            {
                ok = false;
                diagnostics.Error("PALCS0746", Locations.From(op.Syntax),
                    $"`{lockOp.Name}()` in a constructor of the shared class `{shared.Name}`. The lock is " +
                    "created when the constructor returns, so before then there is nothing to wait on or release, and " +
                    "no other thread can see the fields it would guard (doc/translation.md R34.8).");
            }
        }
        return ok;
    }

    /// <summary>Why this instance reference is refused, or null when it is the receiver of a field.</summary>
    private static string? Why(IInstanceReferenceOperation self)
    {
        for (var up = self.Parent; up is not null; up = up.Parent)
            if (up is IAnonymousFunctionOperation or ILocalFunctionOperation)
                return "is captured by a lambda or local function";
        return self.Parent switch
        {
            IFieldReferenceOperation f when f.Instance == self => null,
            // The `: base()` or `: this(…)` call: C# forbids `this` in its arguments (CS0027).
            IInvocationOperation { TargetMethod.MethodKind: MethodKind.Constructor } c when c.Instance == self => null,
            IInvocationOperation c when c.Instance == self => "is the receiver of a call",
            IMethodReferenceOperation m when m.Instance == self => "is the receiver of a method group",
            IPropertyReferenceOperation or IEventReferenceOperation => "is the receiver of a property or event",
            IArgumentOperation => "is passed as an argument",
            _ => "is used as a value",
        };
    }

    /// <summary>The implicit receiver of `Bump()` has no syntax of its own; it is reported at the call.</summary>
    private static Location At(IOperation op) => op.Syntax.GetLocation();
}
