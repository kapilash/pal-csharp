// EXPECT-PULSE: Cannot prove: Class_Bin.class_Bin__inv var_b
// R36.4. An owned object posted is its receiver's: the sender cannot call it again.
using PalLang;

[Invariant("_n >= 0")]
public sealed class Bin
{
    private int _n;
    [Refine("Result >= 0")] [Model] private SpecInt Model => _n;
    [Spec] public SpecInt N => Model;
    [Ensures("@this.N == 0")] public Bin() { _n = 0; }
    [Ensures("Result == @this.N")] public int Size() { return _n; }
}

public static class MailboxObjectAfterPost
{
    public static int Send(MailboxWriter<Bin> outbox)
    {
        var b = new Bin();
        outbox.Post(b);
        // MARKER
        return b.Size();
    }
}
