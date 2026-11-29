// EXPECT: PALCS0746
// R34.8. The refusal is at `= this`: what the alias is used for afterwards is never asked.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedCtorAliasesThisBox
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int _count;

    public SharedCtorAliasesThisBox()
    {
        _count = 0;
        var me = this;
        var t = new Thread(() => Registry.Add(me));
        t.Start();
        t.Join();
    }

    public void Bump()
    {
        _gate.Wait();
        _count = _count + 1;
        _gate.Release();
    }
}

public static class Registry
{
    public static void Add(SharedCtorAliasesThisBox b) { b.Bump(); }
}
