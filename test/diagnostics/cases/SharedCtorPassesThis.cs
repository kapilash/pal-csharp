// EXPECT: PALCS0746
// R34.8. A shared constructor does not pass `this` anywhere: the object is not yet published, and its lock does not exist.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedCtorPassesThisBox
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int _count;

    public SharedCtorPassesThisBox()
    {
        _count = 0;
        Registry.Add(this);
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
    public static void Add(SharedCtorPassesThisBox b) { b.Bump(); }
}
