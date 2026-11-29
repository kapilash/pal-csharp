// EXPECT: PALCS0746
// R34.8. A shared constructor does not wait on the lock: it is created when the constructor returns.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedCtorWaitsBox
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int _count;

    public SharedCtorWaitsBox()
    {
        _gate.Wait();
        _count = 0;
        _gate.Release();
    }

    public void Bump()
    {
        _gate.Wait();
        _count = _count + 1;
        _gate.Release();
    }

}
