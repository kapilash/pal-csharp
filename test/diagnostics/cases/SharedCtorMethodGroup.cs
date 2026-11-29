// EXPECT: PALCS0746
// R34.8. A method group's implicit receiver is `this`.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedCtorMethodGroupBox
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int _count;

    public SharedCtorMethodGroupBox()
    {
        _count = 0;
        var t = new Thread(Bump);
    }

    public void Bump()
    {
        _gate.Wait();
        _count = _count + 1;
        _gate.Release();
    }

}
