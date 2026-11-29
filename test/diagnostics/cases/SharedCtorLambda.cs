// EXPECT: PALCS0746
// R34.8. A lambda that touches a field captures `this`, so it is refused although no `this` is written.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedCtorLambdaBox
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int _count;

    public SharedCtorLambdaBox()
    {
        _count = 0;
        System.Action a = () => _count++;
    }

    public void Bump()
    {
        _gate.Wait();
        _count = _count + 1;
        _gate.Release();
    }

}
