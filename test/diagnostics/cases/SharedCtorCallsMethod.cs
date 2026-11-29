// EXPECT: PALCS0746
// R34.8. A shared constructor does not call an instance method: the implicit receiver is `this`, and the method would wait on a lock that does not exist yet.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedCtorCallsMethodBox
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int _count;

    public SharedCtorCallsMethodBox()
    {
        _count = 0;
        Bump();
    }

    public void Bump()
    {
        _gate.Wait();
        _count = _count + 1;
        _gate.Release();
    }

}
