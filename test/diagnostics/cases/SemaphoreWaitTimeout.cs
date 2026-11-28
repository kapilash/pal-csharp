// EXPECT: PALCS0741
// R34.2. `Wait(timeout)` may return without the lock; only `Wait()` and `Release()` are a lock.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SemaphoreWaitTimeout
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;

    public bool TryBump()
    {
        if (!gate.Wait(10)) return false;
        count = count + 1;
        gate.Release();
        return true;
    }
}
