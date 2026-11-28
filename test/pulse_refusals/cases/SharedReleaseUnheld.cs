// EXPECT-PULSE: Cannot prove: B.pts_to (Class_SharedReleaseUnheld.class_SharedReleaseUnheld__frozen_of pre_this ) .frz_'cell
// R34.7. `Release()` without a matching `Wait()`. On a `SemaphoreSlim(1, 1)` held by
// another thread this would let a second thread in. The release first hands the guarded
// state back to the lock, and this thread has none to hand back: it fails there, before
// the missing `lock_acquired` receipt is even asked for.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SharedReleaseUnheld
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;

    public SharedReleaseUnheld() { count = 0; }

    public int Peek()
    {
        gate.Wait();
        int c = count;
        gate.Release();
        return c;
    }

    public void Leave()
    {
        // MARKER
        gate.Release();
    }
}
