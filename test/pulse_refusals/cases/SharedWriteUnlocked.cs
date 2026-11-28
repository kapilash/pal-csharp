// EXPECT-PULSE: Cannot prove: B.pts_to pre_this.fld_'cell
// R34.7. A guarded field written without `Wait()`. The field lives in the guarded cell,
// which only the lock's invariant owns, so the write has nothing to write through: this
// is the data race a shared class exists to rule out, and Pulse refuses it at the write.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SharedWriteUnlocked
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;

    public SharedWriteUnlocked() { count = 0; }

    public int Peek()
    {
        gate.Wait();
        int c = count;
        gate.Release();
        return c;
    }

    public void Reset()
    {
        // MARKER
        count = 0;
    }
}
