// EXPECT-PULSE: Failed to prove pure property: ‘0 <= I32.v (Class_SharedReleaseBroken.Mkclass_SharedReleaseBroken__guarded -1l)
// R34.7. `Release()` hands the guarded state back to the lock, which is where the
// class's `[Invariant]` must hold again. This body breaks it inside the critical section
// and releases anyway, so the next thread to `Wait()` would be handed a count of -1.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SharedReleaseBroken
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;

    public SharedReleaseBroken() { count = 0; }

    public int Peek()
    {
        gate.Wait();
        int c = count;
        gate.Release();
        return c;
    }

    public void Break()
    {
        gate.Wait();
        count = -1;
        // MARKER
        gate.Release();
    }
}
