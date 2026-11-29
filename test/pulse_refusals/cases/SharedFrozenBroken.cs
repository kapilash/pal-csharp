// EXPECT-PULSE: Failed to prove pure property: ‘0 <= I32.v
// R34.5, R34.8. An invariant over readonly fields alone is stated in the handle, so it is
// the obligation of the constructor's last step, which folds the handle over the record it
// built. Here nothing says `size` is non-negative, and the fold cannot be made.
using PalLang;
using System.Threading;

[Invariant("0 <= _size")]
[Invariant("0 <= _count")]
public sealed class SharedFrozenBroken
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _size;
    [GuardedBy("_gate")] private int _count;

    // MARKER
    public SharedFrozenBroken(int size)
    {
        _size = size;
        _count = 0;
    }

    public int Count()
    {
        _gate.Wait();
        int n = _count;
        _gate.Release();
        return n;
    }
}
