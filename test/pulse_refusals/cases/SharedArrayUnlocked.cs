// EXPECT-PULSE: Cannot prove: A.pts_to pre_this.fld__items
// R34.5. A guarded array's contents are owned by the lock, so they are written only
// between `Wait()` and `Release()`. The reference is readable anywhere (it is in the
// frozen record); the write through it finds no `A.pts_to`, because the lock has it.
using PalLang;
using System.Threading;

[Invariant("0 <= _count && _count <= _items.Length")]
public sealed class SharedArrayUnlocked
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private readonly int[] _items;
    [GuardedBy("_gate")] private int _count;

    [Requires("1 <= cap")]
    public SharedArrayUnlocked(int cap)
    {
        _items = new int[cap];
        _count = 0;
    }

    public int Size()
    {
        _gate.Wait();
        int n = _count;
        _gate.Release();
        return n;
    }

    public void Poke()
    {
        // MARKER
        _items[0] = 1;
    }
}
