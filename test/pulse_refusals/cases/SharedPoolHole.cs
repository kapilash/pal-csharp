// EXPECT-PULSE: Seq.upd (J.all
// R35.8 under R34.5. A buffer moved out of a lock-owned free list leaves a hole, and the
// lock's invariant asks for every slot to own its row (`J.full`). So the slot must be
// filled before `Release()`; here it is not, and the release cannot hand the list back.
using PalLang;
using System.Threading;

[Invariant("0 <= _count && _count <= _slots.Length && 0 <= _size")]
[Invariant("Forall((int k) => Implies(0 <= k && k < _count, _slots[k] != null && _slots[k].Length == _size))")]
public sealed class SharedPoolHole
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _size;
    [GuardedBy("_gate")] private readonly byte[]?[] _slots;
    [GuardedBy("_gate")] private int _count;

    [Requires("0 <= capacity && 0 <= size")]
    public SharedPoolHole(int capacity, int size)
    {
        _size = size;
        _slots = new byte[capacity][];
        _count = 0;
    }

    public byte[] Rent()
    {
        _gate.Wait();
        if (_count == 0)
        {
            var fresh = new byte[_size];
            _gate.Release();
            return fresh;
        }
        _count = _count - 1;
        var b = _slots[_count];
        // MARKER
        _gate.Release();
        return b!;
    }
}
