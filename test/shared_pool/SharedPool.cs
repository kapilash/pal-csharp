using PalLang;
using System.Threading;

// doc/translation.md R34.5: a buffer pool. The free list is a jagged array whose
// reference never changes (`readonly`) and whose contents only the lock's holder touches
// (`[GuardedBy]`). Every buffer on it has the pool's buffer size. `0 <= _size` is about a
// readonly field alone, so the handle states it and it is known outside the lock too.
[Invariant("0 <= _size")]
[Invariant("0 <= _count && _count <= _slots.Length")]
[Invariant("Forall((int k) => Implies(0 <= k && k < _count, _slots[k] != null && _slots[k].Length == _size))")]
public sealed class Pool
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _size;
    [GuardedBy("_gate")] private readonly byte[]?[] _slots;
    [GuardedBy("_gate")] private int _count;

    [Spec] public SpecInt Size => _size;

    // R34.8: the free list is built here, and handed to the lock when the object is published.
    [Requires("0 <= capacity && 0 <= size")]
    [Ensures("@this.Size == size")]
    public Pool(int capacity, int size)
    {
        _size = size;
        _slots = new byte[capacity][];
        _count = 0;
    }

    // R35.4 under the lock: the top buffer moves out to the caller, and its slot is
    // emptied before the lock is released. An empty pool allocates a fresh buffer, after
    // releasing the lock: its size is a fact of the handle (R34.5).
    [Ensures("Result.Length == @this.Size")]
    public byte[] Rent()
    {
        _gate.Wait();
        if (_count == 0)
        {
            _gate.Release();
            return new byte[_size];
        }
        _count = _count - 1;
        var b = _slots[_count];
        _slots[_count] = null;
        _gate.Release();
        return b!;
    }

    // R35.5 under the lock: a buffer of the right size moves in if there is room, and is
    // otherwise dropped, as the garbage collector would drop it.
    public void Return([Consumes] byte[] b)
    {
        _gate.Wait();
        if (_count >= _slots.Length || b.Length != _size)
        {
            _gate.Release();
            return;
        }
        _slots[_count] = b;
        _count = _count + 1;
        _gate.Release();
    }
}

public static class PoolClient
{
    // A buffer rented from the pool is owned by the renter until it is returned.
    [Requires("p.Size == 16")]
    public static void Cycle(Pool p)
    {
        var b = p.Rent();
        b[0] = 1;
        b[15] = 2;
        p.Return(b);
    }

    // R34.10: two threads share one pool.
    public static void Run()
    {
        var p = new Pool(4, 16);
        var t1 = new Thread(() => Cycle(p));
        var t2 = new Thread(() => Cycle(p));
        t1.Start();
        t2.Start();
        Cycle(p);
        t1.Join();
        t2.Join();
    }
}
