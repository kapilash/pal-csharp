using PalLang;
using System.Threading;

// The same contracts as SharedPool.cs, written differently: other names, the fields built
// in another order, the slot emptied before the count moves, the length check first in `Give`, and a flat `int[]` stack
// whose push is an `if` that writes the count and falls through to the release (F95).
[Invariant("0 <= _top && _top <= _free.Length && 0 <= _width")]
[Invariant("Forall((int k) => Implies(0 <= k && k < _top, _free[k] != null && _free[k].Length == _width))")]
public sealed class Stash
{
    private readonly SemaphoreSlim _lock = new SemaphoreSlim(1, 1);
    private readonly int _width;
    [GuardedBy("_lock")] private readonly byte[]?[] _free;
    [GuardedBy("_lock")] private int _top;

    [Spec] public SpecInt Width => _width;

    [Requires("0 <= room && 0 <= width")]
    [Ensures("@this.Width == width")]
    public Stash(int room, int width)
    {
        _free = new byte[room][];
        _width = width;
        _top = 0;
    }

    [Ensures("Result.Length == @this.Width")]
    public byte[] Take()
    {
        _lock.Wait();
        if (_top > 0)
        {
            int at = _top - 1;
            byte[]? found = _free[at];
            _free[at] = null;
            _top = at;
            _lock.Release();
            return found!;
        }
        _lock.Release();
        byte[] made = new byte[_width];
        return made;
    }

    public void Give([Consumes] byte[] buffer)
    {
        _lock.Wait();
        if (buffer.Length != _width)
        {
            _lock.Release();
            return;
        }
        if (_top == _free.Length)
        {
            _lock.Release();
            return;
        }
        _free[_top] = buffer;
        _top = _top + 1;
        _lock.Release();
    }
}

[Invariant("0 <= _count && _count <= _items.Length")]
public sealed class Ledger
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private readonly int[] _items;
    [GuardedBy("_gate")] private int _count;

    [Requires("0 <= cap")]
    public Ledger(int cap)
    {
        _items = new int[cap];
        _count = 0;
    }

    public bool TryPush(int v)
    {
        _gate.Wait();
        bool ok = _count < _items.Length;
        if (ok)
        {
            _items[_count] = v;
            _count = _count + 1;
        }
        _gate.Release();
        return ok;
    }

    public int Size()
    {
        _gate.Wait();
        int n = _count;
        _gate.Release();
        return n;
    }
}
