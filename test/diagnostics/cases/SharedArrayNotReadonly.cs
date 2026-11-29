// EXPECT: PALCS0001
// R34.5. A guarded array field is `readonly`: the lock owns its contents through a
// reference in the frozen record, which never changes. One that could be replaced would
// sit in the guarded cell, where an `if` that writes another guarded field loses it (F95).
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedArrayNotReadonly
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    [GuardedBy("_gate")] private int[] _items;
    [GuardedBy("_gate")] private int _count;

    public SharedArrayNotReadonly()
    {
        _items = new int[4];
        _count = 0;
    }

    public void Grow()
    {
        _gate.Wait();
        _items = new int[_items.Length + 1];
        _gate.Release();
    }
}
