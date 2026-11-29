// EXPECT: PALCS0742
// R34.3. `readonly` freezes an array's reference, not its contents. In a shared class any
// thread holding the object could write them, so without `[GuardedBy]` nothing owns them.
using PalLang;
using System.Threading;

[Invariant("0 <= _count")]
public sealed class SharedArrayUnguarded
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int[] _items;
    [GuardedBy("_gate")] private int _count;

    public SharedArrayUnguarded()
    {
        _items = new int[4];
        _count = 0;
    }
}
