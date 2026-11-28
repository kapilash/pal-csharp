// EXPECT: PALCS0741
// R34.2. `new SemaphoreSlim(1)` has a maximum count of `int.MaxValue`: two `Release()`s let
// two threads in. A lock is `new SemaphoreSlim(1, 1)`.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SemaphoreMaxCount
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1);
    [GuardedBy("gate")] private int count;
}
