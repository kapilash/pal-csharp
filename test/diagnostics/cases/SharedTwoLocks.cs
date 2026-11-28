// EXPECT: PALCS0743
// R34.3. A shared class has exactly one lock.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SharedTwoLocks
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    private readonly SemaphoreSlim other = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;
}
