// EXPECT: PALCS0744
// R34.3. `[GuardedBy]` names the class's lock field.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class GuardedByWrongField
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gaet")] private int count;
}
