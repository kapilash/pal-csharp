// EXPECT: PALCS0742
// R34.3. A mutable field of a shared class that is neither `readonly` nor `[GuardedBy]`
// has no owner: no thread owns the object, and no critical section owns the field.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SharedUnguardedField
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;
    private int hits;
}
