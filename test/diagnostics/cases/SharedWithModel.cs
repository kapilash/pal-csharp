// EXPECT: PALCS0745
// R34.5. A shared object has no value a caller can track, so a shared class has no `[Model]`.
using PalLang;
using System.Threading;

[Invariant("0 <= count")]
public sealed class SharedWithModel
{
    private readonly SemaphoreSlim gate = new SemaphoreSlim(1, 1);
    [GuardedBy("gate")] private int count;

    [Model] private SpecInt Model => count;
}
