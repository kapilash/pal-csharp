using PalLang;
using System.Threading;

// doc/translation.md §34: a shared class. Its objects may be used by several threads at
// once; `_count` is reachable only between `_gate.Wait()` and `_gate.Release()`.
[Invariant("0 <= _count && _count <= _limit")]
public sealed class Tally
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _limit;
    [GuardedBy("_gate")] private int _count;

    [Spec] public SpecInt Limit => _limit;

    // R34.8: the lock comes into existence holding the invariant, when the object is published.
    [Requires("0 <= limit")]
    [Ensures("@this.Limit == limit")]
    public Tally(int limit)
    {
        _limit = limit;
        _count = 0;
    }

    // R34.7: one critical section. `ok` is computed under the lock and returned after it.
    public bool TryBump()
    {
        _gate.Wait();
        bool ok = _count < _limit;
        if (ok) _count = _count + 1;
        _gate.Release();
        return ok;
    }
}

public static class TallyClient
{
    // R34.6, R34.9: a shared object passed to a method, which calls a blocking method on it
    // and so blocks itself. The caller keeps its handle.
    [Ensures("0 <= Result && Result <= 2")]
    public static int BumpTwice(Tally t)
    {
        int n = 0;
        if (t.TryBump()) n = n + 1;
        if (t.TryBump()) n = n + 1;
        return n;
    }

    // R34.8: a fresh shared object, returned with its handle.
    [Ensures("Result.Limit == 3")]
    public static Tally Make() => new Tally(3);
}
