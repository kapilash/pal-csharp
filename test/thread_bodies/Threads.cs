using PalLang;
using System.Threading;

// doc/translation.md R34.10: a thread is a call of a verified method, started at
// `Start()` and finished at `Join()`. What the method owns moves into the thread and
// comes back; a shared object is shared, and each thread keeps its own handle.
[Invariant("0 <= _n && _n <= _cap")]
public sealed class Counter
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _cap;
    [GuardedBy("_gate")] private int _n;

    [Spec] public SpecInt Cap => _cap;

    [Requires("0 <= cap")]
    [Ensures("@this.Cap == cap")]
    public Counter(int cap)
    {
        _cap = cap;
        _n = 0;
    }

    public bool Bump()
    {
        _gate.Wait();
        bool ok = _n < _cap;
        if (ok) _n = _n + 1;
        _gate.Release();
        return ok;
    }
}

public static class Workers
{
    // An array the thread owns: it moves in at `Start()` and back at `Join()`.
    [Requires("a.Length > 0")]
    [Ensures("a.Length == Old(a.Length) && a[0] == 1")]
    public static int Fill(int[] a)
    {
        a[0] = 1;
        return 7;
    }

    // A shared object: blocking, since `Bump` waits on the lock (R34.9).
    public static void Hammer(Counter c)
    {
        c.Bump();
        c.Bump();
    }

    // Two threads, one owning `a` and one sharing `c` with this thread, which bumps `c`
    // itself while they run. After both joins `a` is back, with `Fill`'s postcondition.
    [Requires("a.Length == 4")]
    [Ensures("Result == 1")]
    public static int Run(int[] a, Counter c)
    {
        var f = new Thread(() => Fill(a));
        var h = new Thread(() => Hammer(c));
        f.Start();
        h.Start();
        c.Bump();
        f.Join();
        h.Join();
        return a[0];
    }
}
