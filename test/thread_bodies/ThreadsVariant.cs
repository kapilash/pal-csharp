using PalLang;
using System.Threading;

// The same rule as Threads.cs, reached through other shapes: an instance method as the
// thread's body (the receiver is the capture), a body whose postcondition speaks of its
// result, a constant argument, and a thread created and joined inside a loop.
[Invariant("0 <= used && used <= limit")]
public sealed class Budget
{
    private readonly int limit;
    private readonly SemaphoreSlim guard = new SemaphoreSlim(1, 1);
    [GuardedBy("guard")] private int used;

    [Spec] public SpecInt Limit => limit;

    [Requires("0 <= limit")]
    [Ensures("@this.Limit == limit")]
    public Budget(int limit)
    {
        this.limit = limit;
        used = 0;
    }

    public bool Spend()
    {
        guard.Wait();
        bool spent = false;
        if (used < limit)
        {
            used = used + 1;
            spent = true;
        }
        guard.Release();
        return spent;
    }
}

public static class Crew
{
    [Requires("xs.Length >= 2 && 0 <= v && v < 100")]
    [Ensures("xs.Length == Old(xs.Length) && xs[1] == v && Result == v + 1")]
    public static int Stamp(int[] xs, int v)
    {
        xs[1] = v;
        return v + 1;
    }

    [Requires("xs.Length == 3")]
    [Ensures("Result == 42")]
    public static int Twice(int[] xs, Budget b)
    {
        var spender = new Thread(() => b.Spend());
        var stamper = new Thread(() => Stamp(xs, 42));
        spender.Start();
        stamper.Start();
        stamper.Join();
        spender.Join();
        return xs[1];
    }

    public static void Rounds(Budget b)
    {
        for (int i = 0; i < 3; i++)
        {
            Pal.Invariant(0 <= i && i <= 3);
            var w = new Thread(() => b.Spend());
            w.Start();
            w.Join();
        }
    }
}
