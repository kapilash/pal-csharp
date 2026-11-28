using PalLang;
using System.Threading;

// The same contracts as SharedClass.cs, written differently: other names, the guard
// computed into a local before the write, an early-`else` shape, and the client's
// counter as a sum of two booleans' worth of branches.
[Invariant("0 <= hits && hits <= cap")]
public sealed class Meter
{
    private readonly int cap;
    private readonly SemaphoreSlim mutex = new SemaphoreSlim(1, 1);
    [GuardedBy("mutex")] private int hits;

    [Spec] public SpecInt Cap => cap;

    [Requires("0 <= cap")]
    [Ensures("@this.Cap == cap")]
    public Meter(int cap)
    {
        hits = 0;
        this.cap = cap;
    }

    public bool Tick()
    {
        mutex.Wait();
        int now = hits;
        bool room = now < cap;
        if (room)
        {
            hits = now + 1;
        }
        else
        {
        }
        mutex.Release();
        return room;
    }
}

public static class MeterClient
{
    [Ensures("0 <= Result && Result <= 2")]
    public static int TickTwice(Meter m)
    {
        bool first = m.Tick();
        bool second = m.Tick();
        int total = 0;
        if (first) total = total + 1;
        if (second) total = total + 1;
        return total;
    }

    [Ensures("Result.Cap == 3")]
    public static Meter Fresh()
    {
        Meter m = new Meter(3);
        return m;
    }
}
