using PalLang;
using System.Threading;

// R34.10. An owned object as a thread's argument: its invariant moves into the thread at
// `Start()` and comes back at `Join()` with what the body's `ensures` says of it.
[Invariant("0 <= n")]
public sealed class Tick
{
    private int n;

    [Model] private SpecInt Model => n;
    [Spec] public SpecInt Count => Model;

    [Ensures("@this.Count == 0")]
    public Tick() { n = 0; }

    [Requires("@this.Count < 1000")]
    [Ensures("@this.Count == Old(@this.Count) + 1")]
    public void Up() { n = n + 1; }

    [Ensures("Result == @this.Count && @this.Count == Old(@this.Count)")]
    public int Read() => n;
}

public static class Owners
{
    [Requires("t.Count < 999")]
    [Ensures("t.Count == Old(t.Count) + 2")]
    public static void Twice(Tick t)
    {
        t.Up();
        t.Up();
    }

    [Ensures("Result == 2")]
    public static int Run()
    {
        var tick = new Tick();
        var w = new Thread(() => Twice(tick));
        w.Start();
        w.Join();
        return tick.Read();
    }
}
