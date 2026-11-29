using PalLang;
using System.Threading;

// doc/translation.md R36.4: a shared object as a message (shared, not Pony's val). Posting copies
// the reference, as passing it to a method does: the sender keeps using the object, and
// every receiver may call its methods, each under the object's own lock.
[Invariant("0 <= _level && _level <= _ceiling")]
public sealed class Gauge
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _ceiling;
    [GuardedBy("_gate")] private int _level;

    [Requires("0 <= ceiling")]
    public Gauge(int ceiling)
    {
        _ceiling = ceiling;
        _level = 0;
    }

    public bool TryRaise()
    {
        _gate.Wait();
        bool ok = _level < _ceiling;
        if (ok) _level = _level + 1;
        _gate.Release();
        return ok;
    }
}

public static class Watchers
{
    // R36.5: each message is a gauge the actor may use for the rest of the loop's body.
    public static void Raise(MailboxReader<Gauge> inbox)
    {
        while (inbox.Receive(out var g))
        {
            g.TryRaise();
        }
    }

    // R36.4: the creator posts the same gauge twice and still uses it afterwards.
    public static void Run()
    {
        var gauge = new Gauge(10);
        var (outbox, inbox) = Mailbox.Create<Gauge>(4);
        var watcher = new Thread(() => Raise(inbox));
        watcher.Start();
        outbox.Post(gauge);
        outbox.Post(gauge);
        gauge.TryRaise();
        outbox.Complete();
        watcher.Join();
    }
}
