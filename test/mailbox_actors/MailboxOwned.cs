using PalLang;
using System.Threading;

// doc/translation.md R36.4: an owned object as a message, Pony's `iso`. Posting it hands
// the whole object over, as `[Consumes]` does: the sender may not use it again, and the
// receiver owns it outright, knowing of it what its model type's refinement says.
[Invariant("_items >= 0")]
public sealed class Crate
{
    private int _items;

    [Refine("Result >= 0")]
    [Model]
    private SpecInt Model => _items;

    [Spec] public SpecInt Items => Model;

    [Ensures("@this.Items == 0")]
    public Crate()
    {
        _items = 0;
    }

    [Requires("@this.Items < 2147483647")]
    [Ensures("@this.Items == Old(@this.Items) + 1")]
    public void Add()
    {
        _items = _items + 1;
    }

    [Ensures("Result == @this.Items")]
    public int Count()
    {
        return _items;
    }
}

public static class Packers
{
    // R36.5: each crate received is the loop body's to use and to drop.
    [Requires("totals.Length >= 1")]
    public static void Tally(MailboxReader<Crate> inbox, int[] totals)
    {
        while (inbox.Receive(out var c))
        {
            totals[0] = c.Count();
        }
    }

    // R36.4: a crate filled here and handed over; this method owns nothing of it after.
    public static void Ship(MailboxWriter<Crate> outbox)
    {
        var c = new Crate();
        c.Add();
        c.Add();
        outbox.Post(c);
    }

    [Requires("totals.Length >= 1")]
    public static void Run(int[] totals)
    {
        var (outbox, inbox) = Mailbox.Create<Crate>(2);
        var packer = new Thread(() => Tally(inbox, totals));
        packer.Start();
        Ship(outbox);
        Ship(outbox);
        outbox.Complete();
        packer.Join();
    }
}
