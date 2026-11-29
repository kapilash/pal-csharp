using PalLang;
using System.Threading;

// doc/translation.md R36.9: tags, shutdown model (c). A tag posts and cannot complete; it
// is copied into threads freely, and its `Post` says whether the mailbox took the message.
// The creator completes the mailbox without waiting for the threads holding tags.
public static class Offers
{
    // R36.5: the actor.
    [Requires("acc.Length >= 1")]
    public static void Collect(MailboxReader<int> inbox, int[] acc)
    {
        while (inbox.Receive(out var m))
        {
            acc[0] = acc[0] < m ? m : acc[0];
        }
    }

    // R36.9: a tag's `Post` in an `if` condition and as a local's initializer.
    public static int Offer(MailboxTag<int> to)
    {
        int taken = 0;
        if (to.Post(1)) taken = taken + 1;
        bool again = to.Post(2);
        if (again) taken = taken + 1;
        return taken;
    }

    // R36.9: an array posted through a tag is the receiver's; if the mailbox was complete,
    // it is handed back to the arm where the post failed.
    public static int Hand(MailboxTag<byte[]> to)
    {
        var b = new byte[8];
        int kept = 0;
        if (!to.Post(b))
        {
            // Handed back, it is known as a receiver knows it: owned, contents unknown.
            if (b.Length > 0) b[0] = 1;
            kept = b.Length;
        }
        return kept;
    }

    // R36.9: so is an owned object, in either arm order.
    public static int Pack(MailboxTag<Crate> to)
    {
        var c = new Crate();
        int left = 0;
        if (to.Post(c)) { left = 0; } else { left = c.Count(); }
        return left;
    }

    public static void Sink(MailboxReader<byte[]> inbox)
    {
        while (inbox.Receive(out var b))
        {
            if (b.Length > 0) b[0] = 1;
        }
    }

    // R36.9: two threads hold copies of one tag; `Complete()` does not wait for them.
    [Requires("acc.Length >= 1")]
    public static void Run(int[] acc)
    {
        var (outbox, inbox) = Mailbox.Create<int>(4);
        var tag = outbox.Tag();
        var collector = new Thread(() => Collect(inbox, acc));
        var first = new Thread(() => Offer(tag));
        var second = new Thread(() => Offer(tag));
        collector.Start();
        first.Start();
        second.Start();
        tag.Post(7);
        outbox.Complete();
        collector.Join();
        first.Join();
        second.Join();
    }

    public static void Buffers()
    {
        var (outbox, inbox) = Mailbox.Create<byte[]>(2);
        var tag = outbox.Tag();
        var sink = new Thread(() => Sink(inbox));
        var hand = new Thread(() => Hand(tag));
        sink.Start();
        hand.Start();
        outbox.Complete();
        sink.Join();
        hand.Join();
    }
}
