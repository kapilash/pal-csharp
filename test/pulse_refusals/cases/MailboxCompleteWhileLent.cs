// EXPECT-PULSE: Failed to prove: 1.0R /. 2.0R == 1.0R
// R36.6. A mailbox is completed only once every thread given its writer has been joined:
// here the producer still holds half of the right to post.
using PalLang;
using System.Threading;

public static class MailboxCompleteWhileLent
{
    public static void Produce(MailboxWriter<int> outbox)
    {
        outbox.Post(1);
    }

    public static void Run()
    {
        var (outbox, inbox) = Mailbox.Create<int>(2);
        var producer = new Thread(() => Produce(outbox));
        producer.Start();
        // MARKER
        outbox.Complete();
        producer.Join();
    }
}
