using PalLang;
using System.Threading;

// doc/translation.md §36: an actor is a thread whose body is a receive loop. `Sum` owns
// `acc` while it runs and changes it only in response to messages; `Produce` and the
// creator both post; the creator completes the mailbox once the producer is joined.
public static class Actors
{
    // R36.5: the receive loop. It ends when the mailbox is completed and drained.
    [Requires("acc.Length >= 1")]
    public static void Sum(MailboxReader<int> inbox, int[] acc)
    {
        while (inbox.Receive(out var m))
        {
            acc[0] = m;
        }
    }

    // R36.3: a writer parameter posts at whatever share its caller holds.
    public static void Produce(MailboxWriter<int> outbox)
    {
        outbox.Post(1);
        outbox.Post(2);
    }

    // R36.6: an endpoint given to a thread is split for the thread's lifetime, so
    // `Complete()` verifies only once every thread given the writer has been joined.
    [Requires("acc.Length >= 1")]
    public static void Run(int[] acc)
    {
        var (outbox, inbox) = Mailbox.Create<int>(4);
        var consumer = new Thread(() => Sum(inbox, acc));
        var producer = new Thread(() => Produce(outbox));
        consumer.Start();
        producer.Start();
        outbox.Post(3);
        producer.Join();
        outbox.Complete();
        consumer.Join();
    }
}
