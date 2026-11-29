using PalLang;
using System.Threading;

// doc/translation.md R36.10: request/reply. Each request carries the one right to answer
// it; the server's loop replies exactly once on every path, and each client awaits once.
public static class Counters
{
    // R36.10: a server that answers every request, on both arms of a branch.
    public static void Clamp(MailboxReader<Ask<int, int>> inbox)
    {
        while (inbox.Receive(out var ask))
        {
            int n = ask.Request;
            if (n < 0) ask.Reply(0);
            else ask.Reply(n);
        }
    }

    // R36.10: two requests in flight before either answer is awaited.
    [Ensures("0 <= Result")]
    public static int Run()
    {
        var (outbox, inbox) = Mailbox.Create<Ask<int, int>>(4);
        var server = new Thread(() => Clamp(inbox));
        server.Start();
        var first = outbox.Ask(-3);
        var second = outbox.Ask(7);
        int a = first.Await();
        int b = second.Await();
        outbox.Ask(1);
        outbox.Complete();
        server.Join();
        return a < 0 || b < 0 ? 0 : 1;
    }
}
