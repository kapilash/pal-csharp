using PalLang;
using System.Threading;

// The same contracts as Mailbox.cs, written differently: `long` messages, two producer
// threads, the creator posting nothing, and a receive loop left by `break` on a sentinel
// (R36.5: R5.10's flag is the loop's exit either way).
public static class Tallies
{
    [Requires("last.Length >= 2")]
    public static void Keep(MailboxReader<long> mail, long[] last)
    {
        while (mail.Receive(out var v))
        {
            if (v < 0) break;
            last[1] = v;
        }
    }

    public static void Send(MailboxWriter<long> post, long v)
    {
        post.Post(v);
    }

    [Requires("last.Length >= 2")]
    public static void Go(long[] last)
    {
        var (post, mail) = Mailbox.Create<long>(8);
        var keeper = new Thread(() => Keep(mail, last));
        var a = new Thread(() => Send(post, 10));
        var b = new Thread(() => Send(post, 20));
        keeper.Start();
        a.Start();
        b.Start();
        b.Join();
        a.Join();
        post.Post(-1);
        post.Complete();
        keeper.Join();
    }
}
