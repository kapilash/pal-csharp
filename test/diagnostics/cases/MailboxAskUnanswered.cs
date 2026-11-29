// EXPECT: PALCS0767
// R36.10. A request is answered exactly once on every path: here the negative arm drops it,
// and its client would wait forever.
using PalLang;

public static class MailboxAskUnanswered
{
    public static void Serve(MailboxReader<Ask<int, int>> inbox)
    {
        while (inbox.Receive(out var ask))
        {
            if (ask.Request >= 0) ask.Reply(ask.Request);
        }
    }
}
