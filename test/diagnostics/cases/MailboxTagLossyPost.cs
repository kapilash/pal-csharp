// EXPECT: PALCS0765
// R36.9. An owned message posted through a tag as a statement would be discarded if the
// mailbox were complete: it is posted only in an `if` whose other arm gets it back.
using PalLang;

public static class MailboxTagLossyPost
{
    public static void Send(MailboxTag<byte[]> to)
    {
        var b = new byte[4];
        to.Post(b);
    }
}
