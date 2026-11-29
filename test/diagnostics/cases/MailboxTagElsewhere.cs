// EXPECT: PALCS0764
// R36.9. A tag's `Post` is a local's initializer, an `if` condition or a statement: inside
// `&&` it may not run, and whether the message was taken would be lost.
using PalLang;

public static class MailboxTagElsewhere
{
    public static bool Send(MailboxTag<int> to, bool ready)
    {
        bool sent = ready && to.Post(1);
        return sent;
    }
}
