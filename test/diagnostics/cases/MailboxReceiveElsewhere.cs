// EXPECT: PALCS0761
// R36.5. `Receive` is used only as a receive loop's condition: the loop's body is exactly
// the code that owns the message.
using PalLang;

public static class MailboxReceiveElsewhere
{
    public static int Once(MailboxReader<int> inbox)
    {
        if (inbox.Receive(out var m)) return m;
        return 0;
    }
}
