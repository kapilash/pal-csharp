// EXPECT: PALCS0761
// R36.5. The message a receive loop declares names what was received; assigning it would
// make it name something else while the loop's body still owns the message.
using PalLang;

public static class MailboxReceiveAssigned
{
    [Requires("acc.Length >= 1")]
    public static void Drain(MailboxReader<int> inbox, int[] acc)
    {
        while (inbox.Receive(out var m))
        {
            m = m + 1;
            acc[0] = m;
        }
    }
}
