// EXPECT: PALCS0760
// R36.2. A mailbox is created only by the deconstruction declaration, which is where both
// endpoints are named and given their resources.
using PalLang;

public static class MailboxCreateElsewhere
{
    public static void Run()
    {
        var pair = Mailbox.Create<int>(2);
    }
}
