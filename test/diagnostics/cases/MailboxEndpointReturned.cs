// EXPECT: PALCS0763
// R36.2. An endpoint is not returned: it is created where it is used.
using PalLang;

public static class MailboxEndpointReturned
{
    public static MailboxWriter<int> Make()
    {
        var (w, r) = Mailbox.Create<int>(1);
        return w;
    }
}
