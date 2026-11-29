// EXPECT: PALCS0763
// R36.2. An endpoint is never stored: its share is lent to a thread and gathered back in
// one block, which a field would outlive.
using PalLang;

public sealed class Forwarder
{
    private readonly MailboxWriter<int> _out;
    private int _sent;
    [Model] private SpecInt Sent => _sent;
    public Forwarder(MailboxWriter<int> o) { _out = o; _sent = 0; }
}
