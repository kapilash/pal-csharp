// EXPECT: PALCS0763
// R36.8. A tag is an endpoint, and an endpoint is a local or a parameter for now.
using PalLang;

public sealed class Client
{
    private readonly MailboxTag<int> _to;
    private int _sent;
    [Model] private SpecInt Sent => _sent;
    public Client(MailboxTag<int> to) { _to = to; _sent = 0; }
}
