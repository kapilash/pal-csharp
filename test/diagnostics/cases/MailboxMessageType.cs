// EXPECT: PALCS0762
// R36.4. A message is a value, an array of values or a shared object. An owned object would
// need its invariant carried with it, which is not yet a message rule.
using PalLang;

public sealed class Parcel
{
    private int _weight;
    [Model] private SpecInt Weight => _weight;
    public Parcel() { _weight = 0; }
}

public static class MailboxMessageType
{
    public static void Run()
    {
        var (outbox, inbox) = Mailbox.Create<Parcel>(2);
    }
}
