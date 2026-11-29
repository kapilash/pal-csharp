// EXPECT: PALCS0762
// R36.4. A message is a value, an array of values, a shared object or a sealed `[Model]`
// object. An unsealed class's objects may be of a subclass, whose invariant is not the class's.
using PalLang;

public class Parcel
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
