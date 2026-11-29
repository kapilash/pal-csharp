// EXPECT: PALCS0766
// R36.10. An `Ask` is answered where the receive loop declared it, not passed on: the
// translation follows its reply right only through its own forms.
using PalLang;

public static class MailboxAskElsewhere
{
    public static void Answer(Ask<int, int> ask) { ask.Reply(1); }
}
