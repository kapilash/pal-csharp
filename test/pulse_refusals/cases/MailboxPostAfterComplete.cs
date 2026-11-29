// EXPECT-PULSE: Cannot prove any of: MB.writer var_outbox
// R36.6. `Complete()` spends the whole right to post, so a later `Post` finds no writer.
using PalLang;

public static class MailboxPostAfterComplete
{
    public static void Run()
    {
        var (outbox, inbox) = Mailbox.Create<int>(2);
        outbox.Complete();
        // MARKER
        outbox.Post(1);
    }
}
