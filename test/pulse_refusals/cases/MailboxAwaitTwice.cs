// EXPECT-PULSE: Cannot prove: MB.answer var_answer
// R36.10. An answer is awaited once: the first `Await` spends it.
using PalLang;

public static class MailboxAwaitTwice
{
    public static int Twice(MailboxWriter<Ask<int, int>> outbox)
    {
        var answer = outbox.Ask(1);
        int a = answer.Await();
        // MARKER
        int b = answer.Await();
        return a;
    }
}
