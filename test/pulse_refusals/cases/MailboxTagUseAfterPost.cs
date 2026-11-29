// EXPECT-PULSE: Cannot prove: A.pts_to var_b
// R36.9. What a tag posted is gone either way: taken by the receiver, or handed back and
// dropped because the local cannot say which.
using PalLang;

public static class MailboxTagUseAfterPost
{
    public static void Send(MailboxTag<byte[]> to)
    {
        var b = new byte[4];
        to.Post(b);
        // MARKER
        b[0] = 1;
    }
}
