// EXPECT-PULSE: Cannot prove: A.pts_to var_b
// R36.4. An array message belongs to its receiver once posted: the sender cannot write it.
using PalLang;

public static class MailboxUseAfterPost
{
    public static void Send(MailboxWriter<byte[]> outbox)
    {
        var b = new byte[4];
        outbox.Post(b);
        // MARKER
        b[0] = 1;
    }
}
