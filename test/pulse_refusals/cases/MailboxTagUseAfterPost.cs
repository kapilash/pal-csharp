// EXPECT-PULSE: Cannot prove: A.pts_to var_b
// R36.9. In the arm where a tag's post succeeded the message is the receiver's: the sender
// cannot write it there.
using PalLang;

public static class MailboxTagUseAfterPost
{
    public static void Send(MailboxTag<byte[]> to)
    {
        var b = new byte[4];
        if (to.Post(b))
        {
            // MARKER
            b[0] = 1;
        }
    }
}
