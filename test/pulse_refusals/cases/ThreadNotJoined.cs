// EXPECT-PULSE: Cannot prove: A.pts_to var_a
// R34.10. A thread that is never joined keeps what it was given. Here that is the array,
// which `Detach` promises back to its caller while the thread may still be writing it.
using PalLang;
using System.Threading;

public static class ThreadNotJoined
{
    [Requires("a.Length > 0")]
    [Ensures("a.Length == Old(a.Length)")]
    public static void Fill(int[] a) { a[0] = 1; }

    [Requires("a.Length > 0")]
    // MARKER (a void method's missing resource is reported at the method)
    public static void Detach(int[] a)
    {
        var t = new Thread(() => Fill(a));
        t.Start();
    }
}
