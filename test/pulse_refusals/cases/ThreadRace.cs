// EXPECT-PULSE: Cannot prove: A.pts_to var_a
// R34.10. An array the thread owns is used between `Start()` and `Join()`. It moved into
// the thread with the body's precondition, so the write has nothing to write through:
// the data race is refused at the write.
using PalLang;
using System.Threading;

public static class ThreadRace
{
    [Requires("a.Length > 0")]
    [Ensures("a.Length == Old(a.Length)")]
    public static void Fill(int[] a) { a[0] = 1; }

    [Requires("a.Length == 2")]
    public static void Run(int[] a)
    {
        var t = new Thread(() => Fill(a));
        t.Start();
        // MARKER
        a[1] = 2;
        t.Join();
    }
}
