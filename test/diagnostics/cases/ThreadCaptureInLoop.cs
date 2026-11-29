// EXPECT: PALCS0747
// R34.10. "After" is in time: the loop's step assigns `i` after the lambda of the
// iteration before it, while that thread may still be running.
using PalLang;
using System.Threading;

public static class ThreadCaptureInLoop
{
    public static void Work(int n) { }

    public static void Run()
    {
        for (int i = 0; i < 3; i++)
        {
            Pal.Invariant(0 <= i && i <= 3);
            var t = new Thread(() => Work(i));
            t.Start();
            t.Join();
        }
    }
}
