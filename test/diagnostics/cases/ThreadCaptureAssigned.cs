// EXPECT: PALCS0747
// R34.10. A lambda captures the variable, not its value: assigning it after `new Thread`
// lets the thread see either value.
using PalLang;
using System.Threading;

public static class ThreadCaptureAssigned
{
    public static void Work(int n) { }

    public static void Run()
    {
        int n = 1;
        var t = new Thread(() => Work(n));
        n = 2;
        t.Start();
        t.Join();
    }
}
