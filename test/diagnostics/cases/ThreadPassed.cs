// EXPECT: PALCS0749
// R34.10. A thread is not passed: whoever joins it must be the one holding `joinable`.
using PalLang;
using System.Threading;

public static class ThreadPassed
{
    public static void Work() { }

    public static void Finish(Thread t) { t.Join(); }

    public static void Run()
    {
        var t = new Thread(() => Work());
        t.Start();
        Finish(t);
    }
}
