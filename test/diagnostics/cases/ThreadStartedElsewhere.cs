// EXPECT: PALCS0749
// R34.10. A thread is started and joined by the function that created it. A lambda is
// translated on its own, and would not know the thread it starts.
using System;
using PalLang;
using System.Threading;

public static class ThreadStartedElsewhere
{
    public static void Work() { }

    public static void Run()
    {
        var t = new Thread(() => Work());
        Action go = () => { t.Start(); };
        t.Join();
    }
}
