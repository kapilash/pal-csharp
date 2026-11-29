// EXPECT: PALCS0748
// R34.10. An exception that escapes a thread ends the process; `Join()` cannot report it.
using System;
using PalLang;
using System.Threading;

public static class ThreadBodyThrows
{
    [Throws(typeof(InvalidOperationException))]
    public static void Work(bool fail)
    {
        if (fail) throw new InvalidOperationException();
    }

    public static void Run()
    {
        var t = new Thread(() => Work(true));
        t.Start();
        t.Join();
    }
}
