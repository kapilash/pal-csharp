// EXPECT: PALCS0748
// R34.10. A thread's body is one call: a block has no place for the thread's contract.
using PalLang;
using System.Threading;

public static class ThreadBlockBody
{
    public static void Work() { }

    public static void Run()
    {
        var t = new Thread(() => { Work(); Work(); });
        t.Start();
        t.Join();
    }
}
