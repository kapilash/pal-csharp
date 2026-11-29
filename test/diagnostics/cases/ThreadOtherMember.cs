// EXPECT: PALCS0749
// R34.10. `Start()` and `Join()` are the only members with a rule.
using PalLang;
using System.Threading;

public static class ThreadOtherMember
{
    public static void Work() { }

    public static void Run()
    {
        var t = new Thread(() => Work());
        t.IsBackground = true;
        t.Start();
        t.Join();
    }
}
