// EXPECT: PALCS0748
// R34.10. A thread's arguments are locals, parameters, `this` or constants.
using PalLang;
using System.Threading;

public static class ThreadArgExpression
{
    public static void Work(int n) { }

    public static void Run(int k)
    {
        var t = new Thread(() => Work(k + 1));
        t.Start();
        t.Join();
    }
}
