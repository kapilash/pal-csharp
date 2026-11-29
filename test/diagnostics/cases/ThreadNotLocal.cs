// EXPECT: PALCS0748
// R34.10. A thread is created only as a local's initializer.
using PalLang;
using System.Threading;

public static class ThreadNotLocal
{
    public static void Work() { }

    public static void Run()
    {
        new Thread(() => Work()).Start();
    }
}
