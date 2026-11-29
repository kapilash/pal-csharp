// EXPECT: PALCS0748
// R34.10. A thread's body is a non-virtual method: its own contract is the thread's, and a
// virtual call would leave which implementation runs to dispatch.
using PalLang;
using System.Threading;

public abstract class ThreadVirtualBody
{
    [Model] protected abstract SpecInt Size { get; }

    public abstract void Work();

    public static void Run(ThreadVirtualBody w)
    {
        var t = new Thread(() => w.Work());
        t.Start();
        t.Join();
    }
}
