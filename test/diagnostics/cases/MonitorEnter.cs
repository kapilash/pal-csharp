// EXPECT: PALCS0740
// R34.2. `Monitor.Enter` is the `lock` statement written out, and as re-entrant.
using PalLang;
using System.Threading;

public static class MonitorEnter
{
    public static void Enter(object gate)
    {
        Monitor.Enter(gate);
    }
}
