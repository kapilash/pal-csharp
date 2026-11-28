// EXPECT: PALCS0740
// R34.2. `lock` is `Monitor`, which lets a holder re-enter; the re-entered code would be
// verified assuming an invariant its caller may have broken.
using PalLang;

public static class LockStatement
{
    private static readonly object Gate = new object();

    public static int Locked(int x)
    {
        lock (Gate) { return x; }
    }
}
