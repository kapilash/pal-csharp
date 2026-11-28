// EXPECT-PULSE: A.pts_to
using PalLang;

public static class SharedArrayWrite
{
    [Requires("a.Length > 0")]
    public static void ReplaceFirst(int[] a)
    {
        a[0] = 1;
    }

    [Requires("a.Length > 0")]
    public static void WriteWithoutGather(int[] a)
    {
        Pal.Share(a);
        // MARKER
        ReplaceFirst(a);
    }
}
