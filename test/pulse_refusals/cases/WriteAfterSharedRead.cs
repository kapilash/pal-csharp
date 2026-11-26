// EXPECT-PULSE: A.pts_to
using PalLang;

public static class SharedArrayReadWrite
{
    [Requires("a.Length > 0")]
    public static void ReplaceFirst(int[] a)
    {
        a[0] = 1;
    }

    [Requires("a.Length > 0 && b.Length > 0")]
    public static bool FirstValuesMatch([Frac("p")] int[] a, [Frac("q")] int[] b)
    {
        return a[0] == b[0];
    }

    [Requires("a.Length > 0")]
    public static void ReadThenWriteWithoutGather(int[] a)
    {
        Pal.Share(a);
        FirstValuesMatch(a, a);
        // MARKER
        ReplaceFirst(a);
        FirstValuesMatch(a, a);
    }
}
