// EXPECT-PULSE: J.pts_to var_a pre_a (Seq.upd (J.all
// R35.3. `var b = a[i];` moves row `i` out of the slot, and nothing puts one back. The
// method's contract hands the caller `a` with every slot holding its row (`J.full`), so
// the hole is caught where the method ends: there is no frontend rule about it.
using PalLang;

public static class JaggedHoleAtExit
{
    [Requires("0 <= i && i < a.Length && a[i] != null")]
    public static int Leak(int[][] a, int i)
    {
        var b = a[i];
        // MARKER
        return b.Length;
    }
}
