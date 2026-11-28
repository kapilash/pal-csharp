// EXPECT-PULSE: Seq.index (Seq.upd (J.all (Seq.length pre_a)) (I32.v var_i) false) (I32.v var_i)
// R35.7. Two moves out of one slot. C# lets two locals alias one row; the ownership
// discipline does not, because the first `take` emptied the slot. This is incompleteness
// (the array version of F16), and it is refused, never mis-proved.
using PalLang;

public static class JaggedTakeTwice
{
    [Requires("0 <= i && i < a.Length && a[i] != null")]
    public static int Twice(int[]?[] a, int i)
    {
        var b = a[i];
        // MARKER
        var c = a[i];
        a[i] = b;
        return 0;
    }
}
