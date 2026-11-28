// EXPECT-PULSE: Cannot prove: A.pts_to var_b
// R35.5. Writing `b` into a slot moves `b`'s array into the jagged array: the slot owns it
// now. A write through `b` afterwards is a write to memory this method no longer owns,
// which is the race a pool's `Return` followed by a stray write would be.
using PalLang;

public static class JaggedUseAfterPut
{
    [Requires("0 <= i && i < a.Length && b.Length > 0")]
    public static void PutThenWrite(int[]?[] a, int i, [Consumes] int[] b)
    {
        a[i] = b;
        // MARKER
        b[0] = 1;
    }
}
