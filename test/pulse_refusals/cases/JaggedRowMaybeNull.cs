// EXPECT-PULSE: not (A.is_null (fst (Seq.index pre_a
// R35.4. `a[i][0]` reads through row `i`, which may be `null` (every slot of `new T[n][]`
// is). The transient use opens the row with `NA.elim`, which owes `a[i] != null`, so a
// `NullReferenceException` is ruled out by proof: without that precondition, this fails.
using PalLang;

public static class JaggedRowMaybeNull
{
    [Requires("0 <= i && i < a.Length")]
    public static int First(int[][] a, int i)
    {
        // MARKER
        return a[i][0];
    }
}
