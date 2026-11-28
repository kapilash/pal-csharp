// EXPECT: PALCS0751
// R35.6. A jagged array initializer would lower to an allocation and a write per row; it
// is refused until a rule says so. Allocate with `new T[n][]` and assign each row.
using PalLang;

public static class JaggedInitializer
{
    public static int[][] Make(int[] a, int[] b) => new int[][] { a, b };
}
