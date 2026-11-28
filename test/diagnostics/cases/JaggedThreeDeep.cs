// EXPECT: PALCS0750
// §35. Exactly one level of nesting is in scope: `T[][]`. A third level has no rule.
using PalLang;

public static class JaggedThreeDeep
{
    public static int[][][] Make(int n) => new int[n][][];
}
