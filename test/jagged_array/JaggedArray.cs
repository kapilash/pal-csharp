using PalLang;

// doc/translation.md §35: arrays of arrays. Each method exercises one rule.
public static class Rows
{
    // R35.2, R35.4: `a[i].Length` is a transient use of the row; `a[i] != null` is owed.
    [Requires("0 <= i && i < a.Length && a[i] != null")]
    [Ensures("a.Length == Old(a.Length)")]
    [Ensures("Result == a[i].Length")]
    public static int RowLength(int[][] a, int i) => a[i].Length;

    // R35.4: reading an element through the row.
    [Requires("0 <= i && i < a.Length && a[i] != null")]
    [Requires("0 <= j && j < a[i].Length")]
    [Ensures("Result == Old(a[i][j])")]
    public static int Peek(int[][] a, int i, int j) => a[i][j];

    // R35.4: writing an element through the row; the row comes back with the write in it.
    [Requires("0 <= i && i < a.Length && a[i] != null")]
    [Requires("0 <= j && j < a[i].Length")]
    [Ensures("a.Length == Old(a.Length)")]
    [Ensures("a[i].Length == Old(a[i].Length)")]
    [Ensures("a[i][j] == v")]
    public static void Poke(int[][] a, int i, int j, int v)
    {
        a[i][j] = v;
    }

    // R35.4 then R35.5: the row moves out with its reference, and the slot is filled with null.
    [Requires("0 <= i && i < a.Length && a[i] != null")]
    [Ensures("a.Length == Old(a.Length)")]
    [Ensures("a[i] == null")]
    [Ensures("Result.Length == Old(a[i].Length)")]
    public static int[] Take(int[]?[] a, int i)
    {
        var b = a[i]!;
        a[i] = null;
        return b;
    }

    // R35.5: an owned array moves into a slot. The method keeps it, so it says `[Consumes]`,
    // as it would to store it in a field (R4.12b).
    [Requires("0 <= i && i < a.Length")]
    [Ensures("a.Length == Old(a.Length)")]
    [Ensures("a[i] != null && a[i].Length == Old(b.Length)")]
    public static void Put(int[]?[] a, int i, [Consumes] int[] b)
    {
        a[i] = b;
    }

    // R35.6: `new T[n][]`.
    [Requires("0 <= n")]
    [Ensures("Result.Length == n")]
    public static int[][] Fresh(int n) => new int[n][];
}
