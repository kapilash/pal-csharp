using PalLang;

// The same contracts as JaggedArray.cs, written differently: other names, statement
// bodies where those were expression-bodied, a temporary for the element read, the
// write's value computed first, and the move out spelled with an explicit null test.
public static class RowsVariant
{
    [Requires("0 <= row && row < grid.Length && grid[row] != null")]
    [Ensures("grid.Length == Old(grid.Length)")]
    [Ensures("Result == grid[row].Length")]
    public static int Width(int[][] grid, int row)
    {
        int n = grid[row].Length;
        return n;
    }

    [Requires("0 <= row && row < grid.Length && grid[row] != null")]
    [Requires("0 <= col && col < grid[row].Length")]
    [Ensures("Result == Old(grid[row][col])")]
    public static int Get(int[][] grid, int row, int col)
    {
        int cell = grid[row][col];
        return cell;
    }

    [Requires("0 <= row && row < grid.Length && grid[row] != null")]
    [Requires("0 <= col && col < grid[row].Length")]
    [Ensures("grid.Length == Old(grid.Length)")]
    [Ensures("grid[row].Length == Old(grid[row].Length)")]
    [Ensures("grid[row][col] == value")]
    public static void Set(int[][] grid, int row, int col, int value)
    {
        int v = value;
        grid[row][col] = v;
    }

    [Requires("0 <= slot && slot < pool.Length && pool[slot] != null")]
    [Ensures("pool.Length == Old(pool.Length)")]
    [Ensures("pool[slot] == null")]
    [Ensures("Result.Length == Old(pool[slot].Length)")]
    public static int[] Detach(int[]?[] pool, int slot)
    {
        int[]? taken = pool[slot];
        pool[slot] = null;
        return taken!;
    }

    [Requires("0 <= slot && slot < pool.Length")]
    [Ensures("pool.Length == Old(pool.Length)")]
    [Ensures("pool[slot] != null && pool[slot].Length == Old(buffer.Length)")]
    public static void Attach(int[]?[] pool, int slot, [Consumes] int[] buffer)
    {
        pool[slot] = buffer;
    }

    [Requires("0 <= count")]
    [Ensures("Result.Length == count")]
    public static int[][] Make(int count)
    {
        int[][] made = new int[count][];
        return made;
    }
}
