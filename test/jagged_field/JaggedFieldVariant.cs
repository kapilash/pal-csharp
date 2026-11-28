using PalLang;

// The same contracts as JaggedField.cs, written differently: other names, the stack
// pointer moved after the slot is emptied rather than before, the length check first in
// `Store`, and the allocation's length named.
[Spec]
public struct RackModel
{
    public SpecInt Used;
    public SpecInt Room;
    public SpecInt Width;
}

[Invariant("0 <= used && used <= cells.Length")]
[Invariant("Forall((int k) => Implies(0 <= k && k < used, cells[k] != null && cells[k].Length == width))")]
public sealed class Rack
{
    private readonly int width;
    private byte[]?[] cells;
    private int used;

    [Model]
    private RackModel Model => new RackModel { Used = used, Room = cells.Length, Width = width };

    [Spec] public SpecInt Used => Model.Used;
    [Spec] public SpecInt Room => Model.Room;
    [Spec] public SpecInt Width => Model.Width;

    [Requires("0 <= room && 0 <= width")]
    [Ensures("@this.Used == 0 && @this.Room == room && @this.Width == width")]
    public Rack(int room, int width)
    {
        int n = room;
        cells = new byte[n][];
        this.width = width;
        used = 0;
    }

    [Requires("@this.Used > 0")]
    [Ensures("@this.Used == Old(@this.Used) - 1")]
    [Ensures("@this.Room == Old(@this.Room) && @this.Width == Old(@this.Width)")]
    [Ensures("Result.Length == @this.Width")]
    public byte[] Fetch()
    {
        int top = used - 1;
        byte[]? found = cells[top];
        cells[top] = null;
        used = top;
        return found!;
    }

    [Ensures("@this.Room == Old(@this.Room) && @this.Width == Old(@this.Width)")]
    [Ensures("@this.Used >= Old(@this.Used)")]
    public void Store([Consumes] byte[] buffer)
    {
        if (buffer.Length != width) return;
        if (used == cells.Length) return;
        cells[used] = buffer;
        used = used + 1;
    }
}
