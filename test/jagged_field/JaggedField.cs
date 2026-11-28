using PalLang;

// R35.8: a class that owns a jagged array as a field. It is a buffer pool's free list
// without the lock: `Take` hands a buffer out, `Put` takes one back.
[Spec]
public struct ShelfModel
{
    public SpecInt Count;
    public SpecInt Capacity;
    public SpecInt Size;
}

[Invariant("0 <= count && count <= slots.Length")]
[Invariant("Forall((int k) => Implies(0 <= k && k < count, slots[k] != null && slots[k].Length == size))")]
public sealed class Shelf
{
    private readonly int size;
    private byte[]?[] slots;
    private int count;

    [Model]
    private ShelfModel Model => new ShelfModel { Count = count, Capacity = slots.Length, Size = size };

    [Spec] public SpecInt Count => Model.Count;
    [Spec] public SpecInt Capacity => Model.Capacity;
    [Spec] public SpecInt Size => Model.Size;

    [Requires("0 <= capacity && 0 <= size")]
    [Ensures("@this.Count == 0 && @this.Capacity == capacity && @this.Size == size")]
    public Shelf(int capacity, int size)
    {
        this.size = size;
        slots = new byte[capacity][];
        count = 0;
    }

    // R35.4 then R35.5: the top buffer moves out, and its slot is filled with null.
    [Requires("@this.Count > 0")]
    [Ensures("@this.Count == Old(@this.Count) - 1")]
    [Ensures("@this.Capacity == Old(@this.Capacity) && @this.Size == Old(@this.Size)")]
    [Ensures("Result.Length == @this.Size")]
    public byte[] Take()
    {
        count = count - 1;
        var b = slots[count];
        slots[count] = null;
        return b!;
    }

    // R35.5: a buffer of the right size moves in, if there is room. Otherwise it is dropped,
    // which is what the garbage collector does with it. (Written with an early return: an
    // `if` whose arm writes `count` and then falls through to the end loses the array
    // field's ownership at the join, for a flat array field as much as a jagged one.)
    [Ensures("@this.Capacity == Old(@this.Capacity) && @this.Size == Old(@this.Size)")]
    [Ensures("@this.Count >= Old(@this.Count)")]
    public void Put([Consumes] byte[] b)
    {
        if (count >= slots.Length || b.Length != size)
            return;
        slots[count] = b;
        count = count + 1;
    }
}
