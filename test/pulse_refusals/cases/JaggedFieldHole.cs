// EXPECT-PULSE: (FStar.Int32.v (FStar.Int32.sub _r4.fld_count 1l)) false == FStar.Seq.Base.create
// R35.8. A class whose jagged field is a free list hands a buffer out and forgets to null
// the slot it took it from. The object's invariant owns the field as `J.full`, so the
// hole is caught where the method gives the object back. A pool with this bug would
// hand the same buffer to two callers.
using PalLang;

[Invariant("0 <= count && count <= slots.Length")]
[Invariant("Forall((int k) => Implies(0 <= k && k < count, slots[k] != null))")]
public sealed class LeakyShelf
{
    private byte[]?[] slots;
    private int count;

    [Model]
    private SpecInt Model => count;

    [Spec] public SpecInt Count => Model;

    [Ensures("@this.Count == 0")]
    public LeakyShelf(int capacity)
    {
        slots = new byte[capacity < 0 ? 0 : capacity][];
        count = 0;
    }

    [Requires("@this.Count > 0")]
    public byte[] Take()
    {
        count = count - 1;
        var b = slots[count];
        // MARKER
        return b!;
    }
}
