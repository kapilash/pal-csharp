using PalLang;
using System.Threading;

// doc/translation.md R36.4: zero-copy handoff. A buffer rented from a shared pool is
// posted to a worker, which owns it outright once received, writes it and returns it to
// the pool. The feeder cannot touch a buffer after posting it.
[Invariant("0 <= _size")]
[Invariant("0 <= _count && _count <= _slots.Length")]
[Invariant("Forall((int k) => Implies(0 <= k && k < _count, _slots[k] != null && _slots[k].Length == _size))")]
public sealed class BufferPool
{
    private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
    private readonly int _size;
    [GuardedBy("_gate")] private readonly byte[]?[] _slots;
    [GuardedBy("_gate")] private int _count;

    [Spec] public SpecInt Size => _size;

    // R34.8: the free list is built here, and handed to the lock when the object is published.
    [Requires("0 <= capacity && 0 <= size")]
    [Ensures("@this.Size == size")]
    public BufferPool(int capacity, int size)
    {
        _size = size;
        _slots = new byte[capacity][];
        _count = 0;
    }

    // R35.4 under the lock: the top buffer moves out to the caller, and its slot is
    // emptied before the lock is released. An empty pool allocates a fresh buffer, after
    // releasing the lock: its size is a fact of the handle (R34.5).
    [Ensures("Result.Length == @this.Size")]
    public byte[] Rent()
    {
        _gate.Wait();
        if (_count == 0)
        {
            _gate.Release();
            return new byte[_size];
        }
        _count = _count - 1;
        var b = _slots[_count];
        _slots[_count] = null;
        _gate.Release();
        return b!;
    }

    // R35.5 under the lock: a buffer of the right size moves in if there is room, and is
    // otherwise dropped, as the garbage collector would drop it.
    public void Return([Consumes] byte[] b)
    {
        _gate.Wait();
        if (_count >= _slots.Length || b.Length != _size)
        {
            _gate.Release();
            return;
        }
        _slots[_count] = b;
        _count = _count + 1;
        _gate.Release();
    }
}

public static class Pipeline
{
    public static void Work(MailboxReader<byte[]> inbox, BufferPool pool)
    {
        while (inbox.Receive(out var b))
        {
            if (b.Length > 0) b[0] = 1;
            pool.Return(b);
        }
    }

    public static void Feed(MailboxWriter<byte[]> outbox, BufferPool pool)
    {
        var b = pool.Rent();
        outbox.Post(b);
    }

    // The worker and the feeder share the pool (R34.6) and split the mailbox (R36.6).
    public static void Run()
    {
        var pool = new BufferPool(4, 16);
        var (outbox, inbox) = Mailbox.Create<byte[]>(2);
        var worker = new Thread(() => Work(inbox, pool));
        var feeder = new Thread(() => Feed(outbox, pool));
        worker.Start();
        feeder.Start();
        Feed(outbox, pool);
        feeder.Join();
        outbox.Complete();
        worker.Join();
    }
}
