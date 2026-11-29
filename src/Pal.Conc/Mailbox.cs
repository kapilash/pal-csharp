using System;
using System.Threading;

namespace PalLang;

/// <summary>
/// A bounded FIFO mailbox between threads (doc/translation.md §36), created as
/// <c>var (outbox, inbox) = Mailbox.Create&lt;T&gt;(capacity);</c>.
/// </summary>
/// <remarks>
/// <para>
/// This is the run-time counterpart of <c>Pulse.Lib.CSharp.Mailbox</c>, and that it
/// implements that contract is a <b>trusted claim</b>, as <c>SemaphoreSlim</c> implementing
/// <c>Pulse.Lib.Conc.Lock</c> is (R34.2). It is pinned by <c>test/trust-boundary.py</c>,
/// so a change to it is a change to what is trusted. It lives in <c>Pal.Conc</c>,
/// which only a program that uses a mailbox references (doc/translation.md R36.1). The claim is: messages are received in
/// the order they were posted; <see cref="MailboxWriter{T}.Post"/> blocks while the mailbox
/// holds <c>capacity</c> messages; <see cref="MailboxReader{T}.Receive"/> blocks while it is
/// empty and not completed, and returns <c>false</c> once it is completed and empty;
/// <see cref="MailboxTag{T}.Post"/> blocks while the mailbox is full and not completed,
/// returns <c>false</c> without posting once it is completed, and otherwise posts and
/// returns <c>true</c>.
/// </para>
/// <para>
/// A verified program never posts after completing, nor completes twice (R36.6). Both
/// throw here, so an unverified caller that does is told so rather than losing a message.
/// </para>
/// </remarks>
public static class Mailbox
{
    /// <summary>A new mailbox: the writer may post and complete, the reader may receive.</summary>
    public static (MailboxWriter<T> Writer, MailboxReader<T> Reader) Create<T>(int capacity)
    {
        if (capacity < 1) throw new ArgumentOutOfRangeException(nameof(capacity), "A mailbox holds at least one message.");
        var queue = new MailboxQueue<T>(capacity);
        return (new MailboxWriter<T>(queue), new MailboxReader<T>(queue));
    }
}

/// <summary>The posting end of a mailbox (doc/translation.md R36.2).</summary>
public sealed class MailboxWriter<T>
{
    private readonly MailboxQueue<T> _queue;
    internal MailboxWriter(MailboxQueue<T> queue) => _queue = queue;

    /// <summary>Post a message, waiting while the mailbox is full. The message moves into the mailbox.</summary>
    public void Post(T message) => _queue.Post(message);

    /// <summary>No more messages will be posted. The reader drains what is left, then stops.</summary>
    public void Complete() => _queue.Complete();

    /// <summary>
    /// A tag of this mailbox (doc/translation.md R36.9): it posts, freely copied, and is told
    /// by <see cref="MailboxTag{T}.Post"/> returning <c>false</c> once the mailbox is complete.
    /// </summary>
    public MailboxTag<T> Tag() => new(_queue);
}

/// <summary>A posting reference that cannot complete the mailbox (doc/translation.md R36.9).</summary>
public sealed class MailboxTag<T>
{
    private readonly MailboxQueue<T> _queue;
    internal MailboxTag(MailboxQueue<T> queue) => _queue = queue;

    /// <summary>
    /// Post a message, waiting while the mailbox is full; <c>false</c>, and nothing posted,
    /// once the mailbox is complete.
    /// </summary>
    public bool Post(T message) => _queue.PostOpen(message);
}

/// <summary>The receiving end of a mailbox (doc/translation.md R36.2).</summary>
public sealed class MailboxReader<T>
{
    private readonly MailboxQueue<T> _queue;
    internal MailboxReader(MailboxQueue<T> queue) => _queue = queue;

    /// <summary>
    /// The next message, waiting while the mailbox is empty; <c>false</c> once it is
    /// completed and empty. Written <c>while (inbox.Receive(out var m)) { … }</c>.
    /// </summary>
    public bool Receive(out T message) => _queue.Receive(out message);
}

/// <summary>The queue: a ring buffer over a plain array, under one monitor.</summary>
internal sealed class MailboxQueue<T>(int capacity)
{
    private readonly T[] _items = new T[capacity];
    private readonly object _gate = new();
    private int _head;
    private int _count;
    private bool _completed;

    public void Post(T message)
    {
        lock (_gate)
        {
            while (_count == _items.Length && !_completed) Monitor.Wait(_gate);
            if (_completed) throw new InvalidOperationException("Post after Complete.");
            _items[(_head + _count) % _items.Length] = message;
            _count++;
            Monitor.PulseAll(_gate);
        }
    }

    public bool PostOpen(T message)
    {
        lock (_gate)
        {
            while (_count == _items.Length && !_completed) Monitor.Wait(_gate);
            if (_completed) return false;
            _items[(_head + _count) % _items.Length] = message;
            _count++;
            Monitor.PulseAll(_gate);
            return true;
        }
    }

    public void Complete()
    {
        lock (_gate)
        {
            if (_completed) throw new InvalidOperationException("Complete called twice.");
            _completed = true;
            Monitor.PulseAll(_gate);
        }
    }

    public bool Receive(out T message)
    {
        lock (_gate)
        {
            while (_count == 0 && !_completed) Monitor.Wait(_gate);
            if (_count == 0)
            {
                message = default!;
                return false;
            }
            message = _items[_head];
            _items[_head] = default!;
            _head = (_head + 1) % _items.Length;
            _count--;
            Monitor.PulseAll(_gate);
            return true;
        }
    }
}
