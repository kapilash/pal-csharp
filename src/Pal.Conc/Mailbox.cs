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
/// returns <c>true</c>; <see cref="Answer{T}.Await"/> waits until <see cref="Ask{TReq, TResp}.Reply"/>
/// has been called once, and returns what it was given.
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

/// <summary>
/// A request and the one right to answer it (doc/translation.md R36.10). Received by a server
/// from a <c>MailboxReader&lt;Ask&lt;TReq, TResp&gt;&gt;</c>, and answered once with
/// <see cref="Reply"/>.
/// </summary>
public sealed class Ask<TReq, TResp>
{
    private readonly Answer<TResp> _answer;
    internal Ask(TReq request, Answer<TResp> answer) { Request = request; _answer = answer; }

    /// <summary>What was asked.</summary>
    public TReq Request { get; }

    /// <summary>The one reply. A second throws: a verified server replies exactly once.</summary>
    public void Reply(TResp response) => _answer.Set(response);
}

/// <summary>The client's half of a request: <see cref="Await"/> waits for the one reply.</summary>
public sealed class Answer<T>
{
    private readonly object _gate = new();
    private T _value = default!;
    private bool _set;

    internal void Set(T value)
    {
        lock (_gate)
        {
            if (_set) throw new InvalidOperationException("Reply called twice.");
            _value = value;
            _set = true;
            Monitor.PulseAll(_gate);
        }
    }

    /// <summary>The reply, waiting until it is sent.</summary>
    public T Await()
    {
        lock (_gate)
        {
            while (!_set) Monitor.Wait(_gate);
            return _value;
        }
    }
}

/// <summary>Posting a request (doc/translation.md R36.10).</summary>
public static class MailboxAsk
{
    /// <summary>Post <paramref name="request"/> with a fresh reply right; the answer is the caller's.</summary>
    public static Answer<TResp> Ask<TReq, TResp>(this MailboxWriter<Ask<TReq, TResp>> outbox, TReq request)
    {
        var answer = new Answer<TResp>();
        outbox.Post(new Ask<TReq, TResp>(request, answer));
        return answer;
    }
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
