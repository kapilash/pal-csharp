# F* Team Talk Feedback — Notes & Analysis

Notes on the three main technical questions/comments from presenting [talk.tex](talk.tex) to the F* team.

---

## 1. "Pulse supports re-entrant locks" (and splitting permissions)

### What happened in the talk
Slide 7 (`Lock: non-re-entrancy is part of the contract`) showed `Pulse.Lib.Conc.Lock.fsti`:
```pulse
val lock_alive ([@@@mkey] l:lock) (#p:perm) (v:slprop) : slprop
val lock_acquired (l:lock) : slprop     (* NOT is_send *)

divergent
fn acquire (#v:slprop) (#p:perm) (l:lock)
  preserves lock_alive l #p v
  ensures v
  ensures lock_acquired l
```
and argued that re-entrant locks (like C#'s `lock`/`Monitor`) cannot bind to it, so `pal-csharp` refuses them and requires `SemaphoreSlim(1,1)`.

### Diagnosis: what was right vs. what was overstated

| Layer | Verdict | Details |
|---|---|---|
| **Pulse stdlib** | Nothing missed | Pulse's stdlib (`tools/fstar/lib/fstar/pulse/pulse/lib/`) only ships `Pulse.Lib.SpinLock` (non-re-entrant CAS spinlock), `Pulse.Lib.Mutex` (thin wrapper over `SpinLock`), `Pulse.Lib.RWLock`, and `Pulse.Lib.CountingSemaphore`. There is no ready-made `ReentrantLock` module you overlooked. |
| **`pulse-conc` (`Conc.Lock`)** | Soundness argument is **100% right** for *this* interface | Because `acquire` preserves `lock_alive l #p v` and requires nothing proving the current thread does not already hold `l`, a second `acquire l` on the same thread is well-typed and hands out `v` a second time. Binding a re-entrant runtime lock to `Conc.Lock.fsti` really would let a client derive `v ** v` → `False`. |
| **`pal-csharp`** | Sound, but ergonomically restrictive | Refusing `lock`/`Monitor` and requiring `SemaphoreSlim(1,1)` is sound given `Conc.Lock`. Supporting idiomatic C# `lock (_gate) { ... }` would require a separate re-entrant lock contract in `pulse-conc` plus hold-depth/non-re-entry tracking in the translator and C# annotations. |
| **Talk framing** | **Overstated** | Slide 7 reads as if Pulse / separation logic *cannot* model re-entrant locks. In fact, non-re-entrancy is a property of *`SpinLock`'s simple contract*, not a limitation of Pulse. |

### How Pulse *does* support re-entrant locks (permission splitting)

There are two closely related permission-splitting mechanisms in Pulse:

#### A. Splitting the lock's ownership/depth ghost permission between the invariant and the thread
In `Pulse.Lib.SpinLock-model.fst`, a ghost ref `l.gr` is already split into `0.5R` inside the lock invariant and `0.5R` in `lock_acquired l`.

For a re-entrant lock, you generalize that ghost state using Pulse's thread locations (`loc tid`, `on tid p` in `Pulse.Lib.Core.fsti`):
- Track `(owner: option loc_id, depth: nat)` (or per-thread depth), splitting its ghost permission between the lock invariant and a **thread-local** (non-`is_send`, pinned with `on tid`) predicate `lock_held l n` (`n : nat` = this thread's current hold count; `n = 0` means "not held by this thread").
- Then `acquire` and `release` are indexed by `n`:
  ```pulse
  (* Outer acquire: n = 0 -> 1, hands out v ONCE *)
  divergent
  fn acquire (#v:slprop) (#p:perm) (#n:nat) (l:rlock)
    preserves lock_alive l #p v
    requires  lock_held l n
    ensures   lock_held l (n + 1)
    ensures   (if n = 0 then v else emp)

  (* Outer release: n = 1 -> 0, restores v; inner release: n > 1 -> n - 1 *)
  fn release (#v:slprop) (#p:perm) (#n:pos) (l:rlock)
    preserves lock_alive l #p v
    requires  lock_held l n
    requires  (if n = 1 then v else emp)
    ensures   lock_held l (n - 1)
  ```
- Because `lock_held l 0` is consumed on the first acquire and replaced by `lock_held l 1`, the same thread can never take the `n = 0` path twice, so `v` is never duplicated.

#### B. Splitting fractional permissions on `v` itself across re-entrant calls
- When an outer method holds `lock_held l 1` and `v` and calls a helper that re-enters the lock, the outer method can **split its fractional permission** on the guarded state (e.g., passing `#(p/2)` of `v`, or passing `v` itself along with `lock_held l 1`), so the re-entrant helper accesses the guarded data without ever minting a fresh `1.0R` copy of `v`.
- For read-only re-entry, `Pulse.Lib.RWLock` already does this directly: `acquire_reader` hands out a fraction `pred f` via fractional permission splitting, so multiple acquisitions (even by the same thread) never exceed `1.0R`.

### Accurate phrasing for future talks
> *Our simple `Conc.Lock` contract (matching `Pulse.Lib.SpinLock`) requires non-re-entrancy because `acquire` unconditionally hands out `v`. Pulse itself can model re-entrant locks (like C#'s `lock`/`Monitor`) by tracking per-thread hold depth and splitting permissions so re-entry never duplicates `v`; we chose the non-re-entrant contract to keep the library and C# annotations minimal.*

---

## 2. Go channels: can one send a channel inside a channel?

### Short answer
- **`pulse-conc` and `Pulse.Lib.Go.Chan`: Yes.**
- **`pal-go` translator today: Not yet** (frontend rejects it with `PG0201`).

### Details

1. **Pulse / `pulse-conc` layer (`Pulse.Lib.Conc.Chan.fsti`, `Pulse.Lib.Go.Chan.fsti`):**
   - `val chan (a:Type0) : Type0` stays in `Type0`, so `chan (chan a)` has no universe issues.
   - Both `chan_live` and `chan_open` have `is_send` instances, so a channel's ownership (`exists* p. chan_live c #p inv`, plus optionally `chan_open c #q`) can be used as the outer channel's `inv : chan a -> slprop` and proved `is_send`.
   - **`pal-csharp` already does this on `pulse-conc`**: `Ask<TReq, TResp>` sends a record `{ req: a; rep: C.chan b }` carrying `C.chan_live rep #(1/2) _ ** C.chan_open rep #1.0R` over an outer `C.chan (ask a b)`.

2. **`pal-go` frontend (`pal-go/internal/frontend/types.go`, `isSupportedChanElem`):**
   - Currently only allows:
     - `int`, `bool`, `string`
     - plain (non-mutex, non-owning) structs
     - slices (of non-owning element types)
     - pointers (to mutex structs or protected field types)
   - `*ir.ChanType` is not in that switch, so `chan (chan T)` fails with `PG0201: channel element type ... is not supported yet`.

3. **What supporting `chan (chan T)` in `pal-go` would require:**
   - No changes to `pulse-conc`.
   - Two frontend/emitter design decisions:
     1. **Transfer of `chan_open`**:
        - `<-chan T` element: only a split share of `chan_live` moves (no `chan_open`).
        - `chan<- T` / `chan T` element: decide whether sending splits `chan_live` + `chan_open` (both sides can send, neither can `close` without gathering) or moves `chan_open #1.0R` exclusively (e.g. via `//pal:consumes`, enabling Go's request/reply pattern where the responder sends and closes the reply channel).
     2. **Default value for `recv_ok`**: `recv_ok` takes a dummy `def: a`, whereas `chan a` has no pure zero value in Pulse (solvable via `try_recv` or `option (chan a)`).

---

## 3. Go channels: can one write to a channel and read from it?

### Short answer
**Yes** — both in `pulse-conc` / `Pulse.Lib.Go.Chan` and in `pal-go`.

### Details
- A bidirectional Go channel (`chan T`, `ChanBoth` in `pal-go/internal/ir/ir.go`) carries `chan_live c #p inv ** chan_open c #q`.
- Both `send` (`ch <- x`) and `recv` / `recv_ok` (`<-ch`, `v, ok := <-ch`) **preserve** `chan_live` and `chan_open`.
- Therefore:
  - The **same goroutine/function** can write to and read from the same `chan T` (e.g. `ch := make(chan int, 1); ch <- 1; x := <-ch`).
  - **Multiple goroutines** can each hold a split share of `chan_live` + `chan_open` and both send and receive on the same `chan T`.
  - (By contrast, `pal-csharp`'s `Mailbox` intentionally splits one channel into separate `MailboxWriter<T>` and `MailboxReader<T>` endpoints.)

### Nuances
1. **Directional types** (`<-chan T`, `chan<- T`): enforce Go's directionality (`<-chan T` only carries `chan_live`, so it cannot send or close).
2. **After `close(ch)`**: `close` consumes `chan_open #1.0R`, so subsequent sends are statically rejected, while reads via `v, ok := <-ch` (which only need `chan_live`) still verify.
3. **Unbuffered self-send**: Because `send` and `recv` are `divergent` (partial correctness), `ch := make(chan int); ch <- 1; <-ch` on a single goroutine verifies in Pulse even though it deadlocks at runtime.
