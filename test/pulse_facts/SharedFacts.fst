module SharedFacts
#lang-pulse

/// §34 probe: the image of a shared class, written by hand-executing R34.3–R34.10 over
/// Pulse.Lib.Conc. The C# is
///
/// ```csharp
/// [Invariant("0 <= _count && _count <= _limit")]
/// public sealed class Tally
/// {
///     private readonly SemaphoreSlim _gate = new SemaphoreSlim(1, 1);
///     private readonly int _limit;
///     [GuardedBy("_gate")] private int _count;
///
///     [Spec] public SpecInt Limit => _limit;
///
///     [Requires("0 <= limit")] [Ensures("@this.Limit == limit")]
///     public Tally(int limit) { _limit = limit; _count = 0; }
///
///     public bool TryBump()
///     {
///         _gate.Wait();
///         bool ok = _count < _limit;
///         if (ok) _count = _count + 1;
///         _gate.Release();
///         return ok;
///     }
/// }
/// ```
///
/// and a client that runs `TryBump` on two threads and joins both.

open Pulse
module B = Pulse.Lib.Box
module L = Pulse.Lib.Conc.Lock
module T = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32
module TC = FStar.Tactics.Typeclasses

(* ------------------------------ representation (R34.4) ------------------------------ *)

noeq type class_Tally__guarded = { fld__count: I32.t }

noeq type class_Tally__raw = {
  fld__gate: L.lock;
  fld__cell: B.box class_Tally__guarded;
  fld__limit: I32.t;
}

let class_Tally = B.box class_Tally__raw

/// Everything in the record but the lock: what the lock invariant may mention. It is a
/// separate record because the lock is created *from* the invariant (`L.new_lock v`), so
/// the invariant cannot be stated about a record that already contains the lock.
noeq type class_Tally__frozen = {
  frz__cell: B.box class_Tally__guarded;
  frz__limit: I32.t;
}

let class_Tally__frozen_of (r: class_Tally__raw) : class_Tally__frozen =
  { frz__cell = r.fld__cell; frz__limit = r.fld__limit }

(* ------------------------------ the lock invariant (R34.5) ------------------------------ *)

let class_Tally__locked (f: class_Tally__frozen) : slprop =
  exists* (g: class_Tally__guarded).
    B.pts_to f.frz__cell g **
    pure (0 <= I32.v g.fld__count /\ I32.v g.fld__count <= I32.v f.frz__limit)

instance is_send_class_Tally__locked (f: class_Tally__frozen) : is_send (class_Tally__locked f) =
  TC.solve

(* ------------------------------ the handle (R34.6) ------------------------------ *)

let class_Tally__shared ([@@@mkey] this: class_Tally) (r: class_Tally__raw) : slprop =
  exists* (p: perm).
    B.pts_to this #p r **
    L.lock_alive r.fld__gate #p (class_Tally__locked (class_Tally__frozen_of r))

ghost
fn class_Tally__dup (this: class_Tally) (r: class_Tally__raw) ()
  : duplicable_f (class_Tally__shared this r) =
{
  unfold (class_Tally__shared this r);
  B.share this;
  L.share r.fld__gate;
  fold (class_Tally__shared this r);
  fold (class_Tally__shared this r);
}

instance duplicable_class_Tally__shared (this: class_Tally) (r: class_Tally__raw)
  : duplicable (class_Tally__shared this r) = { dup_f = class_Tally__dup this r }

instance is_send_class_Tally__shared (this: class_Tally) (r: class_Tally__raw)
  : is_send (class_Tally__shared this r) =
  TC.solve

/// `[Spec] Limit`: a function of the frozen record (R34.5), so it needs no `Old`.
let spec_Tally_Limit (r: class_Tally__raw) : int = I32.v r.fld__limit

(* ------------------------------ construction is publication (R34.8) ------------------------------ *)

fn func_Tally__ctor (var_limit: I32.t)
  requires pure (0 <= I32.v var_limit)
  returns  var_result: class_Tally
  ensures  exists* (r: class_Tally__raw).
             class_Tally__shared var_result r ** pure (spec_Tally_Limit r == I32.v var_limit)
{
  // The constructor body, writing the guarded cell.
  let cell = B.alloc ({ fld__count = 0l } <: class_Tally__guarded);
  let f : class_Tally__frozen = { frz__cell = cell; frz__limit = var_limit };
  rewrite (B.pts_to cell ({ fld__count = 0l })) as (B.pts_to f.frz__cell ({ fld__count = 0l }));
  fold (class_Tally__locked f);
  // Publication: the lock is created holding the invariant, then the object around it.
  let gate = L.new_lock (class_Tally__locked f);
  let r : class_Tally__raw = { fld__gate = gate; fld__cell = cell; fld__limit = var_limit };
  rewrite (L.lock_alive gate (class_Tally__locked f))
       as (L.lock_alive r.fld__gate #1.0R (class_Tally__locked (class_Tally__frozen_of r)));
  let var_result = B.alloc r;
  fold (class_Tally__shared var_result r);
  var_result
}

(* ------------------------------ the critical section (R34.7) ------------------------------ *)

divergent
fn func_Tally_TryBump (var_this: class_Tally) (#pre_this: erased class_Tally__raw)
  preserves class_Tally__shared var_this pre_this
  returns  var_result: bool
{
  unfold (class_Tally__shared var_this pre_this);
  let t0 = B.op_Bang var_this;
  // _gate.Wait();
  L.acquire t0.fld__gate;
  unfold (class_Tally__locked (class_Tally__frozen_of pre_this));
  // bool ok = _count < _limit;
  let t1 = B.op_Bang t0.fld__cell;
  let var_ok = I32.lt t1.fld__count t0.fld__limit;
  // if (ok) _count = _count + 1;
  if (var_ok) {
    B.op_Colon_Equals t0.fld__cell ({ t1 with fld__count = I32.add t1.fld__count 1l });
  };
  // _gate.Release();
  fold (class_Tally__locked (class_Tally__frozen_of pre_this));
  L.release t0.fld__gate;
  fold (class_Tally__shared var_this pre_this);
  var_ok
}

(* ------------------------------ threads (R34.10) ------------------------------ *)

/// The body of `new Thread(() => Bumper(t))`, where `Bumper` is a verified method.
divergent
fn func_Client_Bumper (var_t: class_Tally) (#pre_t: erased class_Tally__raw) ()
  requires class_Tally__shared var_t pre_t
  ensures  class_Tally__shared var_t pre_t
{
  let _ = func_Tally_TryBump var_t;
  ()
}

/// ```csharp
/// var tally = new Tally(10);
/// var a = new Thread(() => Bumper(tally)); var b = new Thread(() => Bumper(tally));
/// a.Start(); b.Start();
/// tally.TryBump();
/// a.Join(); b.Join();
/// ```
divergent
fn func_Client_Race (_: unit)
  requires emp
  ensures  emp
{
  let var_tally = func_Tally__ctor 10l;
  with r. assert (class_Tally__shared var_tally r);
  // Each capture of a shared reference is a `dup` (R34.6).
  dup (class_Tally__shared var_tally r) ();
  let var_a = T.create (class_Tally__shared var_tally r) (class_Tally__shared var_tally r)
                       (func_Client_Bumper var_tally #r);
  dup (class_Tally__shared var_tally r) ();
  let var_b = T.create (class_Tally__shared var_tally r) (class_Tally__shared var_tally r)
                       (func_Client_Bumper var_tally #r);
  T.start var_a;
  T.start var_b;
  let _ = func_Tally_TryBump var_tally;
  T.join var_a;
  T.join var_b;
  drop_ (class_Tally__shared var_tally r);
  drop_ (class_Tally__shared var_tally r);
  drop_ (class_Tally__shared var_tally r);
}

(* ------------------------------ what must fail ------------------------------ *)

/// A guarded field written without `Wait()`: the guarded cell is in the lock, not here.
/// (Must fail at the write, on `B.pts_to t0.fld__cell _`.)
[@@expect_failure]
fn bump_unlocked (var_this: class_Tally) (#pre_this: erased class_Tally__raw)
  preserves class_Tally__shared var_this pre_this
{
  unfold (class_Tally__shared var_this pre_this);
  let t0 = B.op_Bang var_this;
  B.op_Colon_Equals t0.fld__cell ({ fld__count = 0l });
  fold (class_Tally__shared var_this pre_this);
}

/// `Release()` that breaks the invariant: `_count = -1` before releasing.
/// (Must fail at the `fold` before `L.release`, on the invariant's `pure`.)
[@@expect_failure]
divergent
fn release_broken (var_this: class_Tally) (#pre_this: erased class_Tally__raw)
  preserves class_Tally__shared var_this pre_this
{
  unfold (class_Tally__shared var_this pre_this);
  let t0 = B.op_Bang var_this;
  L.acquire t0.fld__gate;
  unfold (class_Tally__locked (class_Tally__frozen_of pre_this));
  B.op_Colon_Equals t0.fld__cell ({ fld__count = (-1l) });
  fold (class_Tally__locked (class_Tally__frozen_of pre_this));
  L.release t0.fld__gate;
  fold (class_Tally__shared var_this pre_this);
}

/// `Release()` without `Wait()`. (Must fail at `L.release`, on `L.lock_acquired`.)
[@@expect_failure]
fn release_unheld (var_this: class_Tally) (#pre_this: erased class_Tally__raw)
  preserves class_Tally__shared var_this pre_this
{
  unfold (class_Tally__shared var_this pre_this);
  let t0 = B.op_Bang var_this;
  L.release t0.fld__gate;
  fold (class_Tally__shared var_this pre_this);
}
