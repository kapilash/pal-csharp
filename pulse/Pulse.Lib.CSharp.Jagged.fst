module Pulse.Lib.CSharp.Jagged
#lang-pulse

/// A C# jagged array, `T[][]`: an outer array of references, each `null` or an
/// inner `T[]` (doc/translation.md §35).
///
/// The outer array owns its references, and each **slot** may own the inner array
/// its reference names. Whether it does is a ghost flag, `own[i]`. A slot that does
/// not own its row has lent it out: `var b = a[i];` *takes* it (the row's resource
/// moves to `b`), and `a[i] = b;` *puts* one back. Between the two the slot is a
/// hole, and a method's contract, a loop invariant and an object invariant all
/// require every slot to own its row (`full`), so a hole cannot outlive the code
/// that made it. Nothing here is assumed.
///
///   rs  : the references, as `A.pts_to a rs` already has them
///   cs  : the rows' contents; a null row's are empty (`NullableArray`)
///   own : which slots hold their rows now

open Pulse
module A = Pulse.Lib.CSharp.Array
module NA = Pulse.Lib.CSharp.NullableArray
module Seq = FStar.Seq
module I32 = FStar.Int32
module T = FStar.Tactics

/// Slot `i`'s resource, if it owns its row.
let slot (#t: Type0) (r: A.array t) (p: perm) (c: Seq.seq t) (owned: bool) : slprop =
  if owned then NA.pts_to r #p c else emp

let same_length (#t: Type0) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool) : prop =
  Seq.length cs == Seq.length rs /\ Seq.length own == Seq.length rs

/// A slot index of all three sequences. Stated in the binder's type, not in a
/// `requires`, because Pulse checks an `ensures` without the `requires` in scope.
let ix (#t: Type0) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool) =
  i: nat { i < Seq.length rs /\ i < Seq.length cs /\ i < Seq.length own }

/// Slots `k ..`, as an iterated `**`.
let rec rows (#t: Type0) (p: perm) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool) (k: nat)
  : Tot slprop (decreases (Seq.length rs - k))
  = if k < Seq.length rs && k < Seq.length cs && k < Seq.length own
    then slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k) ** rows p rs cs own (k + 1)
    else emp

let pts_to (#t: Type0) ([@@@mkey] a: A.array (A.array t)) (#[T.exact (`1.0R)] p: perm)
           (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool) : slprop =
  A.pts_to a #p rs ** pure (same_length rs cs own) ** rows p rs cs own 0

/// Every slot owns its row: the state at every boundary (a contract, a loop head, a fold).
let all (n: nat) : Seq.seq bool = Seq.create n true

let full (#t: Type0) ([@@@mkey] a: A.array (A.array t)) (#[T.exact (`1.0R)] p: perm)
         (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) : slprop =
  pts_to a #p rs cs (all (Seq.length rs))

(* ------------------------------ rows: unfolding and framing ------------------------------ *)

let rows_cons (#t: Type0) (p: perm) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool) (k: nat)
  : Lemma (requires same_length rs cs own /\ k < Seq.length rs)
          (ensures rows p rs cs own k ==
                   (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k) ** rows p rs cs own (k + 1)))
  = ()

let rows_nil (#t: Type0) (p: perm) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool) (k: nat)
  : Lemma (requires same_length rs cs own /\ k >= Seq.length rs)
          (ensures rows p rs cs own k == emp)
  = ()

/// Slots that agree from `k` on (same flag, and same row where owned) are the same resource.
let rec rows_ext (#t: Type0) (p: perm)
                 (rs rs': Seq.seq (A.array t)) (cs cs': Seq.seq (Seq.seq t)) (own own': Seq.seq bool) (k: nat)
  : Lemma (requires same_length rs cs own /\ same_length rs' cs' own' /\
                    Seq.length rs == Seq.length rs' /\
                    (forall (j: nat). k <= j /\ j < Seq.length rs ==>
                       Seq.index own j == Seq.index own' j /\
                       (Seq.index own j ==> Seq.index rs j == Seq.index rs' j /\ Seq.index cs j == Seq.index cs' j)))
          (ensures rows p rs cs own k == rows p rs' cs' own' k)
          (decreases (Seq.length rs - k))
  = if k < Seq.length rs then rows_ext p rs rs' cs cs' own own' (k + 1) else ()

(* ------------------------------ a slot, opened and closed ------------------------------ *)

ghost
fn slot_elim (#t: Type0) (r: A.array t) (p: perm) (c: Seq.seq t)
  requires slot r p c true
  ensures  NA.pts_to r #p c
{
  unfold (slot r p c true);
}

ghost
fn slot_intro (#t: Type0) (r: A.array t) (p: perm) (c: Seq.seq t)
  requires NA.pts_to r #p c
  ensures  slot r p c true
{
  fold (slot r p c true);
}

ghost
fn slot_empty_elim (#t: Type0) (r: A.array t) (p: perm) (c: Seq.seq t)
  requires slot r p c false
  ensures  emp
{
  unfold (slot r p c false);
}

ghost
fn slot_empty_intro (#t: Type0) (r: A.array t) (p: perm) (c: Seq.seq t)
  requires emp
  ensures  slot r p c false
{
  fold (slot r p c false);
}

(* ------------------------------ take and put, on rows ------------------------------ *)

ghost
fn rec take_from (#t: Type0) (p: perm) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool)
                 (i: ix rs cs own) (k: nat)
  requires rows p rs cs own k
  requires pure (same_length rs cs own /\ k <= i /\ Seq.index own i)
  ensures  rows p rs cs (Seq.upd own i false) k
  ensures  NA.pts_to (Seq.index rs i) #p (Seq.index cs i)
  decreases (i - k)
{
  rows_cons p rs cs own k;
  rows_cons p rs cs (Seq.upd own i false) k;
  rewrite (rows p rs cs own k)
       as (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k) ** rows p rs cs own (k + 1));
  if (k = i) {
    rows_ext p rs rs cs cs own (Seq.upd own i false) (k + 1);
    rewrite (rows p rs cs own (k + 1)) as (rows p rs cs (Seq.upd own i false) (k + 1));
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k))
         as (slot (Seq.index rs i) p (Seq.index cs i) true);
    slot_elim (Seq.index rs i) p (Seq.index cs i);
    slot_empty_intro (Seq.index rs k) p (Seq.index cs k);
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) false)
         as (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index (Seq.upd own i false) k));
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index (Seq.upd own i false) k) ** rows p rs cs (Seq.upd own i false) (k + 1))
         as (rows p rs cs (Seq.upd own i false) k);
  } else {
    take_from p rs cs own i (k + 1);
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k))
         as (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index (Seq.upd own i false) k));
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index (Seq.upd own i false) k) ** rows p rs cs (Seq.upd own i false) (k + 1))
         as (rows p rs cs (Seq.upd own i false) k);
  }
}

ghost
fn rec put_from (#t: Type0) (p: perm) (rs: Seq.seq (A.array t)) (cs: Seq.seq (Seq.seq t)) (own: Seq.seq bool)
                (i: ix rs cs own) (r: A.array t) (c: Seq.seq t) (k: nat)
  requires rows p rs cs own k
  requires NA.pts_to r #p c
  requires pure (same_length rs cs own /\ k <= i /\ not (Seq.index own i))
  ensures  rows p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) k
  decreases (i - k)
{
  rows_cons p rs cs own k;
  rows_cons p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) k;
  rewrite (rows p rs cs own k)
       as (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k) ** rows p rs cs own (k + 1));
  if (k = i) {
    rows_ext p rs (Seq.upd rs i r) cs (Seq.upd cs i c) own (Seq.upd own i true) (k + 1);
    rewrite (rows p rs cs own (k + 1)) as (rows p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) (k + 1));
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k))
         as (slot (Seq.index rs k) p (Seq.index cs k) false);
    slot_empty_elim (Seq.index rs k) p (Seq.index cs k);
    slot_intro r p c;
    rewrite (slot r p c true)
         as (slot (Seq.index (Seq.upd rs i r) k) p (Seq.index (Seq.upd cs i c) k) (Seq.index (Seq.upd own i true) k));
    rewrite (slot (Seq.index (Seq.upd rs i r) k) p (Seq.index (Seq.upd cs i c) k) (Seq.index (Seq.upd own i true) k) ** rows p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) (k + 1))
         as (rows p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) k);
  } else {
    put_from p rs cs own i r c (k + 1);
    rewrite (slot (Seq.index rs k) p (Seq.index cs k) (Seq.index own k))
         as (slot (Seq.index (Seq.upd rs i r) k) p (Seq.index (Seq.upd cs i c) k) (Seq.index (Seq.upd own i true) k));
    rewrite (slot (Seq.index (Seq.upd rs i r) k) p (Seq.index (Seq.upd cs i c) k) (Seq.index (Seq.upd own i true) k) ** rows p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) (k + 1))
         as (rows p (Seq.upd rs i r) (Seq.upd cs i c) (Seq.upd own i true) k);
  }
}

(* ------------------------------ the operations ------------------------------ *)

/// `var b = a[i];` as a move, or the opening half of a transient `a[i][j]`:
/// slot `i` lends its row.
ghost
fn take (#t: Type0) (#p: perm) (#rs: Seq.seq (A.array t)) (#cs: Seq.seq (Seq.seq t)) (#own: Seq.seq bool)
        (a: A.array (A.array t)) (i: ix rs cs own)
  requires pts_to a #p rs cs own
  requires pure (Seq.index own i)
  ensures  pts_to a #p rs cs (Seq.upd own i false)
  ensures  NA.pts_to (Seq.index rs i) #p (Seq.index cs i)
{
  unfold (pts_to a #p rs cs own);
  take_from p rs cs own i 0;
  fold (pts_to a #p rs cs (Seq.upd own i false));
}

/// The closing half of a transient `a[i][j] = v`: the row comes back to its slot,
/// with whatever the access did to its contents.
ghost
fn restore (#t: Type0) (#p: perm) (#c: Seq.seq t)
           (#rs: Seq.seq (A.array t)) (#cs: Seq.seq (Seq.seq t)) (#own: Seq.seq bool)
           (a: A.array (A.array t)) (i: ix rs cs own)
  requires pts_to a #p rs cs own
  requires NA.pts_to (Seq.index rs i) #p c
  requires pure (not (Seq.index own i))
  ensures  pts_to a #p rs (Seq.upd cs i c) (Seq.upd own i true)
{
  unfold (pts_to a #p rs cs own);
  put_from p rs cs own i (Seq.index rs i) c 0;
  assert (pure (Seq.equal (Seq.upd rs i (Seq.index rs i)) rs));
  rewrite (rows p (Seq.upd rs i (Seq.index rs i)) (Seq.upd cs i c) (Seq.upd own i true) 0)
       as (rows p rs (Seq.upd cs i c) (Seq.upd own i true) 0);
  fold (pts_to a #p rs (Seq.upd cs i c) (Seq.upd own i true));
}

/// An owned slot gives up its row without lending it: what overwriting it does.
/// The row is unreachable from the slot afterwards, and Pulse is affine (F15).
ghost
fn forget (#t: Type0) (#p: perm) (#rs: Seq.seq (A.array t)) (#cs: Seq.seq (Seq.seq t)) (#own: Seq.seq bool)
          (a: A.array (A.array t)) (i: ix rs cs own)
  requires pts_to a #p rs cs own
  requires pure (Seq.index own i)
  ensures  pts_to a #p rs cs (Seq.upd own i false)
{
  take a i;
  drop_ (NA.pts_to (Seq.index rs i) #p (Seq.index cs i));
}

/// Before any `a[i] = x`: whatever slot `i` holds, it holds nothing afterwards. If it
/// still owned its row, the row is forgotten (overwritten); if the row was taken, the
/// slot is already empty. The emitter cannot know which statically, and needs not:
/// this is one operation, so `a[i] = x` is always `vacate` then `write`.
ghost
fn vacate (#t: Type0) (#p: perm) (#rs: Seq.seq (A.array t)) (#cs: Seq.seq (Seq.seq t)) (#own: Seq.seq bool)
          (a: A.array (A.array t)) (i: ix rs cs own)
  requires pts_to a #p rs cs own
  ensures  pts_to a #p rs cs (Seq.upd own i false)
{
  if (Seq.index own i) {
    forget a i;
  } else {
    assert (pure (Seq.equal (Seq.upd own i false) own));
    rewrite (pts_to a #p rs cs own) as (pts_to a #p rs cs (Seq.upd own i false));
  }
}

/// `a[i]`, the reference only. Its row stays where it is.
fn read (#t: Type0) (a: A.array (A.array t)) (i: I32.t) (#p: perm)
        (#rs: Ghost.erased (Seq.seq (A.array t)) { I32.v i >= 0 /\ I32.v i < Seq.length rs })
        (#cs: Ghost.erased (Seq.seq (Seq.seq t))) (#own: Ghost.erased (Seq.seq bool))
  preserves pts_to a #p rs cs own
  returns  r : A.array t
  ensures  rewrites_to r (Seq.index rs (I32.v i))
{
  unfold (pts_to a #p rs cs own);
  let r = A.read a i;
  fold (pts_to a #p rs cs own);
  r
}

/// `a[i] = x`, into a slot that holds no row (one `take`n or `forget`ten). `x`'s
/// resource moves into the slot.
fn write (#t: Type0) (#c: Ghost.erased (Seq.seq t))
         (#rs: Ghost.erased (Seq.seq (A.array t))) (#cs: Ghost.erased (Seq.seq (Seq.seq t)))
         (#own: Ghost.erased (Seq.seq bool))
         (a: A.array (A.array t)) (i: I32.t { I32.v i >= 0 /\ I32.v i < Seq.length rs /\
                                              I32.v i < Seq.length cs /\ I32.v i < Seq.length own })
         (x: A.array t)
  requires pts_to a rs cs own
  requires NA.pts_to x c
  requires pure (not (Seq.index own (I32.v i)))
  ensures  pts_to a (Seq.upd rs (I32.v i) x) (Seq.upd cs (I32.v i) c) (Seq.upd own (I32.v i) true)
{
  unfold (pts_to a rs cs own);
  A.write a i x;
  put_from 1.0R rs cs own (I32.v i) x c 0;
  fold (pts_to a (Seq.upd rs (I32.v i) x) (Seq.upd cs (I32.v i) c) (Seq.upd own (I32.v i) true));
}

/// `a.Length`.
fn length_i32 (#t: Type0) (a: A.array (A.array t)) (#p: perm)
              (#rs: Ghost.erased (Seq.seq (A.array t))) (#cs: Ghost.erased (Seq.seq (Seq.seq t)))
              (#own: Ghost.erased (Seq.seq bool))
  preserves pts_to a #p rs cs own
  returns  n : I32.t
  ensures  rewrites_to n (A.arr_length a)
  ensures  pure (I32.v n == Seq.length rs)
{
  unfold (pts_to a #p rs cs own);
  let n = A.length_i32 a;
  fold (pts_to a #p rs cs own);
  n
}

(* ------------------------------ allocation ------------------------------ *)

let nulls (t: Type0) (n: nat) : Seq.seq (A.array t) = Seq.create n (A.null #t)
let empties (t: Type0) (n: nat) : Seq.seq (Seq.seq t) = Seq.create n (Seq.empty #t)

ghost
fn rec rows_of_nulls (t: Type0) (n: nat) (k: nat)
  requires emp
  ensures  rows 1.0R (nulls t n) (empties t n) (all n) k
  decreases (n - k)
{
  if (k < n) {
    rows_of_nulls t n (k + 1);
    NA.intro_null_at (A.null #t) #1.0R (Seq.empty #t);
    rows_cons 1.0R (nulls t n) (empties t n) (all n) k;
    slot_intro (A.null #t) 1.0R (Seq.empty #t);
    rewrite (slot (A.null #t) 1.0R (Seq.empty #t) true)
         as (slot (Seq.index (nulls t n) k) 1.0R (Seq.index (empties t n) k) (Seq.index (all n) k));
    rewrite (slot (Seq.index (nulls t n) k) 1.0R (Seq.index (empties t n) k) (Seq.index (all n) k) **
             rows 1.0R (nulls t n) (empties t n) (all n) (k + 1))
         as (rows 1.0R (nulls t n) (empties t n) (all n) k);
  } else {
    rows_nil 1.0R (nulls t n) (empties t n) (all n) k;
    rewrite emp as (rows 1.0R (nulls t n) (empties t n) (all n) k);
  }
}

/// `new T[n][]`: every slot null, and every slot (trivially) owning its row.
///
/// The CLR fills the outer array with `null` whatever the declared nullability of the
/// element type, so `T[][]` under `#nullable enable` still starts with null rows.
/// Nullness is therefore read from `rs`, never from the C# annotation.
fn alloc (t: Type0) (n: I32.t { I32.v n >= 0 })
  requires emp
  returns  a : A.array (A.array t)
  ensures  full a (nulls t (I32.v n)) (empties t (I32.v n))
{
  let a = A.alloc #(A.array t) n (A.null #t);
  rewrite (A.pts_to a (Seq.create (I32.v n) (A.null #t))) as (A.pts_to a (nulls t (I32.v n)));
  rows_of_nulls t (I32.v n) 0;
  fold (pts_to a (nulls t (I32.v n)) (empties t (I32.v n)) (all (I32.v n)));
  fold (full a (nulls t (I32.v n)) (empties t (I32.v n)));
  a
}

(* ------------------------------ boundaries ------------------------------ *)

/// Entering code: a `full` jagged array is one whose every slot owns its row.
ghost
fn open_full (#t: Type0) (#p: perm) (#rs: Seq.seq (A.array t)) (#cs: Seq.seq (Seq.seq t))
             (a: A.array (A.array t))
  requires full a #p rs cs
  ensures  pts_to a #p rs cs (all (Seq.length rs))
{
  unfold (full a #p rs cs);
}

/// Leaving code (a contract, a loop head, a fold): every hole must have been filled.
/// The flags are compared extensionally, so `upd (upd (all n) i false) i true` closes.
ghost
fn close (#t: Type0) (#p: perm) (#rs: Seq.seq (A.array t)) (#cs: Seq.seq (Seq.seq t)) (#own: Seq.seq bool)
         (a: A.array (A.array t))
  requires pts_to a #p rs cs own
  requires pure (forall (i: nat). i < Seq.length own ==> Seq.index own i)
  ensures  full a #p rs cs
{
  unfold (pts_to a #p rs cs own);
  assert (pure (Seq.equal own (all (Seq.length rs))));
  rewrite (rows p rs cs own 0) as (rows p rs cs (all (Seq.length rs)) 0);
  fold (pts_to a #p rs cs (all (Seq.length rs)));
  fold (full a #p rs cs);
}
