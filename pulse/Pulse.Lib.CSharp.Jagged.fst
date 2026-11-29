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
///   m   : one row per slot, its reference and its contents (a null row's are empty,
///         as in `NullableArray`). It is the jagged array's single ghost value, as a
///         flat array's contents are its, so a contract or loop invariant threads it
///         the same way.
///   own : which slots hold their rows now

open Pulse
module A = Pulse.Lib.CSharp.Array
module NA = Pulse.Lib.CSharp.NullableArray
module Seq = FStar.Seq
module I32 = FStar.Int32
module T = FStar.Tactics

/// A row: its reference and its contents.
let row (t: Type0) = A.array t & Seq.seq t

/// The jagged array's ghost value.
let model (t: Type0) = Seq.seq (row t)

let refs (#t: Type0) (m: model t) : Seq.seq (A.array t) = Seq.init (Seq.length m) (fun i -> fst (Seq.index m i))

/// Slot `i`'s resource, if it owns its row.
let slot (#t: Type0) (r: row t) (p: perm) (owned: bool) : slprop =
  if owned then NA.pts_to (fst r) #p (snd r) else emp

/// A slot index of both sequences. Stated in the binder's type, not in a `requires`,
/// because Pulse checks an `ensures` without the `requires` in scope.
let ix (#t: Type0) (m: model t) (own: Seq.seq bool) = i: nat { i < Seq.length m /\ i < Seq.length own }

/// Slots `k ..`, as an iterated `**`.
let rec rows (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (k: nat)
  : Tot slprop (decreases (Seq.length m - k))
  = if k < Seq.length m && k < Seq.length own
    then slot (Seq.index m k) p (Seq.index own k) ** rows p m own (k + 1)
    else emp

let pts_to (#t: Type0) ([@@@mkey] a: A.array (A.array t)) (#[T.exact (`1.0R)] p: perm)
           (m: model t) (own: Seq.seq bool) : slprop =
  A.pts_to a #p (refs m) ** pure (Seq.length own == Seq.length m) ** rows p m own 0

/// Every slot owns its row: the state at every boundary (a contract, a loop head, a fold).
let all (n: nat) : Seq.seq bool = Seq.create n true

/// An abbreviation, not a new predicate: `full a m` *is* `pts_to a m (all _)`, so code
/// entering from a boundary needs no conversion, and only leaving one needs `close`.
unfold
let full (#t: Type0) (a: A.array (A.array t)) (#[T.exact (`1.0R)] p: perm) (m: model t) : slprop =
  pts_to a #p m (all (Seq.length m))


(* ------------------------------ sending to another thread ------------------------------ *)

/// R34.5. A jagged array may be handed to another thread, or be owned by a lock: every
/// piece of it is, so the whole is. `rows` is a recursion, and so is the proof.
let is_send_slot (#t: Type0) (r: row t) (p: perm) (owned: bool) : is_send (slot r p owned) =
  if owned then (NA.is_send_pts_to (fst r) #p (snd r) <: is_send (slot r p owned))
  else (is_send_placeless emp <: is_send (slot r p owned))

let rec is_send_rows (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (k: nat)
  : Tot (is_send (rows p m own k)) (decreases (Seq.length m - k))
  = if k < Seq.length m && k < Seq.length own
    then (is_send_star _ _ #(is_send_slot (Seq.index m k) p (Seq.index own k)) #(is_send_rows p m own (k + 1))
           <: is_send (rows p m own k))
    else (is_send_placeless emp <: is_send (rows p m own k))

instance is_send_pts_to (#t: Type0) (a: A.array (A.array t)) (#p: perm) (m: model t) (own: Seq.seq bool)
  : is_send (pts_to a #p m own) =
  is_send_star _ _ #(A.is_send_pts_to a #p (refs m))
    #(is_send_star _ _ #(is_send_placeless (pure (Seq.length own == Seq.length m))) #(is_send_rows p m own 0))

(* ------------------------------ rows: unfolding and framing ------------------------------ *)

let rows_cons (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (k: nat)
  : Lemma (requires Seq.length own == Seq.length m /\ k < Seq.length m)
          (ensures rows p m own k == (slot (Seq.index m k) p (Seq.index own k) ** rows p m own (k + 1)))
  = ()

let rows_nil (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (k: nat)
  : Lemma (requires Seq.length own == Seq.length m /\ k >= Seq.length m)
          (ensures rows p m own k == emp)
  = ()

/// Slots that agree from `k` on (same flag, and same row where owned) are the same resource.
let rec rows_ext (#t: Type0) (p: perm) (m m': model t) (own own': Seq.seq bool) (k: nat)
  : Lemma (requires Seq.length own == Seq.length m /\ Seq.length own' == Seq.length m' /\
                    Seq.length m == Seq.length m' /\
                    (forall (j: nat). k <= j /\ j < Seq.length m ==>
                       Seq.index own j == Seq.index own' j /\
                       (Seq.index own j ==> Seq.index m j == Seq.index m' j)))
          (ensures rows p m own k == rows p m' own' k)
          (decreases (Seq.length m - k))
  = if k < Seq.length m then rows_ext p m m' own own' (k + 1) else ()

(* ------------------------------ a slot, opened and closed ------------------------------ *)

ghost
fn slot_elim (#t: Type0) (r: row t) (p: perm)
  requires slot r p true
  ensures  NA.pts_to (fst r) #p (snd r)
{
  unfold (slot r p true);
}

ghost
fn slot_intro (#t: Type0) (r: row t) (p: perm)
  requires NA.pts_to (fst r) #p (snd r)
  ensures  slot r p true
{
  fold (slot r p true);
}

ghost
fn slot_empty_elim (#t: Type0) (r: row t) (p: perm)
  requires slot r p false
  ensures  emp
{
  unfold (slot r p false);
}

ghost
fn slot_empty_intro (#t: Type0) (r: row t) (p: perm)
  requires emp
  ensures  slot r p false
{
  fold (slot r p false);
}

(* ------------------------------ take and put, on rows ------------------------------ *)

ghost
fn rec take_from (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (i: ix m own) (k: nat)
  requires rows p m own k
  requires pure (Seq.length own == Seq.length m /\ k <= i /\ Seq.index own i)
  ensures  rows p m (Seq.upd own i false) k
  ensures  NA.pts_to (fst (Seq.index m i)) #p (snd (Seq.index m i))
  decreases (i - k)
{
  rows_cons p m own k;
  rows_cons p m (Seq.upd own i false) k;
  rewrite (rows p m own k) as (slot (Seq.index m k) p (Seq.index own k) ** rows p m own (k + 1));
  if (k = i) {
    rows_ext p m m own (Seq.upd own i false) (k + 1);
    rewrite (rows p m own (k + 1)) as (rows p m (Seq.upd own i false) (k + 1));
    rewrite (slot (Seq.index m k) p (Seq.index own k)) as (slot (Seq.index m i) p true);
    slot_elim (Seq.index m i) p;
    slot_empty_intro (Seq.index m k) p;
    rewrite (slot (Seq.index m k) p false) as (slot (Seq.index m k) p (Seq.index (Seq.upd own i false) k));
    rewrite (slot (Seq.index m k) p (Seq.index (Seq.upd own i false) k) ** rows p m (Seq.upd own i false) (k + 1))
         as (rows p m (Seq.upd own i false) k);
  } else {
    take_from p m own i (k + 1);
    rewrite (slot (Seq.index m k) p (Seq.index own k))
         as (slot (Seq.index m k) p (Seq.index (Seq.upd own i false) k));
    rewrite (slot (Seq.index m k) p (Seq.index (Seq.upd own i false) k) ** rows p m (Seq.upd own i false) (k + 1))
         as (rows p m (Seq.upd own i false) k);
  }
}

ghost
fn rec put_from (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (i: ix m own) (r: row t) (k: nat)
  requires rows p m own k
  requires NA.pts_to (fst r) #p (snd r)
  requires pure (Seq.length own == Seq.length m /\ k <= i /\ not (Seq.index own i))
  ensures  rows p (Seq.upd m i r) (Seq.upd own i true) k
  decreases (i - k)
{
  rows_cons p m own k;
  rows_cons p (Seq.upd m i r) (Seq.upd own i true) k;
  rewrite (rows p m own k) as (slot (Seq.index m k) p (Seq.index own k) ** rows p m own (k + 1));
  if (k = i) {
    rows_ext p m (Seq.upd m i r) own (Seq.upd own i true) (k + 1);
    rewrite (rows p m own (k + 1)) as (rows p (Seq.upd m i r) (Seq.upd own i true) (k + 1));
    rewrite (slot (Seq.index m k) p (Seq.index own k)) as (slot (Seq.index m k) p false);
    slot_empty_elim (Seq.index m k) p;
    slot_intro r p;
    rewrite (slot r p true) as (slot (Seq.index (Seq.upd m i r) k) p (Seq.index (Seq.upd own i true) k));
    rewrite (slot (Seq.index (Seq.upd m i r) k) p (Seq.index (Seq.upd own i true) k) **
             rows p (Seq.upd m i r) (Seq.upd own i true) (k + 1))
         as (rows p (Seq.upd m i r) (Seq.upd own i true) k);
  } else {
    put_from p m own i r (k + 1);
    rewrite (slot (Seq.index m k) p (Seq.index own k))
         as (slot (Seq.index (Seq.upd m i r) k) p (Seq.index (Seq.upd own i true) k));
    rewrite (slot (Seq.index (Seq.upd m i r) k) p (Seq.index (Seq.upd own i true) k) **
             rows p (Seq.upd m i r) (Seq.upd own i true) (k + 1))
         as (rows p (Seq.upd m i r) (Seq.upd own i true) k);
  }
}

(* ------------------------------ the operations ------------------------------ *)

let refs_upd (#t: Type0) (m: model t) (i: nat { i < Seq.length m }) (r: row t)
  : Lemma (refs (Seq.upd m i r) == Seq.upd (refs m) i (fst r))
  = assert (Seq.equal (refs (Seq.upd m i r)) (Seq.upd (refs m) i (fst r)))

/// `var b = a[i];` as a move, or the opening half of a transient `a[i][j]`:
/// slot `i` lends its row.
ghost
fn take (#t: Type0) (#p: perm) (#m: model t) (#own: Seq.seq bool) (a: A.array (A.array t)) (i: ix m own)
  requires pts_to a #p m own
  requires pure (Seq.index own i)
  ensures  pts_to a #p m (Seq.upd own i false)
  ensures  NA.pts_to (fst (Seq.index m i)) #p (snd (Seq.index m i))
{
  unfold (pts_to a #p m own);
  take_from p m own i 0;
  fold (pts_to a #p m (Seq.upd own i false));
}

/// The closing half of a transient `a[i][j] = v`: the row comes back to its slot, with
/// whatever the access did to its contents.
ghost
fn restore (#t: Type0) (#p: perm) (#c: Seq.seq t) (#m: model t) (#own: Seq.seq bool)
           (a: A.array (A.array t)) (i: ix m own)
  requires pts_to a #p m own
  requires NA.pts_to (fst (Seq.index m i)) #p c
  requires pure (not (Seq.index own i))
  ensures  pts_to a #p (Seq.upd m i (fst (Seq.index m i), c)) (Seq.upd own i true)
{
  unfold (pts_to a #p m own);
  let r : row t = (fst (Seq.index m i), c);
  rewrite (NA.pts_to (fst (Seq.index m i)) #p c) as (NA.pts_to (fst r) #p (snd r));
  put_from p m own i r 0;
  refs_upd m i r;
  assert (pure (Seq.equal (Seq.upd (refs m) i (fst r)) (refs m)));
  rewrite (A.pts_to a #p (refs m)) as (A.pts_to a #p (refs (Seq.upd m i r)));
  fold (pts_to a #p (Seq.upd m i r) (Seq.upd own i true));
}

/// An owned slot gives up its row without lending it: what overwriting it does. The row
/// is unreachable from the slot afterwards, and Pulse is affine (F15).
ghost
fn forget (#t: Type0) (#p: perm) (#m: model t) (#own: Seq.seq bool) (a: A.array (A.array t)) (i: ix m own)
  requires pts_to a #p m own
  requires pure (Seq.index own i)
  ensures  pts_to a #p m (Seq.upd own i false)
{
  take a i;
  drop_ (NA.pts_to (fst (Seq.index m i)) #p (snd (Seq.index m i)));
}

/// Before any `a[i] = x`: whatever slot `i` holds, it holds nothing afterwards. If it still
/// owned its row, the row is forgotten (overwritten); if the row was taken, the slot is
/// already empty. The emitter cannot know which statically, and needs not: this is one
/// operation, so `a[i] = x` is always `vacate` then `write`.
ghost
fn vacate (#t: Type0) (#p: perm) (#m: model t) (#own: Seq.seq bool) (a: A.array (A.array t)) (i: ix m own)
  requires pts_to a #p m own
  ensures  pts_to a #p m (Seq.upd own i false)
{
  if (Seq.index own i) {
    forget a i;
  } else {
    assert (pure (Seq.equal (Seq.upd own i false) own));
    rewrite (pts_to a #p m own) as (pts_to a #p m (Seq.upd own i false));
  }
}

/// `a[i]`, the reference only. Its row stays where it is.
fn read (#t: Type0) (#p: perm) (#m: Ghost.erased (model t)) (#own: Ghost.erased (Seq.seq bool))
        (a: A.array (A.array t)) (i: I32.t { I32.v i >= 0 /\ I32.v i < Seq.length m })
  preserves pts_to a #p m own
  returns  r : A.array t
  ensures  rewrites_to r (fst (Seq.index m (I32.v i)))
{
  unfold (pts_to a #p m own);
  let r = A.read a i;
  fold (pts_to a #p m own);
  r
}

/// `a[i] = x`, into a slot that holds no row (`vacate`d). `x`'s resource moves into the slot.
fn write (#t: Type0) (#c: Ghost.erased (Seq.seq t)) (#m: Ghost.erased (model t)) (#own: Ghost.erased (Seq.seq bool))
         (a: A.array (A.array t)) (i: I32.t { I32.v i >= 0 /\ I32.v i < Seq.length m /\ I32.v i < Seq.length own })
         (x: A.array t)
  requires pts_to a m own
  requires NA.pts_to x c
  requires pure (not (Seq.index own (I32.v i)))
  ensures  pts_to a (Seq.upd m (I32.v i) (x, reveal c)) (Seq.upd own (I32.v i) true)
{
  unfold (pts_to a m own);
  A.write a i x;
  let r : erased (row t) = hide (x, reveal c);
  rewrite (NA.pts_to x c) as (NA.pts_to (fst (reveal r)) (snd (reveal r)));
  put_from 1.0R m own (I32.v i) (reveal r) 0;
  refs_upd m (I32.v i) (reveal r);
  rewrite (A.pts_to a (Seq.upd (refs m) (I32.v i) x)) as (A.pts_to a (refs (Seq.upd m (I32.v i) (reveal r))));
  rewrite (rows 1.0R (Seq.upd m (I32.v i) (reveal r)) (Seq.upd own (I32.v i) true) 0)
       as (rows 1.0R (Seq.upd m (I32.v i) (x, reveal c)) (Seq.upd own (I32.v i) true) 0);
  rewrite (A.pts_to a (refs (Seq.upd m (I32.v i) (reveal r))))
       as (A.pts_to a (refs (Seq.upd m (I32.v i) (x, reveal c))));
  fold (pts_to a (Seq.upd m (I32.v i) (x, reveal c)) (Seq.upd own (I32.v i) true));
}

/// `a.Length`.
fn length_i32 (#t: Type0) (#p: perm) (#m: Ghost.erased (model t)) (#own: Ghost.erased (Seq.seq bool))
              (a: A.array (A.array t))
  preserves pts_to a #p m own
  returns  n : I32.t
  ensures  rewrites_to n (A.arr_length a)
  ensures  pure (I32.v n == Seq.length m)
{
  unfold (pts_to a #p m own);
  let n = A.length_i32 a;
  fold (pts_to a #p m own);
  n
}

(* ------------------------------ allocation ------------------------------ *)

let nulls (t: Type0) (n: nat) : model t = Seq.create n (A.null #t, Seq.empty #t)

ghost
fn rec rows_of_nulls (t: Type0) (n: nat) (k: nat)
  requires emp
  ensures  rows 1.0R (nulls t n) (all n) k
  decreases (n - k)
{
  if (k < n) {
    rows_of_nulls t n (k + 1);
    NA.intro_null_at (A.null #t) #1.0R (Seq.empty #t);
    rows_cons 1.0R (nulls t n) (all n) k;
    rewrite (NA.pts_to (A.null #t) #1.0R (Seq.empty #t))
         as (NA.pts_to (fst (Seq.index (nulls t n) k)) #1.0R (snd (Seq.index (nulls t n) k)));
    slot_intro (Seq.index (nulls t n) k) 1.0R;
    rewrite (slot (Seq.index (nulls t n) k) 1.0R true) as (slot (Seq.index (nulls t n) k) 1.0R (Seq.index (all n) k));
    rewrite (slot (Seq.index (nulls t n) k) 1.0R (Seq.index (all n) k) ** rows 1.0R (nulls t n) (all n) (k + 1))
         as (rows 1.0R (nulls t n) (all n) k);
  } else {
    rows_nil 1.0R (nulls t n) (all n) k;
    rewrite emp as (rows 1.0R (nulls t n) (all n) k);
  }
}

/// `new T[n][]`: every slot null, and every slot (trivially) owning its row.
///
/// The CLR fills the outer array with `null` whatever the declared nullability of the
/// element type, so `T[][]` under `#nullable enable` still starts with null rows.
/// Nullness is therefore read from the model, never from the C# annotation.
fn alloc (t: Type0) (n: I32.t { I32.v n >= 0 })
  requires emp
  returns  a : A.array (A.array t)
  ensures  full a (nulls t (I32.v n))
{
  let a = A.alloc #(A.array t) n (A.null #t);
  assert (pure (Seq.equal (Seq.create (I32.v n) (A.null #t)) (refs (nulls t (I32.v n)))));
  rewrite (A.pts_to a (Seq.create (I32.v n) (A.null #t))) as (A.pts_to a (refs (nulls t (I32.v n))));
  rows_of_nulls t (I32.v n) 0;
  fold (pts_to a (nulls t (I32.v n)) (all (I32.v n)));
  a
}

(* ------------------------------ boundaries ------------------------------ *)

/// Leaving code (a contract, a loop head, a fold, a call that takes the array): every
/// hole must have been filled. The flags are compared extensionally, so
/// `upd (upd (all n) i false) i true` closes, and so does `all n` itself.
ghost
fn close (#t: Type0) (#p: perm) (#m: model t) (#own: Seq.seq bool) (a: A.array (A.array t))
  requires pts_to a #p m own
  requires pure (forall (i: nat). i < Seq.length own ==> Seq.index own i)
  ensures  full a #p m
{
  unfold (pts_to a #p m own);
  assert (pure (Seq.equal own (all (Seq.length m))));
  rewrite (rows p m own 0) as (rows p m (all (Seq.length m)) 0);
  fold (pts_to a #p m (all (Seq.length m)));
}

(* ------------------------------ fractions ------------------------------ *)

ghost
fn share_slot (#t: Type0) (r: row t) (p: perm) (b: bool)
  requires slot r p b
  ensures  slot r (p /. 2.0R) b ** slot r (p /. 2.0R) b
{
  if b {
    slot_elim r p;
    NA.share (fst r);
    slot_intro r (p /. 2.0R);
    slot_intro r (p /. 2.0R);
  } else {
    slot_empty_elim r p;
    slot_empty_intro r (p /. 2.0R);
    slot_empty_intro r (p /. 2.0R);
  }
}

ghost
fn rec share_rows (#t: Type0) (p: perm) (m: model t) (own: Seq.seq bool) (k: nat)
  requires rows p m own k
  requires pure (Seq.length own == Seq.length m)
  ensures  rows (p /. 2.0R) m own k ** rows (p /. 2.0R) m own k
  decreases (Seq.length m - k)
{
  if (k < Seq.length m) {
    rows_cons p m own k;
    rows_cons (p /. 2.0R) m own k;
    rewrite (rows p m own k) as (slot (Seq.index m k) p (Seq.index own k) ** rows p m own (k + 1));
    share_rows p m own (k + 1);
    share_slot (Seq.index m k) p (Seq.index own k);
    rewrite (slot (Seq.index m k) (p /. 2.0R) (Seq.index own k) ** rows (p /. 2.0R) m own (k + 1))
         as (rows (p /. 2.0R) m own k);
    rewrite (slot (Seq.index m k) (p /. 2.0R) (Seq.index own k) ** rows (p /. 2.0R) m own (k + 1))
         as (rows (p /. 2.0R) m own k);
  } else {
    rows_nil p m own k;
    rows_nil (p /. 2.0R) m own k;
    rewrite (rows p m own k) as emp;
    rewrite emp as (rows (p /. 2.0R) m own k);
    rewrite emp as (rows (p /. 2.0R) m own k);
  }
}

/// Split a jagged array in two halves of its permission: the outer array and every row.
ghost
fn share (#t: Type0) (a: A.array (A.array t)) (#m: model t) (#p: perm)
  requires full a #p m
  ensures  full a #(p /. 2.0R) m ** full a #(p /. 2.0R) m
{
  unfold (pts_to a #p m (all (Seq.length m)));
  A.share a;
  share_rows p m (all (Seq.length m)) 0;
  fold (pts_to a #(p /. 2.0R) m (all (Seq.length m)));
  fold (pts_to a #(p /. 2.0R) m (all (Seq.length m)));
}

ghost
fn rec gather_rows (#t: Type0) (p0 p1: perm) (m0 m1: model t) (k: nat)
  requires rows p0 m0 (all (Seq.length m0)) k ** rows p1 m1 (all (Seq.length m0)) k
  requires pure (Seq.length m1 == Seq.length m0 /\
                 (forall (j: nat). k <= j /\ j < Seq.length m0 ==> fst (Seq.index m0 j) == fst (Seq.index m1 j)))
  ensures  rows (p0 +. p1) m0 (all (Seq.length m0)) k
  ensures  pure (forall (j: nat). k <= j /\ j < Seq.length m0 /\ j < Seq.length m1 ==> snd (Seq.index m0 j) == snd (Seq.index m1 j))
  decreases (Seq.length m0 - k)
{
  if (k < Seq.length m0) {
    rows_cons p0 m0 (all (Seq.length m0)) k;
    rows_cons p1 m1 (all (Seq.length m0)) k;
    rows_cons (p0 +. p1) m0 (all (Seq.length m0)) k;
    rewrite (rows p0 m0 (all (Seq.length m0)) k) as (slot (Seq.index m0 k) p0 (Seq.index (all (Seq.length m0)) k) ** rows p0 m0 (all (Seq.length m0)) (k + 1));
    rewrite (rows p1 m1 (all (Seq.length m0)) k) as (slot (Seq.index m1 k) p1 (Seq.index (all (Seq.length m0)) k) ** rows p1 m1 (all (Seq.length m0)) (k + 1));
    gather_rows p0 p1 m0 m1 (k + 1);
    rewrite (slot (Seq.index m0 k) p0 (Seq.index (all (Seq.length m0)) k)) as (slot (Seq.index m0 k) p0 true);
    rewrite (slot (Seq.index m1 k) p1 (Seq.index (all (Seq.length m0)) k)) as (slot (Seq.index m1 k) p1 true);
    slot_elim (Seq.index m0 k) p0;
    slot_elim (Seq.index m1 k) p1;
    rewrite (NA.pts_to (fst (Seq.index m1 k)) #p1 (snd (Seq.index m1 k)))
         as (NA.pts_to (fst (Seq.index m0 k)) #p1 (snd (Seq.index m1 k)));
    NA.gather (fst (Seq.index m0 k)) #(snd (Seq.index m0 k)) #(snd (Seq.index m1 k)) #p0 #p1;
    slot_intro (Seq.index m0 k) (p0 +. p1);
    rewrite (slot (Seq.index m0 k) (p0 +. p1) true) as (slot (Seq.index m0 k) (p0 +. p1) (Seq.index (all (Seq.length m0)) k));
    rewrite (slot (Seq.index m0 k) (p0 +. p1) (Seq.index (all (Seq.length m0)) k) ** rows (p0 +. p1) m0 (all (Seq.length m0)) (k + 1))
         as (rows (p0 +. p1) m0 (all (Seq.length m0)) k);
  } else {
    rows_nil p0 m0 (all (Seq.length m0)) k;
    rows_nil p1 m1 (all (Seq.length m0)) k;
    rows_nil (p0 +. p1) m0 (all (Seq.length m0)) k;
    rewrite (rows p0 m0 (all (Seq.length m0)) k) as emp;
    rewrite (rows p1 m1 (all (Seq.length m0)) k) as emp;
    rewrite emp as (rows (p0 +. p1) m0 (all (Seq.length m0)) k);
  }
}

let rows_eq (#t: Type0) (m0 m1: model t)
  : Lemma (requires Seq.length m0 == Seq.length m1 /\
                    (forall (j: nat). j < Seq.length m0 ==>
                       fst (Seq.index m0 j) == fst (Seq.index m1 j) /\ snd (Seq.index m0 j) == snd (Seq.index m1 j)))
          (ensures m0 == m1)
  = assert (Seq.equal m0 m1)

/// Put two halves back together. Both are `full`, as every boundary is, and they agree.
[@@allow_ambiguous]
ghost
fn gather (#t: Type0) (a: A.array (A.array t)) (#m0 #m1: model t) (#p0 #p1: perm)
  requires full a #p0 m0 ** full a #p1 m1
  ensures  full a #(p0 +. p1) m0 ** pure (m0 == m1)
{
  unfold (pts_to a #p0 m0 (all (Seq.length m0)));
  unfold (pts_to a #p1 m1 (all (Seq.length m1)));
  A.gather a #(refs m0) #(refs m1);
  assert (pure (Seq.length (refs m0) == Seq.length m0 /\ Seq.length (refs m1) == Seq.length m1));
  assert (pure (forall (j: nat). j < Seq.length m0 ==> Seq.index (refs m0) j == fst (Seq.index m0 j)));
  assert (pure (forall (j: nat). j < Seq.length m1 ==> Seq.index (refs m1) j == fst (Seq.index m1 j)));
  rewrite (rows p1 m1 (all (Seq.length m1)) 0) as (rows p1 m1 (all (Seq.length m0)) 0);
  gather_rows p0 p1 m0 m1 0;
  rows_eq m0 m1;
  fold (pts_to a #(p0 +. p1) m0 (all (Seq.length m0)));
}
