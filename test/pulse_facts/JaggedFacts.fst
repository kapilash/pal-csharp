module JaggedFacts
#lang-pulse

/// §35 probe: the image of `T[][]` code, written by hand-executing the rules over
/// `Pulse.Lib.CSharp.Jagged`. The positive cases are the three moves a buffer pool
/// makes; the negatives are the mistakes ownership must rule out, each confirmed to
/// fail on its own at the marked line.

open Pulse
module A = Pulse.Lib.CSharp.Array
module NA = Pulse.Lib.CSharp.NullableArray
module J = Pulse.Lib.CSharp.Jagged
module Seq = FStar.Seq
module I32 = FStar.Int32
module U8 = FStar.UInt8

/// ```csharp
/// static byte[] Rent(byte[][] free, int n) { var b = free[n - 1]; free[n - 1] = null; return b; }
/// ```
/// R35.4 (move out) then R35.5 (a slot write, of `null`). The slot is left *a* null
/// reference, not `A.null` itself: `is_null` is not injective (F90). The post-state is
/// existential with its properties in a `pure`, which is R4.1's shape (F91).
fn rent (a: A.array (A.array U8.t)) (n: I32.t)
        (#m: Ghost.erased (J.model U8.t) { 0 < I32.v n /\ I32.v n <= Seq.length m })
  requires J.full a m
  requires pure (not (A.is_null (fst (Seq.index m (I32.v n - 1)))))
  returns  b : A.array U8.t
  ensures  exists* (m': J.model U8.t).
             J.full a m' **
             pure (Seq.length m' == Seq.length m /\
                   A.is_null (fst (Seq.index m' (I32.v n - 1))) /\
                   snd (Seq.index m' (I32.v n - 1)) == Seq.empty /\
                   (forall (j: nat). j < Seq.length m /\ j <> I32.v n - 1 ==> Seq.index m' j == Seq.index m j))
  ensures  A.pts_to b (snd (Seq.index m (I32.v n - 1)))
{
  let i = I32.sub n 1l;
  let b = J.read a i;
  J.take a (I32.v i);
  let z = NA.alloc_null U8.t ();
  J.vacate a (I32.v i);
  J.write a i z;
  J.close a;
  NA.elim b;
  b
}

/// ```csharp
/// static void Return(byte[][] free, int n, byte[] b) { free[n] = b; }
/// ```
/// R35.5: every slot write is `vacate` then `write`. Here the slot still owned its row,
/// so `vacate` forgets it; in `rent` it had been taken, and `vacate` does nothing.
fn give_back (a: A.array (A.array U8.t)) (n: I32.t) (b: A.array U8.t)
             (#c: Ghost.erased (Seq.seq U8.t))
             (#m: Ghost.erased (J.model U8.t) { 0 <= I32.v n /\ I32.v n < Seq.length m })
  requires J.full a m
  requires A.pts_to b c
  ensures  J.full a (Seq.upd m (I32.v n) (b, reveal c))
{
  NA.intro b;
  J.vacate a (I32.v n);
  J.write a n b;
  J.close a;
}

/// ```csharp
/// static void Poke(byte[][] a, int i, int j, byte v) { a[i][j] = v; }
/// ```
/// R35.4: a transient access takes the row and restores it around the one statement.
fn poke (a: A.array (A.array U8.t)) (i j: I32.t) (v: U8.t)
        (#m: Ghost.erased (J.model U8.t)
             { 0 <= I32.v i /\ I32.v i < Seq.length m /\
               0 <= I32.v j /\ I32.v j < Seq.length (snd (Seq.index m (I32.v i))) })
  requires J.full a m
  requires pure (not (A.is_null (fst (Seq.index m (I32.v i)))))
  ensures  J.full a (Seq.upd m (I32.v i) (fst (Seq.index m (I32.v i)),
                                         Seq.upd (snd (Seq.index m (I32.v i))) (I32.v j) v))
{
  let r = J.read a i;
  J.take a (I32.v i);
  NA.elim r;
  A.write r j v;
  NA.intro r;
  J.restore a (I32.v i);
  J.close a;
}

/// Two moves out of one slot: the second `take` finds a hole.
/// (Must fail at the second `J.take`, on the slot's flag.)
[@@expect_failure]
fn take_twice (a: A.array (A.array U8.t)) (i: I32.t)
              (#m: Ghost.erased (J.model U8.t) { 0 <= I32.v i /\ I32.v i < Seq.length m })
  requires J.full a m
  ensures  emp
{
  J.take a (I32.v i);
  J.take a (I32.v i);
  drop_ (J.pts_to a _ _);
  drop_ (NA.pts_to _ _);
  drop_ (NA.pts_to _ _);
}

/// A row moved into a slot is no longer the writer's.
/// ```csharp
/// free[n] = b; b[0] = 1;
/// ```
/// (Must fail at `A.write b`, on `A.pts_to b _`.)
[@@expect_failure]
fn use_after_put (a: A.array (A.array U8.t)) (n: I32.t) (b: A.array U8.t)
                 (#c: Ghost.erased (Seq.seq U8.t) { Seq.length c > 0 })
                 (#m: Ghost.erased (J.model U8.t) { 0 <= I32.v n /\ I32.v n < Seq.length m })
  requires J.full a m
  requires A.pts_to b c
  ensures  J.full a (Seq.upd m (I32.v n) (b, reveal c))
{
  NA.intro b;
  J.vacate a (I32.v n);
  J.write a n b;
  A.write b 0l 1uy;
  J.close a;
}

/// A hole left open at the method's end: `var b = a[i];` with no write back.
/// (Must fail at `J.close`, on the flags.)
[@@expect_failure]
fn leave_hole (a: A.array (A.array U8.t)) (i: I32.t)
              (#m: Ghost.erased (J.model U8.t) { 0 <= I32.v i /\ I32.v i < Seq.length m })
  requires J.full a m
  ensures  J.full a m
{
  J.take a (I32.v i);
  drop_ (NA.pts_to _ _);
  J.close a;
}
