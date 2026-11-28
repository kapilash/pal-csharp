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
/// R35.3 (move out) then R35.4 (move in, of `null`). The slot is left *a* null
/// reference, not `A.null` itself: `is_null` is not injective, which is why a spec's
/// `a[i] == null` is `A.is_null` (R24.7). The post-state is existential with its
/// properties in a `pure`, which is R4.1's shape; Pulse cannot infer a witness that
/// sits inside a `Seq.upd`.
fn rent (a: A.array (A.array U8.t)) (n: I32.t)
        (#rs: Ghost.erased (Seq.seq (A.array U8.t)) { 0 < I32.v n /\ I32.v n <= Seq.length rs })
        (#cs: Ghost.erased (Seq.seq (Seq.seq U8.t)) { Seq.length cs == Seq.length rs })
  requires J.full a rs cs
  requires pure (not (A.is_null (Seq.index rs (I32.v n - 1))))
  returns  b : A.array U8.t
  ensures  exists* (rs': Seq.seq (A.array U8.t)) (cs': Seq.seq (Seq.seq U8.t)).
             J.full a rs' cs' **
             pure (Seq.length rs' == Seq.length rs /\ Seq.length cs' == Seq.length cs /\
                   A.is_null (Seq.index rs' (I32.v n - 1)) /\
                   Seq.index cs' (I32.v n - 1) == Seq.empty /\
                   (forall (j: nat). j < Seq.length rs /\ j <> I32.v n - 1 ==>
                      Seq.index rs' j == Seq.index rs j /\ Seq.index cs' j == Seq.index cs j))
  ensures  A.pts_to b (Seq.index cs (I32.v n - 1))
{
  J.open_full a;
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
/// R35.5: every slot write is `vacate` then `write`. Here the slot still owned its (null)
/// row, so `vacate` forgets it; in `rent` it had been taken, and `vacate` does nothing.
fn give_back (a: A.array (A.array U8.t)) (n: I32.t) (b: A.array U8.t)
             (#c: Ghost.erased (Seq.seq U8.t))
             (#rs: Ghost.erased (Seq.seq (A.array U8.t)) { 0 <= I32.v n /\ I32.v n < Seq.length rs })
             (#cs: Ghost.erased (Seq.seq (Seq.seq U8.t)) { Seq.length cs == Seq.length rs })
  requires J.full a rs cs
  requires A.pts_to b c
  ensures  J.full a (Seq.upd rs (I32.v n) b) (Seq.upd cs (I32.v n) c)
{
  J.open_full a;
  NA.intro b;
  J.vacate a (I32.v n);
  J.write a n b;
  J.close a;
}

/// ```csharp
/// static void Poke(byte[][] a, int i, int j, byte v) { a[i][j] = v; }
/// ```
/// R35.2: a transient access takes the row and restores it around the one statement.
fn poke (a: A.array (A.array U8.t)) (i j: I32.t) (v: U8.t)
        (#rs: Ghost.erased (Seq.seq (A.array U8.t)) { 0 <= I32.v i /\ I32.v i < Seq.length rs })
        (#cs: Ghost.erased (Seq.seq (Seq.seq U8.t))
              { Seq.length cs == Seq.length rs /\
                0 <= I32.v j /\ I32.v j < Seq.length (Seq.index cs (I32.v i)) })
  requires J.full a rs cs
  requires pure (not (A.is_null (Seq.index rs (I32.v i))))
  ensures  J.full a rs (Seq.upd cs (I32.v i) (Seq.upd (Seq.index cs (I32.v i)) (I32.v j) v))
{
  J.open_full a;
  let r = J.read a i;
  J.take a (I32.v i);
  NA.elim r;
  A.write r j v;
  NA.intro r;
  J.restore a (I32.v i);
  J.close a;
}

/// Two moves out of one slot: the second `take` finds a hole.
/// (Must fail at the second `J.take`, on `Seq.index own i`.)
[@@expect_failure]
fn take_twice (a: A.array (A.array U8.t)) (i: I32.t)
              (#rs: Ghost.erased (Seq.seq (A.array U8.t))) (#cs: Ghost.erased (Seq.seq (Seq.seq U8.t)))
  requires J.full a rs cs
  requires pure (Seq.length cs == Seq.length rs /\ 0 <= I32.v i /\ I32.v i < Seq.length rs)
  ensures  emp
{
  J.open_full a;
  J.take a (I32.v i);
  J.take a (I32.v i);
  drop_ (J.pts_to a _ _ _);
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
                 (#rs: Ghost.erased (Seq.seq (A.array U8.t)) { 0 <= I32.v n /\ I32.v n < Seq.length rs })
                 (#cs: Ghost.erased (Seq.seq (Seq.seq U8.t)) { Seq.length cs == Seq.length rs })
  requires J.full a rs cs
  requires A.pts_to b c
  ensures  J.full a (Seq.upd rs (I32.v n) b) (Seq.upd cs (I32.v n) c)
{
  J.open_full a;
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
              (#rs: Ghost.erased (Seq.seq (A.array U8.t))) (#cs: Ghost.erased (Seq.seq (Seq.seq U8.t)))
  requires J.full a rs cs
  requires pure (Seq.length cs == Seq.length rs /\ 0 <= I32.v i /\ I32.v i < Seq.length rs)
  ensures  J.full a rs cs
{
  J.open_full a;
  J.take a (I32.v i);
  drop_ (NA.pts_to _ _);
  J.close a;
}
