module Pulse.Lib.CSharp.Mailbox
#lang-pulse

/// The C# view of a mailbox (doc/translation.md §36): `MailboxWriter<T>` and
/// `MailboxReader<T>` are two endpoints of one `Pulse.Lib.Conc.Chan`. The writer holds the
/// right to post (`chan_open`), the reader only the handle (`chan_live`), so a receiver
/// never holds part of what `complete` has to collect. Nothing here is assumed.

open Pulse
module C = Pulse.Lib.Conc.Chan
module A = Pulse.Lib.CSharp.Array
module I32 = FStar.Int32
module Seq = FStar.Seq
module T = FStar.Tactics

let mailbox (t: Type0) = C.chan t

/// The right to post, at `q`: a share of the handle, and `q` of the right to send.
let writer (#t: Type0) ([@@@mkey] w: mailbox t) (#[T.exact (`1.0R)] q: perm) (inv: t -> slprop) : slprop =
  C.chan_live w #(q /. 2.0R) inv ** C.chan_open w #q

/// The right to receive, at `p`.
let reader (#t: Type0) ([@@@mkey] r: mailbox t) (#[T.exact (`1.0R)] p: perm) (inv: t -> slprop) : slprop =
  C.chan_live r #p inv

fn create (#t: Type0) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |} (cap: I32.t)
  requires pure (I32.v cap >= 1)
  returns  c: mailbox t
  ensures  writer c #1.0R inv ** reader c #(1.0R /. 2.0R) inv
{
  let c = C.new_chan inv (I32.v cap);
  C.share c;
  fold (writer c #1.0R inv);
  fold (reader c #(1.0R /. 2.0R) inv);
  c
}

divergent
fn post (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t) (x: t)
  preserves writer w #q inv
  requires  inv x
{
  unfold (writer w #q inv);
  C.send w x;
  fold (writer w #q inv);
}

divergent
fn receive (#t: Type0) (#inv: t -> slprop) {| (x: t -> is_send (inv x)) |} (#p: perm) (r: mailbox t) (def: t)
  preserves reader r #p inv
  returns   res: (t & bool)
  ensures   (if snd res then inv (fst res) else emp)
{
  unfold (reader r #p inv);
  let res = C.recv_ok #_ #inv r def;
  fold (reader r #p inv);
  res
}

/// Completing takes the whole right to post: no post can follow, and none is lent out.
divergent
fn complete (#t: Type0) (#inv: t -> slprop) (w: mailbox t)
  requires writer w #1.0R inv
{
  unfold (writer w #1.0R inv);
  C.close w;
  drop_ (C.chan_live w #(1.0R /. 2.0R) inv);
}

ghost fn share_writer (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t)
  requires writer w #q inv
  ensures  writer w #(q /. 2.0R) inv ** writer w #(q /. 2.0R) inv
{
  unfold (writer w #q inv);
  C.share w;
  C.share_open w;
  rewrite (C.chan_live w #((q /. 2.0R) /. 2.0R) inv) as (C.chan_live w #((q /. 2.0R) /. 2.0R) inv);
  fold (writer w #(q /. 2.0R) inv);
  fold (writer w #(q /. 2.0R) inv);
}

[@@allow_ambiguous]
ghost fn gather_writer (#t: Type0) (#inv: t -> slprop) (#q1 #q2: perm) (w: mailbox t)
  requires writer w #q1 inv ** writer w #q2 inv
  ensures  writer w #(q1 +. q2) inv
{
  unfold (writer w #q1 inv);
  unfold (writer w #q2 inv);
  C.gather w;
  C.gather_open w;
  rewrite (C.chan_live w #(q1 /. 2.0R +. q2 /. 2.0R) inv) as (C.chan_live w #((q1 +. q2) /. 2.0R) inv);
  fold (writer w #(q1 +. q2) inv);
}

ghost fn share_reader (#t: Type0) (#inv: t -> slprop) (#p: perm) (r: mailbox t)
  requires reader r #p inv
  ensures  reader r #(p /. 2.0R) inv ** reader r #(p /. 2.0R) inv
{
  unfold (reader r #p inv);
  C.share r;
  fold (reader r #(p /. 2.0R) inv);
  fold (reader r #(p /. 2.0R) inv);
}

[@@allow_ambiguous]
ghost fn gather_reader (#t: Type0) (#inv: t -> slprop) (#p1 #p2: perm) (r: mailbox t)
  requires reader r #p1 inv ** reader r #p2 inv
  ensures  reader r #(p1 +. p2) inv
{
  unfold (reader r #p1 inv);
  unfold (reader r #p2 inv);
  C.gather r;
  fold (reader r #(p1 +. p2) inv);
}

/// An endpoint no longer used is dropped at whatever share is held (a C# reference going
/// out of scope). Dropping a writer gives up its right to post, so the mailbox can then
/// never be completed: its receiver waits forever, which partial correctness allows.
ghost fn drop_reader (#t: Type0) (#inv: t -> slprop) (#p: perm) (r: mailbox t)
  requires reader r #p inv
{
  drop_ (reader r #p inv)
}

ghost fn drop_writer (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t)
  requires writer w #q inv
{
  drop_ (writer w #q inv)
}

instance is_send_writer (#t: Type0) (w: mailbox t) (#q: perm) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |}
  : is_send (writer w #q inv) = FStar.Tactics.Typeclasses.solve

instance is_send_reader (#t: Type0) (r: mailbox t) (#p: perm) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |}
  : is_send (reader r #p inv) = FStar.Tactics.Typeclasses.solve

(* Message predicates, chosen by the emitter from the C# message type. *)

/// A value message (`int`, a struct of values): carries nothing.
let msg_value (#t: Type0) (x: t) : slprop = emp
instance is_send_msg_value (#t: Type0) (x: t) : is_send (msg_value x) = FStar.Tactics.Typeclasses.solve

/// An array message: the array itself, owned outright (`iso`); the sender gives it up.
let msg_array (#t: Type0) (a: A.array t) : slprop = exists* (s: Seq.seq t). A.pts_to a s
instance is_send_msg_array (#t: Type0) (a: A.array t) : is_send (msg_array a) = FStar.Tactics.Typeclasses.solve
