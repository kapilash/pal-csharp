module MailboxTagFacts
#lang-pulse

(* F101 (doc/translation.md R36.9): tags, shutdown model (c). A tag is some share of the
   mailbox's handle and nothing of its right to post: it is copied into a thread the way a
   shared object's handle is (R34.10's `dup` at `__start`, `drop_` at `__join`), never
   split or gathered, and `Complete()` does not wait for it. A tag's `Post` returns false
   once the mailbox is complete. The actor is MailboxFacts' `Sum`. *)

open Pulse
open Pulse.Lib.CSharp.Array
open MailboxFacts
module A = Pulse.Lib.CSharp.Array
module MB = Pulse.Lib.CSharp.Mailbox
module CT = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32
module Seq = FStar.Seq
module U8 = FStar.UInt8

(*  static void Offer(MailboxTag<int> to) { if (to.Post(1)) to.Post(2); }                  *)
divergent
fn func_W_Offer (var_to: MB.mailbox I32.t)
  requires MB.tag var_to MB.msg_value
  ensures  MB.tag var_to MB.msg_value
{
  fold (MB.msg_value 1l);
  let t0 = MB.post_tag var_to 1l;
  MB.unsent t0 1l;
  if (t0) {
    fold (MB.msg_value 2l);
    let t1 = MB.post_tag var_to 2l;
    MB.unsent t1 2l;
    ()
  } else {
    ()
  }
}

(* R34.10's wrappers, with the tag treated as a shared handle is: copied at `__start`. *)
divergent
fn func_W_Offer__body (var_to: MB.mailbox I32.t) ()
  requires MB.tag var_to MB.msg_value
  ensures  MB.tag var_to MB.msg_value
{ func_W_Offer var_to }

fn func_W_Offer__thread (var_to: MB.mailbox I32.t)
  requires MB.tag var_to MB.msg_value
  returns  t: CT.thread (MB.tag var_to MB.msg_value) (MB.tag var_to MB.msg_value)
  ensures  (MB.tag var_to MB.msg_value) ** CT.unstarted t
{ CT.create _ _ (func_W_Offer__body var_to) }

fn func_W_Offer__start (var_to: MB.mailbox I32.t)
  (t: CT.thread (MB.tag var_to MB.msg_value) (MB.tag var_to MB.msg_value))
  requires CT.unstarted t ** (MB.tag var_to MB.msg_value)
  ensures  CT.joinable t ** MB.tag var_to MB.msg_value
{
  dup (MB.tag var_to MB.msg_value) ();
  CT.start t
}

divergent
fn func_W_Offer__join (var_to: MB.mailbox I32.t)
  (t: CT.thread (MB.tag var_to MB.msg_value) (MB.tag var_to MB.msg_value))
  requires CT.joinable t ** MB.tag var_to MB.msg_value
  ensures  MB.tag var_to MB.msg_value
{
  CT.join t;
  drop_ (MB.tag var_to MB.msg_value)
}

(*  var (outbox, inbox) = Mailbox.Create<int>(4);
    var tag = outbox.Tag();
    var consumer = new Thread(() => Sum(inbox, acc));
    var a = new Thread(() => Offer(tag)); var b = new Thread(() => Offer(tag));
    consumer.Start(); a.Start(); b.Start();
    outbox.Complete();                  // the offerers are not joined first
    consumer.Join(); a.Join(); b.Join();                                                   *)
divergent
fn func_W_Run (var_acc: array I32.t) (#pre_acc: erased (Seq.seq I32.t))
  requires A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1)
  ensures  exists* post_acc. A.pts_to var_acc post_acc
{
  let var_outbox = MB.create #I32.t (MB.msg_value #I32.t) 4l;
  let var_tag = MB.tag_of var_outbox;
  MB.share_reader var_outbox;
  let var_consumer = func_W_Sum__thread var_outbox var_acc #(1.0R /. 2.0R /. 2.0R);
  let var_a = func_W_Offer__thread var_tag;
  let var_b = func_W_Offer__thread var_tag;
  func_W_Sum__start var_outbox var_acc var_consumer;
  func_W_Offer__start var_tag var_a;
  func_W_Offer__start var_tag var_b;
  MB.complete var_outbox;
  func_W_Sum__join var_outbox var_acc var_consumer;
  MB.gather_reader var_outbox;
  func_W_Offer__join var_tag var_a;
  func_W_Offer__join var_tag var_b;
  MB.drop_tag var_tag;
  MB.drop_reader var_outbox;
}

(* A tag is not a writer: it cannot complete the mailbox. *)
[@@expect_failure]
divergent
fn complete_by_tag (var_outbox: MB.mailbox I32.t)
  requires MB.writer var_outbox #1.0R MB.msg_value
  ensures  emp
{
  let var_tag = MB.tag_of var_outbox;
  MB.drop_writer var_outbox;
  MB.complete var_tag;
  admit ()
}

(* What a tag posted is gone either way: the C# local cannot be used after `Post`. *)
[@@expect_failure]
divergent
fn use_after_tag_post (var_to: MB.mailbox (array U8.t))
  requires MB.tag var_to (MB.msg_array #U8.t)
  ensures  MB.tag var_to (MB.msg_array #U8.t)
{
  let var_b = alloc 4l 0uy;
  fold (MB.msg_array var_b);
  let t0 = MB.post_tag var_to var_b;
  MB.unsent t0 var_b;
  A.write var_b 0l 1uy;
  admit ()
}

(*  if (to.Post(b)) { } else { if (b.Length > 0) b[0] = 1; }
    An owned message posted through a tag in an `if` condition is the `else` arm's again:
    the conditional `post_tag` leaves is reduced by the branch on its flag (F101). *)
divergent
fn reclaim (var_to: MB.mailbox (array U8.t))
  requires MB.tag var_to (MB.msg_array #U8.t)
  ensures  MB.tag var_to (MB.msg_array #U8.t)
{
  let var_b = alloc 4l 0uy;
  fold (MB.msg_array var_b);
  let t0 = MB.post_tag var_to var_b;
  if (t0) {
    ()
  } else {
    unfold (MB.msg_array var_b);
    with s. assert (A.pts_to var_b s);
    let n = A.length_i32 var_b;
    if (I32.lt 0l n) { A.write var_b 0l 1uy; };
    with s'. assert (A.pts_to var_b s');
    drop_ (A.pts_to var_b s');
  }
}

(* In the arm where the post succeeded the message is gone. *)
[@@expect_failure]
divergent
fn reclaim_wrong_arm (var_to: MB.mailbox (array U8.t))
  requires MB.tag var_to (MB.msg_array #U8.t)
  ensures  MB.tag var_to (MB.msg_array #U8.t)
{
  let var_b = alloc 4l 0uy;
  fold (MB.msg_array var_b);
  let t0 = MB.post_tag var_to var_b;
  if (t0) {
    unfold (MB.msg_array var_b);
    admit ()
  } else {
    admit ()
  }
}
