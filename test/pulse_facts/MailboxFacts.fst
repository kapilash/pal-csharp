module MailboxFacts
#lang-pulse

(* F97, F98 (doc/translation.md §36): the hand-executed image of a mailbox. An actor
   (`Sum`) drains its mailbox into an array it owns; a thread (`Produce`) posts to it while
   its creator posts too; the creator joins the poster, completes the mailbox and joins
   the actor. Endpoints copied into a thread are split before it is created and gathered
   after it is joined (R36.6). The negatives fail at the intended step. *)

open Pulse
open Pulse.Lib.CSharp.Array
module A = Pulse.Lib.CSharp.Array
module R = Pulse.Lib.Reference
module MB = Pulse.Lib.CSharp.Mailbox
module CT = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32
module Seq = FStar.Seq
module U8 = FStar.UInt8

(*  static void Sum(MailboxReader<int> inbox, int[] acc)      // [Requires("acc.Length >= 1")]
    {   while (inbox.Receive(out var m)) acc[0] = m;   }                                       *)
divergent
fn func_W_Sum (var_inbox: MB.mailbox I32.t) (var_acc: array I32.t)
  (#p_inbox: perm) (#pre_acc: erased (Seq.seq I32.t))
  requires MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc **
           pure (Seq.length pre_acc >= 1)
  ensures  MB.reader var_inbox #p_inbox MB.msg_value **
           (exists* post_acc. A.pts_to var_acc post_acc ** pure (Seq.length post_acc == Seq.length pre_acc))
{
  A.pts_to_len var_acc;
  let mut var_go = true;
  while (!var_go)
  invariant exists* vgo vacc.
    R.pts_to var_go vgo ** A.pts_to var_acc vacc ** pure (Seq.length vacc == Seq.length pre_acc)
  {
    let res = MB.receive #_ #MB.msg_value var_inbox 0l;
    if (snd res) {
      unfold (MB.msg_value (fst res));
      let var_m = fst res;
      A.write var_acc 0l var_m;
      ()
    } else {
      var_go := false;
    }
  };
  ()
}

(*  static void Produce(MailboxWriter<int> outbox) { outbox.Post(1); outbox.Post(2); }        *)
divergent
fn func_W_Produce (var_outbox: MB.mailbox I32.t) (#q_outbox: perm)
  requires MB.writer var_outbox #q_outbox MB.msg_value
  ensures  MB.writer var_outbox #q_outbox MB.msg_value
{
  fold (MB.msg_value 1l);
  MB.post var_outbox 1l;
  fold (MB.msg_value 2l);
  MB.post var_outbox 2l;
}

(* R34.10's wrappers, unchanged in shape. *)
divergent
fn func_W_Sum__body (var_inbox: MB.mailbox I32.t) (var_acc: array I32.t)
  (#p_inbox: perm) (#pre_acc: erased (Seq.seq I32.t)) ()
  requires MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1)
  ensures  MB.reader var_inbox #p_inbox MB.msg_value **
           (exists* post_acc. A.pts_to var_acc post_acc ** pure (Seq.length post_acc == Seq.length pre_acc))
{ func_W_Sum var_inbox var_acc }

fn func_W_Sum__thread (var_inbox: MB.mailbox I32.t) (var_acc: array I32.t)
  (#p_inbox: perm) (#pre_acc: erased (Seq.seq I32.t))
  preserves MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1)
  returns t: CT.thread (MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1))
                       (MB.reader var_inbox #p_inbox MB.msg_value **
                        (exists* post_acc. A.pts_to var_acc post_acc ** pure (Seq.length post_acc == Seq.length pre_acc)))
  ensures CT.unstarted t
{ CT.create _ _ (func_W_Sum__body var_inbox var_acc #p_inbox #pre_acc) }

fn func_W_Sum__start (var_inbox: MB.mailbox I32.t) (var_acc: array I32.t)
  (#p_inbox: perm) (#pre_acc: erased (Seq.seq I32.t))
  (t: CT.thread (MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1))
                (MB.reader var_inbox #p_inbox MB.msg_value **
                 (exists* post_acc. A.pts_to var_acc post_acc ** pure (Seq.length post_acc == Seq.length pre_acc))))
  requires CT.unstarted t ** MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1)
  ensures  CT.joinable t
{ CT.start t }

divergent
fn func_W_Sum__join (var_inbox: MB.mailbox I32.t) (var_acc: array I32.t)
  (#p_inbox: perm) (#pre_acc: erased (Seq.seq I32.t))
  (t: CT.thread (MB.reader var_inbox #p_inbox MB.msg_value ** A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1))
                (MB.reader var_inbox #p_inbox MB.msg_value **
                 (exists* post_acc. A.pts_to var_acc post_acc ** pure (Seq.length post_acc == Seq.length pre_acc))))
  requires CT.joinable t
  ensures  MB.reader var_inbox #p_inbox MB.msg_value **
           (exists* post_acc. A.pts_to var_acc post_acc ** pure (Seq.length post_acc == Seq.length pre_acc))
{ CT.join t }

divergent
fn func_W_Produce__body (var_outbox: MB.mailbox I32.t) (#q_outbox: perm) ()
  requires MB.writer var_outbox #q_outbox MB.msg_value
  ensures  MB.writer var_outbox #q_outbox MB.msg_value
{ func_W_Produce var_outbox }

fn func_W_Produce__thread (var_outbox: MB.mailbox I32.t) (#q_outbox: perm)
  preserves MB.writer var_outbox #q_outbox MB.msg_value
  returns t: CT.thread (MB.writer var_outbox #q_outbox MB.msg_value) (MB.writer var_outbox #q_outbox MB.msg_value)
  ensures CT.unstarted t
{ CT.create _ _ (func_W_Produce__body var_outbox #q_outbox) }

fn func_W_Produce__start (var_outbox: MB.mailbox I32.t) (#q_outbox: perm)
  (t: CT.thread (MB.writer var_outbox #q_outbox MB.msg_value) (MB.writer var_outbox #q_outbox MB.msg_value))
  requires CT.unstarted t ** MB.writer var_outbox #q_outbox MB.msg_value
  ensures  CT.joinable t
{ CT.start t }

divergent
fn func_W_Produce__join (var_outbox: MB.mailbox I32.t) (#q_outbox: perm)
  (t: CT.thread (MB.writer var_outbox #q_outbox MB.msg_value) (MB.writer var_outbox #q_outbox MB.msg_value))
  requires CT.joinable t
  ensures  MB.writer var_outbox #q_outbox MB.msg_value
{ CT.join t }

(*  static void Run(int[] acc)                                  // [Requires("acc.Length >= 1")]
    {
        var (w, r) = Mailbox.Create<int>(4);
        var consumer = new Thread(() => Sum(r, acc));
        var producer = new Thread(() => Produce(w));
        consumer.Start();
        producer.Start();
        w.Post(3);
        producer.Join();
        w.Complete();
        consumer.Join();
    }                                                                                          *)
divergent
fn func_W_Run (var_acc: array I32.t) (#pre_acc: erased (Seq.seq I32.t))
  requires A.pts_to var_acc pre_acc ** pure (Seq.length pre_acc >= 1)
  ensures  exists* post_acc. A.pts_to var_acc post_acc
{
  let var_mb = MB.create #I32.t (MB.msg_value #I32.t) 4l;
  // An endpoint copied into a thread is shared before the thread is created ...
  MB.share_reader var_mb;
  let var_consumer = func_W_Sum__thread var_mb var_acc;
  MB.share_writer var_mb;
  let var_producer = func_W_Produce__thread var_mb;
  func_W_Sum__start var_mb var_acc var_consumer;
  func_W_Produce__start var_mb var_producer;
  fold (MB.msg_value 3l);
  MB.post var_mb 3l;
  func_W_Produce__join var_mb var_producer;
  // ... and gathered after it is joined, so the whole right to post is back.
  MB.gather_writer var_mb;
  MB.complete var_mb;
  func_W_Sum__join var_mb var_acc var_consumer;
  MB.gather_reader var_mb;
  MB.drop_reader var_mb;
}

(* Completing while the right to post is lent out fails: the writer holds only a half. *)
[@@expect_failure]
divergent
fn complete_while_lent (var_acc: array I32.t)
  requires emp
  ensures  emp
{
  let var_mb = MB.create #I32.t (MB.msg_value #I32.t) 4l;
  MB.share_writer var_mb;
  let var_producer = func_W_Produce__thread var_mb;
  func_W_Produce__start var_mb var_producer;
  MB.complete var_mb;
  admit ()
}

(* Posting after completion fails: `complete` took the writer. *)
[@@expect_failure]
divergent
fn post_after_complete ()
  requires emp
  ensures  emp
{
  let var_mb = MB.create #I32.t (MB.msg_value #I32.t) 4l;
  MB.complete var_mb;
  fold (MB.msg_value 1l);
  MB.post var_mb 1l;
  admit ()
}

(*  static void Drain(MailboxReader<byte[]> inbox)
    {   while (inbox.Receive(out var b)) { if (b.Length > 0) b[0] = 1; }   }
    An array message is owned outright by its receiver (R36.4). The predicate is moved onto
    the local before it is opened, because Pulse finds an array's resource by the array's
    name (F98).                                                                            *)
divergent
fn func_W_Drain (var_inbox: MB.mailbox (array U8.t)) (#p_inbox: perm)
  requires MB.reader var_inbox #p_inbox (MB.msg_array #U8.t)
  ensures  MB.reader var_inbox #p_inbox (MB.msg_array #U8.t)
{
  let mut var_go = true;
  while (!var_go)
  invariant exists* vgo. R.pts_to var_go vgo
  {
    let var_res = MB.receive #_ #(MB.msg_array #U8.t) var_inbox A.null;
    if (snd var_res) {
      let var_b = fst var_res;
      rewrite (MB.msg_array #U8.t (fst var_res)) as (MB.msg_array #U8.t var_b);
      unfold (MB.msg_array #U8.t var_b);
      A.pts_to_len var_b;
      let t0 = length_i32 var_b;
      if (I32.gt t0 0l) { write var_b 0l 1uy; () } else { () };
      with s. assert (A.pts_to var_b s);
      drop_ (A.pts_to var_b s);
      ()
    } else {
      var_go := false;
    }
  };
  ()
}

(*  static void Send(MailboxWriter<byte[]> outbox) { var b = new byte[4]; outbox.Post(b); b[0] = 1; }
    A message once posted belongs to the receiver: the sender's write fails.               *)
[@@expect_failure]
divergent
fn use_after_post (var_outbox: MB.mailbox (array U8.t)) (#q_outbox: perm)
  requires MB.writer var_outbox #q_outbox (MB.msg_array #U8.t)
  ensures  MB.writer var_outbox #q_outbox (MB.msg_array #U8.t)
{
  let var_b = alloc 4l 0uy;
  fold (MB.msg_array #U8.t var_b);
  MB.post var_outbox var_b;
  write var_b 0l 1uy;
  admit ()
}
