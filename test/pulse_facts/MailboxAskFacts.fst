module MailboxAskFacts
#lang-pulse

(* F102 (doc/translation.md R36.10): request/reply. A request is posted with a one-shot
   reply right; the server's receive loop spends it with `reply`; the client's `await`
   receives the one answer. Replying twice, and awaiting twice, fail in Pulse. Pulse's
   resources are affine, so an unanswered request is not a Pulse error: the translator
   refuses to drop a reply right (R36.10). *)

open Pulse
module MB = Pulse.Lib.CSharp.Mailbox
module CT = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32

let req = MB.ask I32.t I32.t

(*  static void Echo(MailboxReader<Ask<int, int>> inbox)
    {   while (inbox.Receive(out var ask)) ask.Reply(ask.Request);   }                      *)
divergent
fn func_W_Echo (var_inbox: MB.mailbox req) (#p_inbox: perm)
  requires MB.reader var_inbox #p_inbox MB.msg_ask
  ensures  MB.reader var_inbox #p_inbox MB.msg_ask
{
  let mut brk = false;
  while (not !brk)
    invariant exists* b. pts_to brk b ** MB.reader var_inbox #p_inbox MB.msg_ask
  {
    let d = MB.no_ask #I32.t #I32.t 0l;
    let res = MB.receive #_ #MB.msg_ask var_inbox d;
    if (snd res) {
      let var_ask = fst res;
      rewrite (MB.msg_ask (fst res)) as (MB.msg_ask var_ask);
      let t0 = var_ask.MB.req;
      MB.reply var_ask t0;
    } else {
      rewrite emp as emp;
      brk := true;
    }
  }
}

divergent
fn func_W_Echo__body (var_inbox: MB.mailbox req) (#p_inbox: perm) ()
  requires MB.reader var_inbox #p_inbox MB.msg_ask
  ensures  MB.reader var_inbox #p_inbox MB.msg_ask
{ func_W_Echo var_inbox }

fn func_W_Echo__thread (var_inbox: MB.mailbox req) (#p_inbox: perm)
  requires MB.reader var_inbox #p_inbox MB.msg_ask
  returns  t: CT.thread (MB.reader var_inbox #p_inbox MB.msg_ask) (MB.reader var_inbox #p_inbox MB.msg_ask)
  ensures  (MB.reader var_inbox #p_inbox MB.msg_ask) ** CT.unstarted t
{ CT.create _ _ (func_W_Echo__body var_inbox #p_inbox) }

fn func_W_Echo__start (var_inbox: MB.mailbox req) (#p_inbox: perm)
  (t: CT.thread (MB.reader var_inbox #p_inbox MB.msg_ask) (MB.reader var_inbox #p_inbox MB.msg_ask))
  requires CT.unstarted t ** (MB.reader var_inbox #p_inbox MB.msg_ask)
  ensures  CT.joinable t
{ CT.start t }

divergent
fn func_W_Echo__join (var_inbox: MB.mailbox req) (#p_inbox: perm)
  (t: CT.thread (MB.reader var_inbox #p_inbox MB.msg_ask) (MB.reader var_inbox #p_inbox MB.msg_ask))
  requires CT.joinable t
  ensures  MB.reader var_inbox #p_inbox MB.msg_ask
{ CT.join t }

(*  var (outbox, inbox) = Mailbox.Create<Ask<int, int>>(4);
    var server = new Thread(() => Echo(inbox)); server.Start();
    var answer = outbox.Ask(5);
    int r = answer.Await();
    outbox.Complete(); server.Join();
    return r;                                                                               *)
divergent
fn func_W_Run ()
  requires emp
  returns  var_result: I32.t
{
  let var_outbox = MB.create #req MB.msg_ask 4l;
  MB.share_reader var_outbox;
  let var_server = func_W_Echo__thread var_outbox #(1.0R /. 2.0R /. 2.0R);
  func_W_Echo__start var_outbox var_server;
  let var_answer = MB.ask_post var_outbox 5l;
  let var_r = MB.await var_answer 0l;
  MB.complete var_outbox;
  func_W_Echo__join var_outbox var_server;
  MB.gather_reader var_outbox;
  MB.drop_reader var_outbox;
  var_r
}

(* A request is answered once: the second reply finds no reply right. *)
[@@expect_failure]
divergent
fn reply_twice (var_ask: req)
  requires MB.msg_ask var_ask
  ensures  emp
{
  MB.reply var_ask 1l;
  MB.reply var_ask 2l;
}

(* An answer is awaited once. *)
[@@expect_failure]
divergent
fn await_twice (var_outbox: MB.mailbox req)
  requires MB.writer var_outbox #1.0R MB.msg_ask
  ensures  MB.writer var_outbox #1.0R MB.msg_ask
{
  let var_answer = MB.ask_post var_outbox 5l;
  let _ = MB.await var_answer 0l;
  let _ = MB.await var_answer 0l;
  ()
}
