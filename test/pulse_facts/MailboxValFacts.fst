module MailboxValFacts
#lang-pulse

(* F99 (doc/translation.md R36.4): a shared object as a mailbox message (not Pony's `val`).
   Posting a shared object is a C# reference copy, so it is R34.6's `dup`: the sender keeps
   its handle and the message carries another. The `dup` needs no step of its own: folding
   the message predicate copies the handle, because it is duplicable. The receiver gets "some" handle, the same
   shape a constructor's result has, and calls the object's methods with it. The default a
   receive returns when the mailbox is complete is `B.null`, which no code reads (the loop
   breaks). *)

open Pulse
open SharedFacts
module B = Pulse.Lib.Box
module MB = Pulse.Lib.CSharp.Mailbox
module CT = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32

(* ---- emitted once per shared class, next to the handle ---- *)

let class_Tally__message (x: class_Tally) : slprop =
  exists* (r: class_Tally__raw). class_Tally__shared x r

instance is_send_class_Tally__message (x: class_Tally) : is_send (class_Tally__message x) =
  FStar.Tactics.Typeclasses.solve

(*  static void Bump(MailboxReader<Tally> inbox)
    {   while (inbox.Receive(out var t)) t.TryBump();   }                                   *)
divergent
fn func_W_Bump (var_inbox: MB.mailbox class_Tally) (#p_inbox: perm)
  requires MB.reader var_inbox #p_inbox class_Tally__message
  ensures  MB.reader var_inbox #p_inbox class_Tally__message
{
  let mut brk = false;
  while (not !brk)
    invariant exists* b. pts_to brk b ** MB.reader var_inbox #p_inbox class_Tally__message
  {
    let res = MB.receive #_ #class_Tally__message var_inbox B.null;
    if (snd res) {
      let var_t = fst res;
      rewrite (class_Tally__message (fst res)) as (class_Tally__message var_t);
      unfold (class_Tally__message var_t);
      let _ = func_Tally_TryBump var_t;
      // The local goes out of scope: its handle is dropped, as any shared local's is.
      drop_ (exists* r. class_Tally__shared var_t r);
    } else {
      rewrite emp as emp;
      brk := true;
    }
  }
}

divergent
fn func_W_Bump__body (var_inbox: MB.mailbox class_Tally) (#p_inbox: perm) ()
  requires MB.reader var_inbox #p_inbox class_Tally__message
  ensures  MB.reader var_inbox #p_inbox class_Tally__message
{
  func_W_Bump var_inbox
}

fn func_W_Bump__thread (var_inbox: MB.mailbox class_Tally) (#p_inbox: perm)
  preserves MB.reader var_inbox #p_inbox class_Tally__message
  returns  t: CT.thread (MB.reader var_inbox #p_inbox class_Tally__message)
                        (MB.reader var_inbox #p_inbox class_Tally__message)
  ensures  CT.unstarted t
{
  CT.create _ _ (func_W_Bump__body var_inbox #p_inbox)
}

fn func_W_Bump__start (var_inbox: MB.mailbox class_Tally) (#p_inbox: perm)
  (t: CT.thread (MB.reader var_inbox #p_inbox class_Tally__message)
                (MB.reader var_inbox #p_inbox class_Tally__message))
  requires CT.unstarted t ** MB.reader var_inbox #p_inbox class_Tally__message
  ensures  CT.joinable t
{
  CT.start t
}

divergent
fn func_W_Bump__join (var_inbox: MB.mailbox class_Tally) (#p_inbox: perm)
  (t: CT.thread (MB.reader var_inbox #p_inbox class_Tally__message)
                (MB.reader var_inbox #p_inbox class_Tally__message))
  requires CT.joinable t
  ensures  MB.reader var_inbox #p_inbox class_Tally__message
{
  CT.join t
}

(*  var tally = new Tally(10);
    var (w, r) = Mailbox.Create<Tally>(4);
    var actor = new Thread(() => Bump(r)); actor.Start();
    w.Post(tally); w.Post(tally);
    tally.TryBump();                 // the sender still holds the object
    w.Complete(); actor.Join();                                                             *)
divergent
fn func_W_Run ()
  requires emp
  ensures  emp
{
  let var_tally = func_Tally__ctor 10l;
  let var_mb = MB.create #class_Tally class_Tally__message 4l;
  MB.share_reader var_mb;
  let var_actor = func_W_Bump__thread var_mb #(1.0R /. 2.0R /. 2.0R);
  func_W_Bump__start var_mb var_actor;
  // `w.Post(tally)`, as for any message: fold the predicate, post. Folding it copies the
  // handle, because the handle is duplicable (F99): the sender keeps its own.
  fold (class_Tally__message var_tally);
  MB.post var_mb var_tally;
  fold (class_Tally__message var_tally);
  MB.post var_mb var_tally;
  let _ = func_Tally_TryBump var_tally;
  MB.complete var_mb;
  func_W_Bump__join var_mb var_actor;
  MB.gather_reader var_mb;
  MB.drop_reader var_mb;
  drop_ (exists* r. class_Tally__shared var_tally r);
}

(* Folding the message does not spend the sender's handle: the prover copies a duplicable
   resource rather than consume it (F99). This is the same check as `func_W_Run`, stated alone. *)
divergent
fn post_keeps_handle (var_tally: class_Tally) (#r: erased class_Tally__raw) (var_mb: MB.mailbox class_Tally)
  requires class_Tally__shared var_tally r ** MB.writer var_mb #1.0R class_Tally__message
  ensures  class_Tally__shared var_tally r ** MB.writer var_mb #1.0R class_Tally__message
{
  fold (class_Tally__message var_tally);
  MB.post var_mb var_tally;
}
