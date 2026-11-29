module MailboxIsoFacts
#lang-pulse

(* F100 (doc/translation.md R36.4): an owned object as a mailbox message, Pony's `iso`.
   The message is the whole of the object's invariant at full permission, at some model:
   posting it consumes the object as `[Consumes]` does (R4.9c), and the receiver owns it
   outright, knowing of its model only what the model type's refinement says. *)

open Pulse
module B = Pulse.Lib.Box
module MB = Pulse.Lib.CSharp.Mailbox
module CT = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32
module T = FStar.Tactics

(* ---- the class module, as R3.9 emits it for `Counter` (test/counter_class) ---- *)

noeq type class_Counter__raw = { fld_count: I32.t }
let class_Counter = B.box class_Counter__raw
let class_Counter__model__pred (m: int) : prop = m >= 0
type class_Counter__model = m: int { class_Counter__model__pred m }
let class_Counter__inv (this: class_Counter) (#[T.exact (`1.0R)] p: perm) (m: class_Counter__model) : slprop =
  exists* (r: class_Counter__raw).
    B.pts_to this #p r **
    pure (((I32.v r.fld_count) >= 0) /\ m == (I32.v r.fld_count))

(* ---- emitted for a class used as a message: the predicate and its instance ---- *)

let class_Counter__message (x: class_Counter) : slprop =
  exists* (m: class_Counter__model). class_Counter__inv x #1.0R m

instance is_send_class_Counter__message (x: class_Counter) : is_send (class_Counter__message x) =
  FStar.Tactics.Typeclasses.solve

(* ---- the methods, as emitted ---- *)

fn func_Counter__ctor ()
  requires emp
  returns  var_result: class_Counter
  ensures  exists* post_this. class_Counter__inv var_result #1.0R post_this ** pure (post_this == 0)
{
  let var_result = B.alloc ({ fld_count = 0l });
  let t0 = B.op_Bang var_result;
  fold class_Counter__inv var_result (I32.v t0.fld_count);
  var_result
}

fn func_Counter_Get (var_this: class_Counter) (#pre_this: erased class_Counter__model) (#perm_this: perm)
  requires class_Counter__inv var_this #perm_this pre_this
  returns  var_result: I32.t
  ensures  class_Counter__inv var_this #perm_this pre_this ** pure (I32.v var_result == reveal pre_this)
{
  unfold class_Counter__inv var_this #perm_this pre_this;
  let t0 = B.op_Bang var_this;
  let t1 = t0.fld_count;
  fold class_Counter__inv var_this #perm_this pre_this;
  t1
}

(*  static void Read(MailboxReader<Counter> inbox, int[] last)   -- here: no array; the value is dropped
    {   while (inbox.Receive(out var c)) c.Get();   }                                       *)
divergent
fn func_W_Read (var_inbox: MB.mailbox class_Counter) (#p_inbox: perm)
  requires MB.reader var_inbox #p_inbox class_Counter__message
  ensures  MB.reader var_inbox #p_inbox class_Counter__message
{
  let mut brk = false;
  while (not !brk)
    invariant exists* b. pts_to brk b ** MB.reader var_inbox #p_inbox class_Counter__message
  {
    let res = MB.receive #_ #class_Counter__message var_inbox B.null;
    if (snd res) {
      let var_c = fst res;
      rewrite (class_Counter__message (fst res)) as (class_Counter__message var_c);
      unfold (class_Counter__message var_c);
      let v = func_Counter_Get var_c;
      // The receiver owns the object: it knows the model's refinement, and nothing else.
      assert (pure (I32.v v >= 0));
      with m. assert (class_Counter__inv var_c #1.0R m);
      drop_ (class_Counter__inv var_c #1.0R m);
    } else {
      rewrite emp as emp;
      brk := true;
    }
  }
}

(*  var c = new Counter(); w.Post(c);                                                       *)
divergent
fn func_W_Send (var_outbox: MB.mailbox class_Counter) (#q: perm)
  requires MB.writer var_outbox #q class_Counter__message
  ensures  MB.writer var_outbox #q class_Counter__message
{
  let var_c = func_Counter__ctor ();
  fold (class_Counter__message var_c);
  MB.post var_outbox var_c;
}

(* After `w.Post(c)` the sender owns nothing of `c`: a read fails for want of its invariant. *)
[@@expect_failure]
divergent
fn use_after_post (var_outbox: MB.mailbox class_Counter) (#q: perm)
  requires MB.writer var_outbox #q class_Counter__message
  ensures  MB.writer var_outbox #q class_Counter__message
{
  let var_c = func_Counter__ctor ();
  fold (class_Counter__message var_c);
  MB.post var_outbox var_c;
  let _ = func_Counter_Get var_c;
  ()
}

(* A half-owned object cannot be posted: the message is the whole invariant. *)
[@@expect_failure]
divergent
fn post_shared_half (var_outbox: MB.mailbox class_Counter) (#q: perm)
  (var_c: class_Counter) (#m: erased class_Counter__model)
  requires MB.writer var_outbox #q class_Counter__message ** class_Counter__inv var_c #0.5R m
  ensures  MB.writer var_outbox #q class_Counter__message
{
  fold (class_Counter__message var_c);
  MB.post var_outbox var_c;
}
