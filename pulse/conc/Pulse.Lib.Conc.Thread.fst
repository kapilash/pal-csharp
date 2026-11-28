module Pulse.Lib.Conc.Thread
(* Reference implementation: Pulse.Lib.Send.fork' for the thread, and a one-shot
   Pulse.Lib.ConditionVar to carry the postcondition back to the joiner. *)
#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Send

module CV = Pulse.Lib.ConditionVar

noeq
type thread (pre post:slprop) = {
  body : unit -> stt_div unit pre (fun _ -> post);
  done : CV.cvar_t;
}

let unstarted #pre #post t = CV.send t.done post ** CV.recv t.done post

let joinable #pre #post t = CV.recv t.done post

instance is_send_joinable #pre #post t = CV.is_send_recv t.done post

fn create (pre post:slprop) {| iq: is_send post |}
  (f:unit -> stt_div unit pre (fun _ -> post))
  returns t:thread pre post
  ensures unstarted t
{
  let c = CV.create post #iq;
  let t : thread pre post = { body = f; done = c };
  rewrite (CV.send c post ** CV.recv c post)
       as (CV.send t.done post ** CV.recv t.done post);
  fold (unstarted t);
  t
}

divergent
fn run (#pre #post:slprop) (t:thread pre post) ()
  requires pre ** CV.send t.done post
  ensures emp
{
  t.body ();
  CV.signal t.done;
}

fn start (#pre #post:slprop) {| ip: is_send pre |} (t:thread pre post)
  requires unstarted t
  requires pre
  ensures joinable t
{
  unfold (unstarted t);
  fork' (pre ** CV.send t.done post)
    #(is_send_star pre (CV.send t.done post) #ip #(CV.is_send_send t.done post))
    (run t);
  fold (joinable t);
}

divergent
fn join (#pre #post:slprop) (t:thread pre post)
  requires joinable t
  ensures post
{
  unfold (joinable t);
  CV.wait t.done;
}
