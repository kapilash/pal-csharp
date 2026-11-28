module Pulse.Lib.Conc.Thread
(* A thread that is created, started once, and joined at most once.

   The three steps are separate because that is how runtimes expose them
   (C#'s `new Thread(f)` / `Start()` / `Join()`, POSIX's attr-then-create), and
   because starting is where the precondition is spent:

     create f            -- nothing runs; `unstarted t pre post`
     start t             -- spends `pre`, which the new thread receives
     join t              -- blocks until the thread finishes; returns `post`

   `unstarted` is consumed by `start`, so a thread cannot be started twice
   (C# throws ThreadStateException), and `joinable` is consumed by `join`, so
   the thread's postcondition is handed out once. Dropping `joinable` (never
   joining) is allowed: Pulse is affine, and the postcondition is simply lost.

   BINDING OBLIGATION. A runtime binding of `join` must guarantee that
   everything the thread did happens-before `join` returns. C#'s Thread.Join
   and pthread_join do. *)
#lang-pulse

open Pulse.Lib.Pervasives

val thread (pre post:slprop) : Type0

val unstarted (#pre #post:slprop) (t:thread pre post) : slprop

val joinable (#pre #post:slprop) (t:thread pre post) : slprop

instance val is_send_joinable (#pre #post:slprop) (t:thread pre post) : is_send (joinable t)

fn create (pre post:slprop) {| is_send post |}
  (f:unit -> stt_div unit pre (fun _ -> post))
  returns t:thread pre post
  ensures unstarted t

fn start (#pre #post:slprop) {| is_send pre |} (t:thread pre post)
  requires unstarted t
  requires pre
  ensures joinable t

divergent
fn join (#pre #post:slprop) (t:thread pre post)
  requires joinable t
  ensures post
