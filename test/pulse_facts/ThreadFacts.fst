module ThreadFacts
#lang-pulse

/// §34 probe: the image of R34.10's four wrappers (`__body`, `__thread`, `__start`,
/// `__join`) for a thread body that owns an array and one that shares a `Tally`
/// (SharedFacts), and of a caller that runs both, as three ordinary calls each:
///
/// ```csharp
/// static int Fill(int[] a) { a[0] = 1; return 7; }   // [Requires("a.Length > 0")] ...
/// static void Bumper(Tally t) { t.TryBump(); }
///
/// static int Client(int[] a)                          // [Requires("a.Length == 4")]
/// {
///     var tally = new Tally(10);
///     var f = new Thread(() => Fill(a));
///     var b = new Thread(() => Bumper(tally));
///     f.Start(); b.Start();
///     tally.TryBump();
///     f.Join(); b.Join();
///     return a[0];
/// }
/// ```
///
/// No ghost value is named in the caller: each wrapper's `requires` finds it.

open Pulse
open SharedFacts
open Pulse.Lib.CSharp.Array
module A = Pulse.Lib.CSharp.Array
module B = Pulse.Lib.Box
module CT = Pulse.Lib.Conc.Thread
module I32 = FStar.Int32
module Seq = FStar.Seq

(* ---- an owned array argument: `static int Fill(int[] a)`, not blocking ---- *)

fn func_W_Fill (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t))
  requires A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0)
  returns  var_result: I32.t
  ensures  exists* post_a. A.pts_to var_a post_a **
           pure (Seq.length post_a == Seq.length (reveal pre_a) /\ Seq.length post_a > 0 /\ Seq.index post_a 0 == 1l)
{
  A.pts_to_len var_a;
  A.write var_a 0l 1l;
  7l
}

(* The three wrappers, emitted once per method used as a thread body. *)

divergent
fn func_W_Fill__body (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t)) ()
  requires A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0)
  ensures  exists* post_a. A.pts_to var_a post_a **
           pure (Seq.length post_a == Seq.length (reveal pre_a) /\ Seq.length post_a > 0 /\ Seq.index post_a 0 == 1l)
{
  let _ = func_W_Fill var_a;
  ()
}

fn func_W_Fill__thread (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t))
  preserves A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0)
  returns  t: CT.thread (A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0))
                        (exists* post_a. A.pts_to var_a post_a **
                           pure (Seq.length post_a == Seq.length (reveal pre_a) /\ Seq.length post_a > 0 /\ Seq.index post_a 0 == 1l))
  ensures  CT.unstarted t
{
  CT.create _ _ (func_W_Fill__body var_a #pre_a)
}

fn func_W_Fill__start (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t))
  (t: CT.thread (A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0))
                (exists* post_a. A.pts_to var_a post_a **
                   pure (Seq.length post_a == Seq.length (reveal pre_a) /\ Seq.length post_a > 0 /\ Seq.index post_a 0 == 1l)))
  requires CT.unstarted t ** A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0)
  ensures  CT.joinable t
{
  CT.start t
}

divergent
fn func_W_Fill__join (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t))
  (t: CT.thread (A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) > 0))
                (exists* post_a. A.pts_to var_a post_a **
                   pure (Seq.length post_a == Seq.length (reveal pre_a) /\ Seq.length post_a > 0 /\ Seq.index post_a 0 == 1l)))
  requires CT.joinable t
  ensures  exists* post_a. A.pts_to var_a post_a **
           pure (Seq.length post_a == Seq.length (reveal pre_a) /\ Seq.length post_a > 0 /\ Seq.index post_a 0 == 1l)
{
  CT.join t
}

(* ---- a shared argument: `static void Bumper(Tally t) { t.TryBump(); }`, blocking ---- *)

divergent
fn func_W_Bumper (var_t: class_Tally) (#pre_t: erased class_Tally__raw)
  requires class_Tally__shared var_t pre_t
  ensures  class_Tally__shared var_t pre_t
{
  let _ = func_Tally_TryBump var_t;
  ()
}

divergent
fn func_W_Bumper__body (var_t: class_Tally) (#pre_t: erased class_Tally__raw) ()
  requires class_Tally__shared var_t pre_t
  ensures  class_Tally__shared var_t pre_t
{
  func_W_Bumper var_t
}

fn func_W_Bumper__thread (var_t: class_Tally) (#pre_t: erased class_Tally__raw)
  preserves class_Tally__shared var_t pre_t
  returns  t: CT.thread (class_Tally__shared var_t pre_t) (class_Tally__shared var_t pre_t)
  ensures  CT.unstarted t
{
  CT.create _ _ (func_W_Bumper__body var_t #pre_t)
}

/// A shared argument is `dup`ed: the thread gets a copy, the caller keeps its own.
fn func_W_Bumper__start (var_t: class_Tally) (#pre_t: erased class_Tally__raw)
  (t: CT.thread (class_Tally__shared var_t pre_t) (class_Tally__shared var_t pre_t))
  requires CT.unstarted t ** class_Tally__shared var_t pre_t
  ensures  CT.joinable t ** class_Tally__shared var_t pre_t
{
  dup (class_Tally__shared var_t pre_t) ();
  CT.start t
}

divergent
fn func_W_Bumper__join (var_t: class_Tally) (#pre_t: erased class_Tally__raw)
  (t: CT.thread (class_Tally__shared var_t pre_t) (class_Tally__shared var_t pre_t))
  requires CT.joinable t ** class_Tally__shared var_t pre_t
  ensures  class_Tally__shared var_t pre_t
{
  CT.join t;
  drop_ (class_Tally__shared var_t pre_t)
}

(* ---- the caller, as the ordinary call path would emit it ---- *)

divergent
fn func_W_Client (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t))
  requires A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) == 4)
  returns  var_result: I32.t
  ensures  exists* post_a. A.pts_to var_a post_a
{
  let var_tally = func_Tally__ctor 10l;
  // var f = new Thread(() => Fill(a));
  let var_f = func_W_Fill__thread var_a;
  // var b = new Thread(() => Bumper(tally));
  let var_b = func_W_Bumper__thread var_tally;
  // f.Start(); b.Start();
  func_W_Fill__start var_a var_f;
  func_W_Bumper__start var_tally var_b;
  let _ = func_Tally_TryBump var_tally;
  // f.Join(); b.Join();
  func_W_Fill__join var_a var_f;
  func_W_Bumper__join var_tally var_b;
  A.pts_to_len var_a;
  let t0 = A.read var_a 0l;
  drop_ (exists* r. class_Tally__shared var_tally r);
  t0
}

/// Must fail at the write: the array is used while the thread owns it.
[@@expect_failure]
fn race (var_a: array I32.t) (#pre_a: erased (Seq.seq I32.t))
  requires A.pts_to var_a pre_a ** pure (Seq.length (reveal pre_a) == 4)
  ensures  emp
{
  let var_f = func_W_Fill__thread var_a;
  func_W_Fill__start var_a var_f;
  A.write var_a 1l 2l;
  drop_ (CT.joinable var_f);
  admit ()
}
