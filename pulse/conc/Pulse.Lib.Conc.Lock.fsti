module Pulse.Lib.Conc.Lock
(* A non-re-entrant lock guarding an invariant.

   This interface is the contract. A language binding (pal-go's sync.Mutex,
   pal-csharp's lock) targets this module, never Pulse.Lib.SpinLock directly, so
   that an implementation verified against this interface can replace the one
   in Pulse.Lib.Conc.Lock.fst without changing a single client proof.

   NON-RE-ENTRANCY IS PART OF THE CONTRACT. `acquire` hands out `v` while
   asking for nothing but a share of `lock_alive`, so a second `acquire` by the
   thread that already holds the lock would hand out `v` a second time. That is
   sound only because the second `acquire` never returns (`acquire` is
   `divergent`: it spins or blocks forever). A runtime lock that lets its owner
   re-enter -- C#'s Monitor/`lock`, Java's synchronized, a recursive
   pthread mutex -- does NOT implement this interface, and binding one to it
   proves false theorems: the re-entering code is verified assuming an
   invariant its caller may have broken. Bind only locks whose re-entry
   deadlocks (or fails without returning normally). *)
#lang-pulse

open Pulse.Lib.Pervasives

module T = FStar.Tactics.V2

val lock : Type0

(* A share `p` of the right to use `l`, whose invariant is `v`. *)
val lock_alive
      ([@@@mkey] l:lock)
      (#[T.exact (`1.0R)] p:perm)
      (v:slprop)
  : slprop

instance val is_send_lock_alive l p v {| is_send v |} : is_send (lock_alive l #p v)

(* "This thread holds `l`": the receipt that `release` consumes.

   Deliberately NOT `is_send`: the thread that acquires is the thread that
   releases. Pulse realizes SpinLock over pthread_mutex_t, where unlocking from
   a non-owner is undefined behaviour, and an implementation may rely on owner
   tracking. Clients may send `v` and `lock_alive`, never the receipt. *)
val lock_acquired (l:lock) : slprop

fn new_lock (v:slprop)
  requires v
  returns l:lock
  ensures lock_alive l v

divergent
fn acquire (#v:slprop) (#p:perm) (l:lock)
  preserves lock_alive l #p v
  ensures v
  ensures lock_acquired l

fn release (#v:slprop) (#p:perm) (l:lock)
  preserves lock_alive l #p v
  requires lock_acquired l
  requires v

ghost
fn share (#v:slprop) (#p:perm) (l:lock)
  requires lock_alive l #p v
  ensures lock_alive l #(p /. 2.0R) v
  ensures lock_alive l #(p /. 2.0R) v

[@@allow_ambiguous]
ghost
fn gather (#v:slprop) (#p1 #p2:perm) (l:lock)
  requires lock_alive l #p1 v
  requires lock_alive l #p2 v
  ensures lock_alive l #(p1 +. p2) v

(* Dispose of a lock held at full share, while holding it. The invariant is
   not returned: the caller already has it, from the `acquire` that produced
   `lock_acquired l`. *)
fn free (#v:slprop) (l:lock)
  requires lock_alive l #1.0R v
  requires lock_acquired l
