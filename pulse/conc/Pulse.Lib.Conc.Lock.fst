module Pulse.Lib.Conc.Lock
(* The reference implementation: Pulse's own spin lock. A binding may instead
   supply an implementation verified against Pulse.Lib.Conc.Lock.fsti. *)
#lang-pulse

open Pulse.Lib.Pervasives

module SLK = Pulse.Lib.SpinLock

let lock = SLK.lock

let lock_alive l #p v = SLK.lock_alive l #p v

instance is_send_lock_alive l p v #_ = SLK.is_send_lock_alive l p v

let lock_acquired l = SLK.lock_acquired l

fn new_lock (v:slprop)
  requires v
  returns l:lock
  ensures lock_alive l v
{
  let l = SLK.new_lock v;
  fold (lock_alive l #1.0R v);
  l
}

divergent
fn acquire (#v:slprop) (#p:perm) (l:lock)
  preserves lock_alive l #p v
  ensures v
  ensures lock_acquired l
{
  unfold (lock_alive l #p v);
  SLK.acquire l;
  fold (lock_alive l #p v);
  fold (lock_acquired l);
}

fn release (#v:slprop) (#p:perm) (l:lock)
  preserves lock_alive l #p v
  requires lock_acquired l
  requires v
{
  unfold (lock_alive l #p v);
  unfold (lock_acquired l);
  SLK.release l;
  fold (lock_alive l #p v);
}

ghost
fn share (#v:slprop) (#p:perm) (l:lock)
  requires lock_alive l #p v
  ensures lock_alive l #(p /. 2.0R) v
  ensures lock_alive l #(p /. 2.0R) v
{
  unfold (lock_alive l #p v);
  SLK.share l;
  fold (lock_alive l #(p /. 2.0R) v);
  fold (lock_alive l #(p /. 2.0R) v);
}

[@@allow_ambiguous]
ghost
fn gather (#v:slprop) (#p1 #p2:perm) (l:lock)
  requires lock_alive l #p1 v
  requires lock_alive l #p2 v
  ensures lock_alive l #(p1 +. p2) v
{
  unfold (lock_alive l #p1 v);
  unfold (lock_alive l #p2 v);
  SLK.gather l;
  fold (lock_alive l #(p1 +. p2) v);
}

fn free (#v:slprop) (l:lock)
  requires lock_alive l #1.0R v
  requires lock_acquired l
{
  unfold (lock_alive l #1.0R v);
  unfold (lock_acquired l);
  SLK.free l;
}
