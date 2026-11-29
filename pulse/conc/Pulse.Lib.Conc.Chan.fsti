module Pulse.Lib.Conc.Chan
#lang-pulse
open Pulse
open Pulse.Lib.Send
module R = Pulse.Lib.Reference
module Seq = FStar.Seq
module T = FStar.Tactics.V2
module TC = FStar.Tactics.Typeclasses

(* A channel with Concurrent Separation Logic ownership transfer: each value
   sent carries `inv x` from sender to receiver. Bounded FIFO buffering
   (capacity > 0), synchronous rendezvous (capacity == 0) with an optional
   resource `ack` handed back from receiver to sender, and a close protocol.

   `chan_live` is the handle (any fraction may send and receive); `chan_open` is
   the right to send, and `close` takes all of it, so no `send` can follow a close.
   `send_ok` sends with `chan_live` alone and is told, by returning `false`, that the
   channel was closed.

   Language-neutral: the capacity is a `nat`. Ported from pal-go's
   Pulse.Lib.Go.Chan, whose Go-specific payload helpers stay there.
   Zero axioms: built on SpinLock, Box, ConditionVar, and GhostPCMReference. *)

val chan (a:Type0) : Type0

(* The channel's capacity: 0 for a rendezvous channel. *)
val capacity (#a:Type0) (c:chan a) : nat


(* Fractional liveness of the channel handle (sufficient for recv_ok / try_recv). *)
val chan_live (#a:Type0) ([@@@mkey] c:chan a) (#[T.exact (`1.0R)] p:perm) (inv:a -> slprop) : slprop

(* Fractional liveness of an unbuffered synchronous rendezvous channel (`capacity c == 0`)
   transferring `inv x` from sender to receiver and `ack` from receiver back to sender. *)
val sync_chan_live (#a:Type0) ([@@@mkey] c:chan a) (#[T.exact (`1.0R)] p:perm) (inv:a -> slprop) (ack:slprop) : slprop

(* Fractional proof that the channel is still open. Any fraction allows send,
   try_send, recv, and try_recv_open; full 1.0R is consumed by close. *)
val chan_open (#a:Type0) ([@@@mkey] c:chan a) (#[T.exact (`1.0R)] q:perm) : slprop

instance val is_send_chan_live (#a:Type0) (c:chan a) (#p:perm) (inv:a -> slprop) {| (x:a -> is_send (inv x)) |}
  : is_send (chan_live c #p inv)

instance val is_send_sync_chan_live (#a:Type0) (c:chan a) (#p:perm) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |}
  : is_send (sync_chan_live c #p inv ack)

instance val is_send_chan_open (#a:Type0) (c:chan a) (#q:perm)
  : is_send (chan_open c #q)

type try_recv_res (a:Type0) =
  | TryEmpty
  | TryClosed
  | TryVal : v:a -> try_recv_res a

let try_recv_post (#a:Type0) (inv:a -> slprop) (r:try_recv_res a) : slprop =
  match r with
  | TryVal v -> inv v
  | TryEmpty -> emp
  | TryClosed -> emp

let try_recv_post_sync (#a:Type0) (inv:a -> slprop) (ack:slprop) (r:try_recv_res a) : slprop =
  match r with
  | TryVal v -> inv v
  | TryEmpty -> ack
  | TryClosed -> ack

fn new_chan (#a:Type0) (inv:a -> slprop) {| (x:a -> is_send (inv x)) |} (cap:nat)
  returns c:chan a
  ensures chan_live c #1.0R inv ** chan_open c #1.0R ** pure (capacity c == cap)

(* Upgrade a fresh unbuffered channel (`capacity c == 0`, full #1.0R permission)
   into a synchronous rendezvous channel carrying backward hand-back resource `ack`. *)
divergent
fn bind_ack (#a:Type0) (#inv:a -> slprop) {| (x:a -> is_send (inv x)) |}
  (ack:slprop) {| is_send ack |} (c:chan a)
  requires chan_live c #1.0R inv ** chan_open c #1.0R ** pure (capacity c == 0)
  ensures  sync_chan_live c #1.0R inv ack ** chan_open c #1.0R

divergent
fn send (#a:Type0) (#inv:a -> slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves chan_live c #p inv ** chan_open c #q
  requires  inv x

divergent
fn close (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a)
  preserves chan_live c #p inv
  requires  chan_open c #1.0R

divergent
fn recv (#a:Type0) (#inv:a -> slprop) {| (x:a -> is_send (inv x)) |} (#p #q:perm) (c:chan a)
  preserves chan_live c #p inv ** chan_open c #q
  returns   x:a
  ensures   inv x

divergent
fn recv_ok (#a:Type0) (#inv:a -> slprop) {| (x:a -> is_send (inv x)) |} (#p:perm) (c:chan a) (def:a)
  preserves chan_live c #p inv
  returns   res:(a & bool)
  ensures   (if snd res then inv (fst res) else emp)

divergent
fn try_send (#a:Type0) (#inv:a -> slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves chan_live c #p inv ** chan_open c #q
  requires  inv x
  returns   sent:bool
  ensures   (if sent then emp else inv x)

(* Send without `chan_open`, on a buffered channel: blocks while the channel is full and
   open, and returns `false`, handing `inv x` back, once it is closed. Any holder of
   `chan_live` may call it, so the right to send can be shared freely; `close` still needs
   all of `chan_open`, which whoever closes keeps. *)
divergent
fn send_ok (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a) (x:a)
  preserves chan_live c #p inv
  requires  inv x ** pure (capacity c > 0)
  returns   sent:bool
  ensures   (if sent then emp else inv x)

divergent
fn try_recv (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a)
  preserves chan_live c #p inv
  returns   res:try_recv_res a
  ensures   try_recv_post inv res

divergent
fn try_recv_open (#a:Type0) (#inv:a -> slprop) (#p #q:perm) (c:chan a)
  preserves chan_live c #p inv ** chan_open c #q
  returns   res:option a
  ensures   (match res with | Some v -> inv v | None -> emp)

(* Synchronous rendezvous operations transferring `inv x` forward and `ack` backward. *)

divergent
fn send_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) {| is_send ack |} (#p #q:perm) (c:chan a) (x:a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  inv x
  ensures   ack

divergent
fn close_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack
  requires  chan_open c #1.0R

divergent
fn recv_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (#p #q:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  ack
  returns   x:a
  ensures   inv x

divergent
fn recv_ok_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (#p:perm) (c:chan a) (def:a)
  preserves sync_chan_live c #p inv ack
  requires  ack
  returns   res:(a & bool)
  ensures   (if snd res then inv (fst res) else ack)

divergent
fn try_send_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  inv x
  returns   sent:bool
  ensures   (if sent then ack else inv x)

divergent
fn try_recv_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack
  requires  ack
  returns   res:try_recv_res a
  ensures   try_recv_post_sync inv ack res

divergent
fn try_recv_open_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p #q:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  ack
  returns   res:option a
  ensures   (match res with | Some v -> inv v | None -> ack)

ghost fn share (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a)
  requires chan_live c #p inv
  ensures  chan_live c #(p /. 2.0R) inv ** chan_live c #(p /. 2.0R) inv

[@@allow_ambiguous]
ghost fn gather (#a:Type0) (#inv:a -> slprop) (#p1 #p2:perm) (c:chan a)
  requires chan_live c #p1 inv ** chan_live c #p2 inv
  ensures  chan_live c #(p1 +. p2) inv

ghost fn share_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  requires sync_chan_live c #p inv ack
  ensures  sync_chan_live c #(p /. 2.0R) inv ack ** sync_chan_live c #(p /. 2.0R) inv ack

[@@allow_ambiguous]
ghost fn gather_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p1 #p2:perm) (c:chan a)
  requires sync_chan_live c #p1 inv ack ** sync_chan_live c #p2 inv ack
  ensures  sync_chan_live c #(p1 +. p2) inv ack

ghost fn share_open (#a:Type0) (#q:perm) (c:chan a)
  requires chan_open c #q
  ensures  chan_open c #(q /. 2.0R) ** chan_open c #(q /. 2.0R)

[@@allow_ambiguous]
ghost fn gather_open (#a:Type0) (#q1 #q2:perm) (c:chan a)
  requires chan_open c #q1 ** chan_open c #q2
  ensures  chan_open c #(q1 +. q2)
