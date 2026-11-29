module Pulse.Lib.Conc.Chan
#lang-pulse
open Pulse
open Pulse.Lib.Send
open FStar.PCM
module B = Pulse.Lib.Box
module R = Pulse.Lib.Reference
module Seq = FStar.Seq
module SLK = Pulse.Lib.SpinLock
module CV = Pulse.Lib.ConditionVar
module GPR = Pulse.Lib.GhostPCMReference
module T = FStar.Tactics.V2
module TC = FStar.Tactics.Typeclasses

(* Ghost PCM tracking authoritative closed flag + fractional open witnesses.
   While any open witness (Some q) exists, the authoritative flag must be false.
   Closing requires full 1.0R open witness and consumes it, making double-close
   and send-after-close statically impossible. *)

type chan_state = option bool & option perm

let cs_valid (x:chan_state) : prop =
  let (a, f) = x in
  (match a, f with
   | Some true, Some _ -> False
   | _, _ -> True) /\
  (match f with
   | Some p -> p <=. 1.0R
   | None -> True)

let cs_composable : symrel chan_state =
  fun x y ->
    let (a1, f1) = x in
    let (a2, f2) = y in
    (match a1, a2 with
     | Some _, Some _ -> False
     | Some true, None -> None? f2
     | None, Some true -> None? f1
     | _, _ -> True) /\
    (match f1, f2 with
     | Some p1, Some p2 -> p1 +. p2 <=. 1.0R
     | _, _ -> True)

let cs_op (x:chan_state) (y:chan_state{cs_composable x y}) : chan_state =
  let (a1, f1) = x in
  let (a2, f2) = y in
  let a = match a1, a2 with
    | Some b, None -> Some b
    | None, Some b -> Some b
    | None, None -> None
  in
  let f = match f1, f2 with
    | Some p1, Some p2 -> Some (p1 +. p2)
    | Some p, None -> Some p
    | None, Some p -> Some p
    | None, None -> None
  in
  (a, f)

let cs_one : chan_state = (None, None)

let cs_pcm : pcm chan_state = {
  p = {
    composable = cs_composable;
    op = cs_op;
    one = cs_one;
  };
  comm = (fun _ _ -> ());
  assoc = (fun _ _ _ -> ());
  assoc_r = (fun _ _ _ -> ());
  is_unit = (fun _ -> ());
  refine = cs_valid;
}

let upd_close : frame_preserving_upd cs_pcm (Some false, Some 1.0R) (Some true, None) =
  fun _ -> (Some true, None)

(* Bounded FIFO linked queue used when cap > 0. *)

noeq
type node (a:Type0) : Type0 = {
  elem: a;
  next: option (B.box (node a));
}

let rec queue_inv (#a:Type0) (inv:a -> slprop) (l:list a) (hd:option (B.box (node a)))
  : Tot slprop (decreases l)
  = match l with
    | [] -> pure (hd == None)
    | x :: xs ->
      exists* (b:B.box (node a)) (tl:option (B.box (node a))).
        pure (hd == Some b) **
        B.pts_to b #1.0R { elem = x; next = tl } **
        inv x **
        queue_inv inv xs tl

let is_send_queue_inv_cons
  (#a:Type0) (inv:a -> slprop) {| inst:(x:a -> is_send (inv x)) |}
  (x:a) (xs:list a) (hd:option (B.box (node a)))
  {| ih:(tl:option (B.box (node a)) -> is_send (queue_inv inv xs tl)) |}
  : is_send (exists* (b:B.box (node a)) (tl:option (B.box (node a))).
      pure (hd == Some b) **
      B.pts_to b #1.0R { elem = x; next = tl } **
      inv x **
      queue_inv inv xs tl)
  = TC.solve

let rec is_send_queue_inv_aux
  (#a:Type0) (inv:a -> slprop) {| inst:(x:a -> is_send (inv x)) |}
  (l:list a) (hd:option (B.box (node a)))
  : Tot (is_send (queue_inv inv l hd)) (decreases l)
  = match l with
    | [] ->
      assert_norm (queue_inv inv [] hd == pure (hd == None));
      is_send_placeless (pure (hd == None))
    | x :: xs ->
      assert_norm (queue_inv inv (x :: xs) hd ==
        (exists* (b:B.box (node a)) (tl:option (B.box (node a))).
          pure (hd == Some b) **
          B.pts_to b #1.0R { elem = x; next = tl } **
          inv x **
          queue_inv inv xs tl));
      is_send_queue_inv_cons inv #inst x xs hd #(fun tl -> is_send_queue_inv_aux inv #inst xs tl)

instance is_send_queue_inv (#a:Type0) (inv:a -> slprop) {| inst:(x:a -> is_send (inv x)) |}
  (l:list a) (hd:option (B.box (node a)))
  : is_send (queue_inv inv l hd)
  = is_send_queue_inv_aux inv #inst l hd

(* Synchronous rendezvous slot used when cap == 0.
   Supports symmetric sender-first and receiver-first handshakes, transferring
   `inv elem` from sender to receiver and `ack` from receiver back to sender. *)

noeq
type rdv_waiter (a:Type0) : Type0 =
  | RdvIdle
  | RdvSender : elem:a -> ack_cv:CV.cvar_t -> qopen:perm -> rdv_waiter a
  | RdvRecv   : val_box:B.box (option a) -> val_cv:CV.cvar_t -> rdv_waiter a

let rdv_sender_post (ack:slprop) (tok:GPR.gref cs_pcm) (qs:perm) : slprop =
  ack ** pure (qs <=. 1.0R) ** GPR.pts_to #chan_state #cs_pcm tok (None, Some qs)

instance is_send_rdv_sender_post (ack:slprop) {| is_send ack |} (tok:GPR.gref cs_pcm) (qs:perm)
  : is_send (rdv_sender_post ack tok qs)
  = TC.solve

let rdv_recv_payload (#a:Type0) (inv:a -> slprop) (ack:slprop) (res:option a) : slprop =
  match res with
  | Some v -> inv v
  | None -> ack

instance is_send_rdv_recv_payload (#a:Type0) (inv:a -> slprop) (ack:slprop)
  {| inst:(x:a -> is_send (inv x)) |} {| inst_ack:is_send ack |} (res:option a)
  : is_send (rdv_recv_payload inv ack res)
  = match res with
    | Some v ->
      assert_norm (rdv_recv_payload inv ack (Some v) == inv v);
      inst v
    | None ->
      assert_norm (rdv_recv_payload inv ack None == ack);
      inst_ack

let rdv_recv_post (#a:Type0) (inv:a -> slprop) (ack:slprop) (vb:B.box (option a)) : slprop =
  exists* (res:option a). B.pts_to vb #1.0R res ** rdv_recv_payload inv ack res

instance is_send_rdv_recv_post (#a:Type0) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (vb:B.box (option a))
  : is_send (rdv_recv_post inv ack vb)
  = TC.solve

let rdv_inv (#a:Type0) (inv:a -> slprop) (ack:slprop) (tok:GPR.gref cs_pcm) (r:rdv_waiter a) : slprop =
  match r with
  | RdvIdle -> emp
  | RdvSender elem acv qs ->
    pure (qs <=. 1.0R) **
    inv elem **
    GPR.pts_to #chan_state #cs_pcm tok (None, Some qs) **
    CV.send acv (rdv_sender_post ack tok qs)
  | RdvRecv vb vcv ->
    B.pts_to vb #1.0R None **
    ack **
    CV.send vcv (rdv_recv_post inv ack vb)

let is_send_rdv_sender (#a:Type0) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |}
  (tok:GPR.gref cs_pcm) (elem:a) (acv:CV.cvar_t) (qs:perm)
  : is_send (pure (qs <=. 1.0R) ** inv elem ** GPR.pts_to #chan_state #cs_pcm tok (None, Some qs) ** CV.send acv (rdv_sender_post ack tok qs))
  = TC.solve

let is_send_rdv_recv (#a:Type0) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |}
  (vb:B.box (option a)) (vcv:CV.cvar_t)
  : is_send (B.pts_to vb #1.0R None ** ack ** CV.send vcv (rdv_recv_post inv ack vb))
  = TC.solve

instance is_send_rdv_inv (#a:Type0) (inv:a -> slprop) (ack:slprop)
  {| inst:(x:a -> is_send (inv x)) |} {| inst_ack:is_send ack |}
  (tok:GPR.gref cs_pcm) (r:rdv_waiter a)
  : is_send (rdv_inv inv ack tok r)
  = match r with
    | RdvIdle ->
      assert_norm (rdv_inv inv ack tok RdvIdle == emp);
      is_send_placeless emp
    | RdvSender elem acv qs ->
      assert_norm (rdv_inv inv ack tok (RdvSender elem acv qs) ==
        (pure (qs <=. 1.0R) ** inv elem ** GPR.pts_to #chan_state #cs_pcm tok (None, Some qs) ** CV.send acv (rdv_sender_post ack tok qs)));
      is_send_rdv_sender inv ack #inst #inst_ack tok elem acv qs
    | RdvRecv vb vcv ->
      assert_norm (rdv_inv inv ack tok (RdvRecv vb vcv) ==
        (B.pts_to vb #1.0R None ** ack ** CV.send vcv (rdv_recv_post inv ack vb)));
      is_send_rdv_recv inv ack #inst #inst_ack vb vcv

let chan_inv (#a:Type0) (inv:a -> slprop) (ack:slprop) (cap:nat)
  (hd_box:B.box (option (B.box (node a))))
  (len_box:B.box nat)
  (rdv_box:B.box (rdv_waiter a))
  (closed_box:B.box bool)
  (tok:GPR.gref cs_pcm) : slprop =
  exists* (l:list a) (hd:option (B.box (node a))) (r:rdv_waiter a) (cl:bool).
    B.pts_to hd_box #1.0R hd **
    queue_inv inv l hd **
    B.pts_to len_box #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= cap) **
    B.pts_to rdv_box #1.0R r **
    rdv_inv inv ack tok r **
    pure (cap > 0 ==> RdvIdle? r) **
    B.pts_to closed_box #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm tok (Some cl, None)

instance is_send_chan_inv (#a:Type0) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |}
  (cap:nat)
  (hd_box:B.box (option (B.box (node a))))
  (len_box:B.box nat)
  (rdv_box:B.box (rdv_waiter a))
  (closed_box:B.box bool)
  (tok:GPR.gref cs_pcm)
  : is_send (chan_inv inv ack cap hd_box len_box rdv_box closed_box tok)
  = TC.solve

noeq
type chan_core (a:Type0) : Type0 = {
  lk: SLK.lock;
  hd: B.box (option (B.box (node a)));
  qlen: B.box nat;
  rdv: B.box (rdv_waiter a);
  closed: B.box bool;
}

noeq
type chan (a:Type0) : Type0 = {
  core: B.box (chan_core a);
  tok: GPR.gref cs_pcm;
  cap: nat;
}

let capacity (#a:Type0) (c:chan a) : nat = c.cap

let chan_live_gen (#a:Type0) (c:chan a) (#p:perm) (inv:a -> slprop) (ack:slprop) : slprop =
  exists* (core:chan_core a).
    B.pts_to c.core #p core **
    SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok)

instance is_send_chan_live_gen (#a:Type0) (c:chan a) (#p:perm) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |}
  : is_send (chan_live_gen c #p inv ack)
  = TC.solve

let chan_live (#a:Type0) ([@@@mkey] c:chan a) (#[T.exact (`1.0R)] p:perm) (inv:a -> slprop) : slprop =
  chan_live_gen c #p inv emp

let sync_chan_live (#a:Type0) ([@@@mkey] c:chan a) (#[T.exact (`1.0R)] p:perm) (inv:a -> slprop) (ack:slprop) : slprop =
  chan_live_gen c #p inv ack ** pure (c.cap == 0)

let chan_open (#a:Type0) ([@@@mkey] c:chan a) (#[T.exact (`1.0R)] q:perm) : slprop =
  pure (q <=. 1.0R) ** GPR.pts_to #chan_state #cs_pcm c.tok (None, Some q)

instance is_send_chan_live (#a:Type0) (c:chan a) (#p:perm) (inv:a -> slprop) {| (x:a -> is_send (inv x)) |}
  : is_send (chan_live c #p inv)
  = TC.solve

instance is_send_sync_chan_live (#a:Type0) (c:chan a) (#p:perm) (inv:a -> slprop) (ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |}
  : is_send (sync_chan_live c #p inv ack)
  = TC.solve

instance is_send_chan_open (#a:Type0) (c:chan a) (#q:perm)
  : is_send (chan_open c #q)
  = TC.solve

(* Queue helpers *)

let rec snoc_elem (#a:Type0) (l:list a) (x:a) : list a =
  match l with
  | [] -> [x]
  | y :: ys -> y :: snoc_elem ys x

let rec snoc_elem_len (#a:Type0) (l:list a) (x:a)
  : Lemma (ensures List.Tot.length (snoc_elem l x) == List.Tot.length l + 1)
          (decreases l)
          [SMTPat (List.Tot.length (snoc_elem l x))]
  = match l with
    | [] -> ()
    | _ :: ys -> snoc_elem_len ys x

ghost fn elim_queue_none (#a:Type0) (#inv:a -> slprop) (#l:list a)
  requires queue_inv inv l None
  ensures  pure (l == [])
{
  match l {
    [] -> {
      unfold (queue_inv inv [] None);
      ()
    }
    y :: ys -> {
      unfold (queue_inv inv (y :: ys) None);
      unreachable ()
    }
  }
}

ghost fn elim_queue_some (#a:Type0) (#inv:a -> slprop) (#l:list a) (b:B.box (node a))
  requires queue_inv inv l (Some b)
  ensures  exists* (y:a) (ys:list a) (tl:option (B.box (node a))).
    pure (l == y :: ys) **
    B.pts_to b #1.0R ({ elem = y; next = tl }) **
    inv y **
    queue_inv inv ys tl
{
  match l {
    [] -> {
      unfold (queue_inv inv [] (Some b));
      unreachable ()
    }
    y :: ys -> {
      unfold (queue_inv inv (y :: ys) (Some b));
      with b0 tl. assert (pure (Some b == Some b0) ** B.pts_to b0 #1.0R ({ elem = y; next = tl }));
      rewrite each b0 as b;
      ()
    }
  }
}

fn rec push_back
  (#a:Type0) (#inv:a -> slprop) (#l:erased (list a))
  (hd:option (B.box (node a))) (x:a)
  requires queue_inv inv l hd ** inv x
  returns  hd':option (B.box (node a))
  ensures  queue_inv inv (snoc_elem l x) hd'
  decreases (reveal l)
{
  match hd {
    None -> {
      elim_queue_none #a #inv #l;
      let b = B.alloc ({ elem = x; next = None });
      fold (queue_inv inv [] None);
      fold (queue_inv inv [x] (Some b));
      rewrite (queue_inv inv [x] (Some b))
           as (queue_inv inv (snoc_elem l x) (Some b));
      Some b
    }
    Some b -> {
      elim_queue_some #a #inv #l b;
      with y ys tl. assert (pure (reveal l == y :: ys) ** B.pts_to b #1.0R { elem = y; next = tl } ** inv y ** queue_inv inv ys tl);
      let nd = B.(!b);
      rewrite (queue_inv inv ys tl) as (queue_inv inv ys nd.next);
      let tl' = push_back #a #inv #(hide ys) nd.next x;
      B.(b := { elem = nd.elem; next = tl' });
      rewrite (B.pts_to b #1.0R { elem = nd.elem; next = tl' })
           as (B.pts_to b #1.0R { elem = y; next = tl' });
      fold (queue_inv inv (y :: snoc_elem ys x) (Some b));
      rewrite (queue_inv inv (y :: snoc_elem ys x) (Some b))
           as (queue_inv inv (snoc_elem l x) (Some b));
      Some b
    }
  }
}

ghost fn prove_open (#a:Type0) (#cl:bool) (#q:perm{q <=. 1.0R}) (tok:GPR.gref cs_pcm)
  preserves GPR.pts_to #chan_state #cs_pcm tok (Some cl, None) **
            GPR.pts_to #chan_state #cs_pcm tok (None, Some q)
  ensures   pure (cl == false)
{
  let _ = GPR.gather tok (Some cl, None) (None, Some q);
  assert (pure (cl == false));
  GPR.share tok (Some cl, None) (None, Some q);
}

(* Creation and rendezvous upgrade *)

fn new_chan (#a:Type0) (inv:a -> slprop) {| (x:a -> is_send (inv x)) |} (cap:nat)
  returns c:chan a
  ensures chan_live c #1.0R inv ** chan_open c #1.0R ** pure (capacity c == cap)
{
  let hd_box = B.alloc #(option (B.box (node a))) None;
  let len_box = B.alloc #nat 0;
  let rdv_box = B.alloc #(rdv_waiter a) (RdvIdle #a);
  let closed_box = B.alloc #bool false;
  let tok = GPR.alloc #chan_state #cs_pcm (Some false, Some 1.0R);
  rewrite (GPR.pts_to #chan_state #cs_pcm tok (Some false, Some 1.0R))
       as (GPR.pts_to #chan_state #cs_pcm tok (op cs_pcm (Some false, None) (None, Some 1.0R)));
  GPR.share tok (Some false, None) (None, Some 1.0R);
  let ccap : nat = cap;
  fold (queue_inv inv [] None);
  fold (rdv_inv inv emp tok (RdvIdle #a));
  fold (chan_inv inv emp ccap hd_box len_box rdv_box closed_box tok);
  let lk = SLK.new_lock (chan_inv inv emp ccap hd_box len_box rdv_box closed_box tok);
  let core : chan_core a = { lk = lk; hd = hd_box; qlen = len_box; rdv = rdv_box; closed = closed_box };
  let core_box = B.alloc #(chan_core a) core;
  let c : chan a = { core = core_box; tok = tok; cap = ccap };
  rewrite (B.pts_to core_box #1.0R core) as (B.pts_to c.core #1.0R core);
  rewrite (SLK.lock_alive lk #1.0R (chan_inv inv emp ccap hd_box len_box rdv_box closed_box tok))
       as (SLK.lock_alive core.lk #1.0R (chan_inv inv emp c.cap core.hd core.qlen core.rdv core.closed c.tok));
  fold (chan_live_gen c #1.0R inv emp);
  fold (chan_live c #1.0R inv);
  rewrite (GPR.pts_to #chan_state #cs_pcm tok (None, Some 1.0R))
       as (GPR.pts_to #chan_state #cs_pcm c.tok (None, Some 1.0R));
  fold (chan_open c #1.0R);
  c
}

divergent
fn bind_ack (#a:Type0) (#inv:a -> slprop) {| (x:a -> is_send (inv x)) |}
  (ack:slprop) {| is_send ack |} (c:chan a)
  requires chan_live c #1.0R inv ** chan_open c #1.0R ** pure (capacity c == 0)
  ensures  sync_chan_live c #1.0R inv ack ** chan_open c #1.0R
{
  unfold (chan_live c #1.0R inv);
  unfold (chan_live_gen c #1.0R inv emp);
  with old_core. assert (B.pts_to c.core #1.0R old_core ** SLK.lock_alive old_core.lk #1.0R (chan_inv inv emp c.cap old_core.hd old_core.qlen old_core.rdv old_core.closed c.tok));
  let oc = B.(!c.core);
  rewrite (SLK.lock_alive old_core.lk #1.0R (chan_inv inv emp c.cap old_core.hd old_core.qlen old_core.rdv old_core.closed c.tok))
       as (SLK.lock_alive oc.lk #1.0R (chan_inv inv emp c.cap oc.hd oc.qlen oc.rdv oc.closed c.tok));
  SLK.acquire oc.lk;
  SLK.free oc.lk;
  unfold (chan_inv inv emp c.cap oc.hd oc.qlen oc.rdv oc.closed c.tok);
  with l hd r cl. assert (
    B.pts_to oc.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to oc.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to oc.rdv #1.0R r **
    rdv_inv inv emp c.tok r **
    B.pts_to oc.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  drop_ (B.pts_to oc.hd #1.0R hd);
  drop_ (queue_inv inv l hd);
  drop_ (B.pts_to oc.qlen #1.0R (List.Tot.length l));
  drop_ (B.pts_to oc.rdv #1.0R r);
  drop_ (rdv_inv inv emp c.tok r);
  let cur_cl = B.(!oc.closed);
  drop_ (B.pts_to oc.closed #1.0R cl);
  let hd_box = B.alloc #(option (B.box (node a))) None;
  let len_box = B.alloc #nat 0;
  let rdv_box = B.alloc #(rdv_waiter a) (RdvIdle #a);
  let closed_box = B.alloc #bool cur_cl;
  rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None))
       as (GPR.pts_to #chan_state #cs_pcm c.tok (Some cur_cl, None));
  fold (queue_inv inv [] None);
  fold (rdv_inv inv ack c.tok (RdvIdle #a));
  fold (chan_inv inv ack c.cap hd_box len_box rdv_box closed_box c.tok);
  let lk = SLK.new_lock (chan_inv inv ack c.cap hd_box len_box rdv_box closed_box c.tok);
  let nc : chan_core a = { lk = lk; hd = hd_box; qlen = len_box; rdv = rdv_box; closed = closed_box };
  B.(c.core := nc);
  rewrite (SLK.lock_alive lk #1.0R (chan_inv inv ack c.cap hd_box len_box rdv_box closed_box c.tok))
       as (SLK.lock_alive nc.lk #1.0R (chan_inv inv ack c.cap nc.hd nc.qlen nc.rdv nc.closed c.tok));
  fold (chan_live_gen c #1.0R inv ack);
  fold (sync_chan_live c #1.0R inv ack);
}

(* Internal generic synchronous rendezvous & bounded FIFO operations *)

divergent
fn rec send_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) {| is_send ack |} (#p #q:perm) (c:chan a) (x:a)
  preserves chan_live_gen c #p inv ack ** chan_open c #q
  requires  inv x ** pure (c.cap == 0 \/ ack == emp)
  ensures   ack
{
  unfold (chan_live_gen c #p inv ack);
  unfold (chan_open c #q);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  prove_open #a #cl #q c.tok;
  if (c.cap = 0) {
    let cur_r = B.(!core.rdv);
    match cur_r {
      RdvRecv vb vcv -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvRecv vb vcv));
        unfold (rdv_inv inv ack c.tok (RdvRecv vb vcv));
        B.(vb := Some x);
        fold (rdv_recv_payload inv ack (Some x));
        fold (rdv_recv_post inv ack vb);
        B.(core.rdv := RdvIdle #a);
        fold (rdv_inv inv ack c.tok (RdvIdle #a));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        CV.signal vcv;
      }
      RdvIdle -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvIdle #a));
        unfold (rdv_inv inv ack c.tok (RdvIdle #a));
        let qs : perm = q /. 2.0R;
        rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (None, Some q))
             as (GPR.pts_to #chan_state #cs_pcm c.tok (op cs_pcm (None, Some qs) (None, Some qs)));
        GPR.share c.tok (None, Some qs) (None, Some qs);
        let acv = CV.create (rdv_sender_post ack c.tok qs) #_;
        B.(core.rdv := RdvSender x acv qs);
        fold (rdv_inv inv ack c.tok (RdvSender x acv qs));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        CV.wait acv;
        unfold (rdv_sender_post ack c.tok qs);
        let _ = GPR.gather c.tok (None, Some qs) (None, Some qs);
        rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (op cs_pcm (None, Some qs) (None, Some qs)))
             as (GPR.pts_to #chan_state #cs_pcm c.tok (None, Some q));
        fold (chan_open c #q);
      }
      RdvSender elem acv qs -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        send_gen #a #inv #ack #_ #p #q c x
      }
    }
  } else {
    let n = B.(!core.qlen);
    if (n < c.cap) {
      let cur = B.(!core.hd);
      rewrite (queue_inv inv l hd) as (queue_inv inv l cur);
      let hd' = push_back #a #inv #l cur x;
      B.(core.hd := hd');
      B.(core.qlen := n + 1);
      rewrite (B.pts_to core.qlen #1.0R (n + 1))
           as (B.pts_to core.qlen #1.0R (List.Tot.length (snoc_elem l x)));
      fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv ack);
      fold (chan_open c #q);
      rewrite emp as ack;
    } else {
      fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv ack);
      fold (chan_open c #q);
      send_gen #a #inv #ack #_ #p #q c x
    }
  }
}

divergent
fn close_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  preserves chan_live_gen c #p inv ack
  requires  chan_open c #1.0R
{
  unfold (chan_live_gen c #p inv ack);
  unfold (chan_open c #1.0R);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  let cur_r = B.(!core.rdv);
  match cur_r {
    RdvSender elem acv qs -> {
      rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvSender elem acv qs));
      unfold (rdv_inv inv ack c.tok (RdvSender elem acv qs));
      let _ = GPR.gather c.tok (None, Some 1.0R) (None, Some qs);
      assert (pure False);
      unreachable ()
    }
    RdvRecv vb vcv -> {
      rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvRecv vb vcv));
      unfold (rdv_inv inv ack c.tok (RdvRecv vb vcv));
      let _ = GPR.gather c.tok (Some cl, None) (None, Some 1.0R);
      assert (pure (cl == false));
      rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (op cs_pcm (Some cl, None) (None, Some 1.0R)))
           as (GPR.pts_to #chan_state #cs_pcm c.tok (Some false, Some 1.0R));
      GPR.write c.tok (Some false, Some 1.0R) (Some true, None) upd_close;
      B.(core.closed := true);
      B.(core.rdv := RdvIdle #a);
      fold (rdv_inv inv ack c.tok (RdvIdle #a));
      fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv ack);
      fold (rdv_recv_payload inv ack (None #a));
      fold (rdv_recv_post inv ack vb);
      CV.signal vcv;
    }
    RdvIdle -> {
      let _ = GPR.gather c.tok (Some cl, None) (None, Some 1.0R);
      assert (pure (cl == false));
      rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (op cs_pcm (Some cl, None) (None, Some 1.0R)))
           as (GPR.pts_to #chan_state #cs_pcm c.tok (Some false, Some 1.0R));
      GPR.write c.tok (Some false, Some 1.0R) (Some true, None) upd_close;
      B.(core.closed := true);
      fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv ack);
    }
  }
}

divergent
fn rec recv_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (#p #q:perm) (c:chan a)
  preserves chan_live_gen c #p inv ack ** chan_open c #q
  requires  ack
  returns   x:a
  ensures   inv x
{
  unfold (chan_live_gen c #p inv ack);
  unfold (chan_open c #q);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  prove_open #a #cl #q c.tok;
  if (c.cap = 0) {
    let cur_r = B.(!core.rdv);
    match cur_r {
      RdvSender elem acv qs -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        unfold (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        B.(core.rdv := RdvIdle #a);
        fold (rdv_inv inv ack c.tok (RdvIdle #a));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        fold (rdv_sender_post ack c.tok qs);
        CV.signal acv;
        elem
      }
      RdvIdle -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvIdle #a));
        unfold (rdv_inv inv ack c.tok (RdvIdle #a));
        let vb = B.alloc #(option a) None;
        let vcv = CV.create (rdv_recv_post inv ack vb) #_;
        B.(core.rdv := RdvRecv vb vcv);
        fold (rdv_inv inv ack c.tok (RdvRecv vb vcv));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        CV.wait vcv;
        unfold (rdv_recv_post inv ack vb);
        with res. assert (B.pts_to vb #1.0R res ** rdv_recv_payload inv ack res);
        let rv = B.(!vb);
        B.free vb;
        match rv {
          Some v -> {
            rewrite (rdv_recv_payload inv ack res) as (rdv_recv_payload inv ack (Some v));
            unfold (rdv_recv_payload inv ack (Some v));
            v
          }
          None -> {
            rewrite (rdv_recv_payload inv ack res) as (rdv_recv_payload inv ack (None #a));
            unfold (rdv_recv_payload inv ack (None #a));
            recv_gen #a #inv #ack #_ #_ #p #q c
          }
        }
      }
      RdvRecv vb vcv -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        recv_gen #a #inv #ack #_ #_ #p #q c
      }
    }
  } else {
    let cur = B.(!core.hd);
    match cur {
      None -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        recv_gen #a #inv #ack #_ #_ #p #q c
      }
      Some b -> {
        rewrite (queue_inv inv l hd) as (queue_inv inv l (Some b));
        elim_queue_some #a #inv #l b;
        with y ys tl. assert (pure (reveal l == y :: ys) ** B.pts_to b #1.0R ({ elem = y; next = tl }) ** inv y ** queue_inv inv ys tl);
        let nd = B.(!b);
        B.free b;
        B.(core.hd := nd.next);
        let n = B.(!core.qlen);
        B.(core.qlen := n - 1);
        rewrite (B.pts_to core.qlen #1.0R (n - 1))
             as (B.pts_to core.qlen #1.0R (List.Tot.length ys));
        rewrite (queue_inv inv ys tl) as (queue_inv inv ys nd.next);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        drop_ ack;
        rewrite (inv y) as (inv nd.elem);
        nd.elem
      }
    }
  }
}

divergent
fn rec recv_ok_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (#p:perm) (c:chan a) (def:a)
  preserves chan_live_gen c #p inv ack
  requires  ack
  returns   res:(a & bool)
  ensures   (if snd res then inv (fst res) else ack)
{
  unfold (chan_live_gen c #p inv ack);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  if (c.cap = 0) {
    let cur_r = B.(!core.rdv);
    match cur_r {
      RdvSender elem acv qs -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        unfold (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        B.(core.rdv := RdvIdle #a);
        fold (rdv_inv inv ack c.tok (RdvIdle #a));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (rdv_sender_post ack c.tok qs);
        CV.signal acv;
        let res : (a & bool) = (elem, true);
        rewrite (inv elem) as (if snd res then inv (fst res) else ack);
        res
      }
      RdvIdle -> {
        let is_cl = B.(!core.closed);
        if is_cl {
          fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
          SLK.release core.lk;
          fold (chan_live_gen c #p inv ack);
          let res : (a & bool) = (def, false);
          rewrite ack as (if snd res then inv (fst res) else ack);
          res
        } else {
          rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvIdle #a));
          unfold (rdv_inv inv ack c.tok (RdvIdle #a));
          let vb = B.alloc #(option a) None;
          let vcv = CV.create (rdv_recv_post inv ack vb) #_;
          B.(core.rdv := RdvRecv vb vcv);
          fold (rdv_inv inv ack c.tok (RdvRecv vb vcv));
          fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
          SLK.release core.lk;
          fold (chan_live_gen c #p inv ack);
          CV.wait vcv;
          unfold (rdv_recv_post inv ack vb);
          with rv0. assert (B.pts_to vb #1.0R rv0 ** rdv_recv_payload inv ack rv0);
          let rv = B.(!vb);
          B.free vb;
          match rv {
            Some v -> {
              rewrite (rdv_recv_payload inv ack rv0) as (rdv_recv_payload inv ack (Some v));
              unfold (rdv_recv_payload inv ack (Some v));
              let res : (a & bool) = (v, true);
              rewrite (inv v) as (if snd res then inv (fst res) else ack);
              res
            }
            None -> {
              rewrite (rdv_recv_payload inv ack rv0) as (rdv_recv_payload inv ack (None #a));
              unfold (rdv_recv_payload inv ack (None #a));
              let res : (a & bool) = (def, false);
              rewrite ack as (if snd res then inv (fst res) else ack);
              res
            }
          }
        }
      }
      RdvRecv vb vcv -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        recv_ok_gen #a #inv #ack #_ #_ #p c def
      }
    }
  } else {
    let cur = B.(!core.hd);
    match cur {
      None -> {
        let is_cl = B.(!core.closed);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        if is_cl {
          let res : (a & bool) = (def, false);
          rewrite ack as (if snd res then inv (fst res) else ack);
          res
        } else {
          recv_ok_gen #a #inv #ack #_ #_ #p c def
        }
      }
      Some b -> {
        rewrite (queue_inv inv l hd) as (queue_inv inv l (Some b));
        elim_queue_some #a #inv #l b;
        with y ys tl. assert (pure (reveal l == y :: ys) ** B.pts_to b #1.0R ({ elem = y; next = tl }) ** inv y ** queue_inv inv ys tl);
        let nd = B.(!b);
        B.free b;
        B.(core.hd := nd.next);
        let n = B.(!core.qlen);
        B.(core.qlen := n - 1);
        rewrite (B.pts_to core.qlen #1.0R (n - 1))
             as (B.pts_to core.qlen #1.0R (List.Tot.length ys));
        rewrite (queue_inv inv ys tl) as (queue_inv inv ys nd.next);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        drop_ ack;
        rewrite (inv y) as (inv nd.elem);
        let res : (a & bool) = (nd.elem, true);
        rewrite (inv nd.elem) as (if snd res then inv (fst res) else ack);
        res
      }
    }
  }
}

divergent
fn try_send_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves chan_live_gen c #p inv ack ** chan_open c #q
  requires  inv x ** pure (c.cap == 0 \/ ack == emp)
  returns   sent:bool
  ensures   (if sent then ack else inv x)
{
  unfold (chan_live_gen c #p inv ack);
  unfold (chan_open c #q);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  prove_open #a #cl #q c.tok;
  if (c.cap = 0) {
    let cur_r = B.(!core.rdv);
    match cur_r {
      RdvRecv vb vcv -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvRecv vb vcv));
        unfold (rdv_inv inv ack c.tok (RdvRecv vb vcv));
        B.(vb := Some x);
        fold (rdv_recv_payload inv ack (Some x));
        fold (rdv_recv_post inv ack vb);
        B.(core.rdv := RdvIdle #a);
        fold (rdv_inv inv ack c.tok (RdvIdle #a));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        CV.signal vcv;
        let sent = true;
        rewrite ack as (if sent then ack else inv x);
        sent
      }
      RdvIdle -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        let sent = false;
        rewrite (inv x) as (if sent then ack else inv x);
        sent
      }
      RdvSender elem acv qs -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        let sent = false;
        rewrite (inv x) as (if sent then ack else inv x);
        sent
      }
    }
  } else {
    let n = B.(!core.qlen);
    if (n < c.cap) {
      let cur = B.(!core.hd);
      rewrite (queue_inv inv l hd) as (queue_inv inv l cur);
      let hd' = push_back #a #inv #l cur x;
      B.(core.hd := hd');
      B.(core.qlen := n + 1);
      rewrite (B.pts_to core.qlen #1.0R (n + 1))
           as (B.pts_to core.qlen #1.0R (List.Tot.length (snoc_elem l x)));
      fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv ack);
      fold (chan_open c #q);
      let sent = true;
      rewrite emp as (if sent then ack else inv x);
      sent
    } else {
      fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv ack);
      fold (chan_open c #q);
      let sent = false;
      rewrite (inv x) as (if sent then ack else inv x);
      sent
    }
  }
}

divergent
fn try_recv_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  preserves chan_live_gen c #p inv ack
  requires  ack
  returns   res:try_recv_res a
  ensures   try_recv_post_sync inv ack res
{
  unfold (chan_live_gen c #p inv ack);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  if (c.cap = 0) {
    let cur_r = B.(!core.rdv);
    match cur_r {
      RdvSender elem acv qs -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        unfold (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        B.(core.rdv := RdvIdle #a);
        fold (rdv_inv inv ack c.tok (RdvIdle #a));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (rdv_sender_post ack c.tok qs);
        CV.signal acv;
        rewrite (inv elem) as (try_recv_post_sync inv ack (TryVal elem));
        TryVal elem
      }
      RdvIdle -> {
        let is_cl = B.(!core.closed);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        if is_cl {
          rewrite ack as (try_recv_post_sync inv ack (TryClosed #a));
          TryClosed #a
        } else {
          rewrite ack as (try_recv_post_sync inv ack (TryEmpty #a));
          TryEmpty #a
        }
      }
      RdvRecv vb vcv -> {
        let is_cl = B.(!core.closed);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        if is_cl {
          rewrite ack as (try_recv_post_sync inv ack (TryClosed #a));
          TryClosed #a
        } else {
          rewrite ack as (try_recv_post_sync inv ack (TryEmpty #a));
          TryEmpty #a
        }
      }
    }
  } else {
    let cur = B.(!core.hd);
    match cur {
      None -> {
        let is_cl = B.(!core.closed);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        if is_cl {
          rewrite ack as (try_recv_post_sync inv ack (TryClosed #a));
          TryClosed #a
        } else {
          rewrite ack as (try_recv_post_sync inv ack (TryEmpty #a));
          TryEmpty #a
        }
      }
      Some b -> {
        rewrite (queue_inv inv l hd) as (queue_inv inv l (Some b));
        elim_queue_some #a #inv #l b;
        with y ys tl. assert (pure (reveal l == y :: ys) ** B.pts_to b #1.0R ({ elem = y; next = tl }) ** inv y ** queue_inv inv ys tl);
        let nd = B.(!b);
        B.free b;
        B.(core.hd := nd.next);
        let n = B.(!core.qlen);
        B.(core.qlen := n - 1);
        rewrite (B.pts_to core.qlen #1.0R (n - 1))
             as (B.pts_to core.qlen #1.0R (List.Tot.length ys));
        rewrite (queue_inv inv ys tl) as (queue_inv inv ys nd.next);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        drop_ ack;
        rewrite (inv y) as (try_recv_post_sync inv ack (TryVal nd.elem));
        TryVal nd.elem
      }
    }
  }
}

divergent
fn try_recv_open_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p #q:perm) (c:chan a)
  preserves chan_live_gen c #p inv ack ** chan_open c #q
  requires  ack
  returns   res:option a
  ensures   (match res with | Some v -> inv v | None -> ack)
{
  unfold (chan_live_gen c #p inv ack);
  unfold (chan_open c #q);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv ack c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv ack c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  prove_open #a #cl #q c.tok;
  if (c.cap = 0) {
    let cur_r = B.(!core.rdv);
    match cur_r {
      RdvSender elem acv qs -> {
        rewrite (rdv_inv inv ack c.tok r) as (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        unfold (rdv_inv inv ack c.tok (RdvSender elem acv qs));
        B.(core.rdv := RdvIdle #a);
        fold (rdv_inv inv ack c.tok (RdvIdle #a));
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        fold (rdv_sender_post ack c.tok qs);
        CV.signal acv;
        let res : option a = Some elem;
        rewrite (inv elem) as (match res with | Some v -> inv v | None -> ack);
        res
      }
      RdvIdle -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        let res : option a = None #a;
        rewrite ack as (match res with | Some v -> inv v | None -> ack);
        res
      }
      RdvRecv vb vcv -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        let res : option a = None #a;
        rewrite ack as (match res with | Some v -> inv v | None -> ack);
        res
      }
    }
  } else {
    let cur = B.(!core.hd);
    match cur {
      None -> {
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        let res : option a = None #a;
        rewrite ack as (match res with | Some v -> inv v | None -> ack);
        res
      }
      Some b -> {
        rewrite (queue_inv inv l hd) as (queue_inv inv l (Some b));
        elim_queue_some #a #inv #l b;
        with y ys tl. assert (pure (reveal l == y :: ys) ** B.pts_to b #1.0R ({ elem = y; next = tl }) ** inv y ** queue_inv inv ys tl);
        let nd = B.(!b);
        B.free b;
        B.(core.hd := nd.next);
        let n = B.(!core.qlen);
        B.(core.qlen := n - 1);
        rewrite (B.pts_to core.qlen #1.0R (n - 1))
             as (B.pts_to core.qlen #1.0R (List.Tot.length ys));
        rewrite (queue_inv inv ys tl) as (queue_inv inv ys nd.next);
        fold (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok);
        SLK.release core.lk;
        fold (chan_live_gen c #p inv ack);
        fold (chan_open c #q);
        drop_ ack;
        rewrite (inv y) as (inv nd.elem);
        let res : option a = Some nd.elem;
        rewrite (inv nd.elem) as (match res with | Some v -> inv v | None -> ack);
        res
      }
    }
  }
}

(* Public standard channel operations (ack = emp, cap >= 0) *)

divergent
fn send (#a:Type0) (#inv:a -> slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves chan_live c #p inv ** chan_open c #q
  requires  inv x
{
  unfold (chan_live c #p inv);
  send_gen #a #inv #emp #_ #p #q c x;
  fold (chan_live c #p inv);
}

divergent
fn close (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a)
  preserves chan_live c #p inv
  requires  chan_open c #1.0R
{
  unfold (chan_live c #p inv);
  close_gen #a #inv #emp #p c;
  fold (chan_live c #p inv);
}

divergent
fn recv (#a:Type0) (#inv:a -> slprop) {| (x:a -> is_send (inv x)) |} (#p #q:perm) (c:chan a)
  preserves chan_live c #p inv ** chan_open c #q
  returns   x:a
  ensures   inv x
{
  unfold (chan_live c #p inv);
  let r = recv_gen #a #inv #emp #_ #_ #p #q c;
  fold (chan_live c #p inv);
  r
}

divergent
fn recv_ok (#a:Type0) (#inv:a -> slprop) {| (x:a -> is_send (inv x)) |} (#p:perm) (c:chan a) (def:a)
  preserves chan_live c #p inv
  returns   res:(a & bool)
  ensures   (if snd res then inv (fst res) else emp)
{
  unfold (chan_live c #p inv);
  let r = recv_ok_gen #a #inv #emp #_ #_ #p c def;
  fold (chan_live c #p inv);
  r
}

divergent
fn try_send (#a:Type0) (#inv:a -> slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves chan_live c #p inv ** chan_open c #q
  requires  inv x
  returns   sent:bool
  ensures   (if sent then emp else inv x)
{
  unfold (chan_live c #p inv);
  let sent = try_send_gen #a #inv #emp #p #q c x;
  fold (chan_live c #p inv);
  sent
}

(* Send on a buffered channel without the right to send: the channel's own `closed`
   flag, read under its lock, says whether the send may happen. A closed channel takes
   nothing and hands `inv x` back; a full one is retried, as `send` retries. *)
divergent
fn rec send_ok (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a) (x:a)
  preserves chan_live c #p inv
  requires  inv x ** pure (capacity c > 0)
  returns   sent:bool
  ensures   (if sent then emp else inv x)
{
  unfold (chan_live c #p inv);
  unfold (chan_live_gen c #p inv emp);
  with core0. assert (B.pts_to c.core #p core0 ** SLK.lock_alive core0.lk #p (chan_inv inv emp c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok));
  let core = B.(!c.core);
  rewrite (SLK.lock_alive core0.lk #p (chan_inv inv emp c.cap core0.hd core0.qlen core0.rdv core0.closed c.tok))
       as (SLK.lock_alive core.lk #p (chan_inv inv emp c.cap core.hd core.qlen core.rdv core.closed c.tok));
  SLK.acquire core.lk;
  unfold (chan_inv inv emp c.cap core.hd core.qlen core.rdv core.closed c.tok);
  with l hd r cl. assert (
    B.pts_to core.hd #1.0R hd **
    queue_inv inv l hd **
    B.pts_to core.qlen #1.0R (List.Tot.length l) **
    pure (List.Tot.length l <= c.cap) **
    B.pts_to core.rdv #1.0R r **
    rdv_inv inv emp c.tok r **
    B.pts_to core.closed #1.0R cl **
    GPR.pts_to #chan_state #cs_pcm c.tok (Some cl, None));
  let closed = B.(!core.closed);
  if (closed) {
    fold (chan_inv inv emp c.cap core.hd core.qlen core.rdv core.closed c.tok);
    SLK.release core.lk;
    fold (chan_live_gen c #p inv emp);
    fold (chan_live c #p inv);
    false
  } else {
    let n = B.(!core.qlen);
    if (n < c.cap) {
      let cur = B.(!core.hd);
      rewrite (queue_inv inv l hd) as (queue_inv inv l cur);
      let hd' = push_back #a #inv #l cur x;
      B.(core.hd := hd');
      B.(core.qlen := n + 1);
      rewrite (B.pts_to core.qlen #1.0R (n + 1))
           as (B.pts_to core.qlen #1.0R (List.Tot.length (snoc_elem l x)));
      fold (chan_inv inv emp c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv emp);
      fold (chan_live c #p inv);
      true
    } else {
      fold (chan_inv inv emp c.cap core.hd core.qlen core.rdv core.closed c.tok);
      SLK.release core.lk;
      fold (chan_live_gen c #p inv emp);
      fold (chan_live c #p inv);
      send_ok #a #inv #p c x
    }
  }
}

divergent
fn try_recv (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a)
  preserves chan_live c #p inv
  returns   res:try_recv_res a
  ensures   try_recv_post inv res
{
  unfold (chan_live c #p inv);
  let res = try_recv_gen #a #inv #emp #p c;
  fold (chan_live c #p inv);
  rewrite (try_recv_post_sync inv emp res) as (try_recv_post inv res);
  res
}

divergent
fn try_recv_open (#a:Type0) (#inv:a -> slprop) (#p #q:perm) (c:chan a)
  preserves chan_live c #p inv ** chan_open c #q
  returns   res:option a
  ensures   (match res with | Some v -> inv v | None -> emp)
{
  unfold (chan_live c #p inv);
  let res = try_recv_open_gen #a #inv #emp #p #q c;
  fold (chan_live c #p inv);
  res
}

(* Public synchronous rendezvous operations (`cap == 0`, arbitrary `ack`) *)

divergent
fn send_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) {| is_send ack |} (#p #q:perm) (c:chan a) (x:a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  inv x
  ensures   ack
{
  unfold (sync_chan_live c #p inv ack);
  send_gen #a #inv #ack #_ #p #q c x;
  fold (sync_chan_live c #p inv ack);
}

divergent
fn close_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack
  requires  chan_open c #1.0R
{
  unfold (sync_chan_live c #p inv ack);
  close_gen #a #inv #ack #p c;
  fold (sync_chan_live c #p inv ack);
}

divergent
fn recv_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (#p #q:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  ack
  returns   x:a
  ensures   inv x
{
  unfold (sync_chan_live c #p inv ack);
  let r = recv_gen #a #inv #ack #_ #_ #p #q c;
  fold (sync_chan_live c #p inv ack);
  r
}

divergent
fn recv_ok_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop)
  {| (x:a -> is_send (inv x)) |} {| is_send ack |} (#p:perm) (c:chan a) (def:a)
  preserves sync_chan_live c #p inv ack
  requires  ack
  returns   res:(a & bool)
  ensures   (if snd res then inv (fst res) else ack)
{
  unfold (sync_chan_live c #p inv ack);
  let r = recv_ok_gen #a #inv #ack #_ #_ #p c def;
  fold (sync_chan_live c #p inv ack);
  r
}

divergent
fn try_send_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p #q:perm) (c:chan a) (x:a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  inv x
  returns   sent:bool
  ensures   (if sent then ack else inv x)
{
  unfold (sync_chan_live c #p inv ack);
  let sent = try_send_gen #a #inv #ack #p #q c x;
  fold (sync_chan_live c #p inv ack);
  sent
}

divergent
fn try_recv_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack
  requires  ack
  returns   res:try_recv_res a
  ensures   try_recv_post_sync inv ack res
{
  unfold (sync_chan_live c #p inv ack);
  let res = try_recv_gen #a #inv #ack #p c;
  fold (sync_chan_live c #p inv ack);
  res
}

divergent
fn try_recv_open_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p #q:perm) (c:chan a)
  preserves sync_chan_live c #p inv ack ** chan_open c #q
  requires  ack
  returns   res:option a
  ensures   (match res with | Some v -> inv v | None -> ack)
{
  unfold (sync_chan_live c #p inv ack);
  let res = try_recv_open_gen #a #inv #ack #p #q c;
  fold (sync_chan_live c #p inv ack);
  res
}

(* Fractional share / gather *)

ghost fn share_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  requires chan_live_gen c #p inv ack
  ensures  chan_live_gen c #(p /. 2.0R) inv ack ** chan_live_gen c #(p /. 2.0R) inv ack
{
  unfold (chan_live_gen c #p inv ack);
  with core. assert (B.pts_to c.core #p core ** SLK.lock_alive core.lk #p (chan_inv inv ack c.cap core.hd core.qlen core.rdv core.closed c.tok));
  B.share c.core;
  SLK.share core.lk;
  fold (chan_live_gen c #(p /. 2.0R) inv ack);
  fold (chan_live_gen c #(p /. 2.0R) inv ack);
}

ghost fn gather_gen (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p1 #p2:perm) (c:chan a)
  requires chan_live_gen c #p1 inv ack ** chan_live_gen c #p2 inv ack
  ensures  chan_live_gen c #(p1 +. p2) inv ack
{
  unfold (chan_live_gen c #p1 inv ack);
  unfold (chan_live_gen c #p2 inv ack);
  with core1 core2. assert (
    B.pts_to c.core #p1 core1 **
    SLK.lock_alive core1.lk #p1 (chan_inv inv ack c.cap core1.hd core1.qlen core1.rdv core1.closed c.tok) **
    B.pts_to c.core #p2 core2 **
    SLK.lock_alive core2.lk #p2 (chan_inv inv ack c.cap core2.hd core2.qlen core2.rdv core2.closed c.tok));
  B.gather c.core;
  rewrite each core2 as core1;
  SLK.gather core1.lk;
  fold (chan_live_gen c #(p1 +. p2) inv ack);
}

ghost fn share (#a:Type0) (#inv:a -> slprop) (#p:perm) (c:chan a)
  requires chan_live c #p inv
  ensures  chan_live c #(p /. 2.0R) inv ** chan_live c #(p /. 2.0R) inv
{
  unfold (chan_live c #p inv);
  share_gen #a #inv #emp #p c;
  fold (chan_live c #(p /. 2.0R) inv);
  fold (chan_live c #(p /. 2.0R) inv);
}

[@@allow_ambiguous]
ghost fn gather (#a:Type0) (#inv:a -> slprop) (#p1 #p2:perm) (c:chan a)
  requires chan_live c #p1 inv ** chan_live c #p2 inv
  ensures  chan_live c #(p1 +. p2) inv
{
  unfold (chan_live c #p1 inv);
  unfold (chan_live c #p2 inv);
  gather_gen #a #inv #emp #p1 #p2 c;
  fold (chan_live c #(p1 +. p2) inv);
}

ghost fn share_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p:perm) (c:chan a)
  requires sync_chan_live c #p inv ack
  ensures  sync_chan_live c #(p /. 2.0R) inv ack ** sync_chan_live c #(p /. 2.0R) inv ack
{
  unfold (sync_chan_live c #p inv ack);
  share_gen #a #inv #ack #p c;
  fold (sync_chan_live c #(p /. 2.0R) inv ack);
  fold (sync_chan_live c #(p /. 2.0R) inv ack);
}

[@@allow_ambiguous]
ghost fn gather_sync (#a:Type0) (#inv:a -> slprop) (#ack:slprop) (#p1 #p2:perm) (c:chan a)
  requires sync_chan_live c #p1 inv ack ** sync_chan_live c #p2 inv ack
  ensures  sync_chan_live c #(p1 +. p2) inv ack
{
  unfold (sync_chan_live c #p1 inv ack);
  unfold (sync_chan_live c #p2 inv ack);
  gather_gen #a #inv #ack #p1 #p2 c;
  fold (sync_chan_live c #(p1 +. p2) inv ack);
}

ghost fn share_open (#a:Type0) (#q:perm) (c:chan a)
  requires chan_open c #q
  ensures  chan_open c #(q /. 2.0R) ** chan_open c #(q /. 2.0R)
{
  unfold (chan_open c #q);
  rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (None, Some q))
       as (GPR.pts_to #chan_state #cs_pcm c.tok (op cs_pcm (None, Some (q /. 2.0R)) (None, Some (q /. 2.0R))));
  GPR.share c.tok (None, Some (q /. 2.0R)) (None, Some (q /. 2.0R));
  fold (chan_open c #(q /. 2.0R));
  fold (chan_open c #(q /. 2.0R));
}

[@@allow_ambiguous]
ghost fn gather_open (#a:Type0) (#q1 #q2:perm) (c:chan a)
  requires chan_open c #q1 ** chan_open c #q2
  ensures  chan_open c #(q1 +. q2)
{
  unfold (chan_open c #q1);
  unfold (chan_open c #q2);
  let _ = GPR.gather c.tok (None, Some q1) (None, Some q2);
  assert (pure (q1 +. q2 <=. 1.0R));
  rewrite (GPR.pts_to #chan_state #cs_pcm c.tok (op cs_pcm (None, Some q1) (None, Some q2)))
       as (GPR.pts_to #chan_state #cs_pcm c.tok (None, Some (q1 +. q2)));
  fold (chan_open c #(q1 +. q2));
}
