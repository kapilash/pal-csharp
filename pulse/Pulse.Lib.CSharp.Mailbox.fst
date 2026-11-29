module Pulse.Lib.CSharp.Mailbox
#lang-pulse

/// The C# view of a mailbox (doc/translation.md §36): `MailboxWriter<T>`, `MailboxReader<T>`
/// and `MailboxTag<T>` are endpoints of one `Pulse.Lib.Conc.Chan`. The writer holds the
/// right to post (`chan_open`), the reader only the handle (`chan_live`), so a receiver
/// never holds part of what `complete` has to collect. A tag is some share of the handle
/// and nothing else: it posts with `send_ok`, which is told when the mailbox is complete, so
/// it is freely copied and never collected (R36.9). Nothing here is assumed.

open Pulse
module C = Pulse.Lib.Conc.Chan
module A = Pulse.Lib.CSharp.Array
module I32 = FStar.Int32
module Seq = FStar.Seq
module T = FStar.Tactics

let mailbox (t: Type0) = C.chan t

/// The right to post, at `q`: some share of the handle, and `q` of the right to send. The
/// handle's share is unnamed so that a writer can give part of it to a tag (`tag_of`).
let writer (#t: Type0) ([@@@mkey] w: mailbox t) (#[T.exact (`1.0R)] q: perm) (inv: t -> slprop) : slprop =
  exists* (p: perm). C.chan_live w #p inv ** C.chan_open w #q ** pure (C.capacity w > 0)

/// R36.9. A tag: some share of the handle, of a buffered mailbox. Duplicable, never collected.
let tag (#t: Type0) ([@@@mkey] g: mailbox t) (inv: t -> slprop) : slprop =
  exists* (p: perm). C.chan_live g #p inv ** pure (C.capacity g > 0)

/// The right to receive, at `p`.
let reader (#t: Type0) ([@@@mkey] r: mailbox t) (#[T.exact (`1.0R)] p: perm) (inv: t -> slprop) : slprop =
  C.chan_live r #p inv

fn create (#t: Type0) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |} (cap: I32.t)
  requires pure (I32.v cap >= 1)
  returns  c: mailbox t
  ensures  writer c #1.0R inv ** reader c #(1.0R /. 2.0R) inv
{
  let c = C.new_chan inv (I32.v cap);
  C.share c;
  fold (writer c #1.0R inv);
  fold (reader c #(1.0R /. 2.0R) inv);
  c
}

divergent
fn post (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t) (x: t)
  preserves writer w #q inv
  requires  inv x
{
  unfold (writer w #q inv);
  C.send w x;
  fold (writer w #q inv);
}

divergent
fn receive (#t: Type0) (#inv: t -> slprop) {| (x: t -> is_send (inv x)) |} (#p: perm) (r: mailbox t) (def: t)
  preserves reader r #p inv
  returns   res: (t & bool)
  ensures   (if snd res then inv (fst res) else emp)
{
  unfold (reader r #p inv);
  let res = C.recv_ok #_ #inv r def;
  fold (reader r #p inv);
  res
}

/// Completing takes the whole right to post: no post can follow, and none is lent out.
divergent
fn complete (#t: Type0) (#inv: t -> slprop) (w: mailbox t)
  requires writer w #1.0R inv
{
  unfold (writer w #1.0R inv);
  C.close w;
  with p. assert (C.chan_live w #p inv);
  drop_ (C.chan_live w #p inv);
}

ghost fn share_writer (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t)
  requires writer w #q inv
  ensures  writer w #(q /. 2.0R) inv ** writer w #(q /. 2.0R) inv
{
  unfold (writer w #q inv);
  C.share w;
  C.share_open w;
  fold (writer w #(q /. 2.0R) inv);
  fold (writer w #(q /. 2.0R) inv);
}

[@@allow_ambiguous]
ghost fn gather_writer (#t: Type0) (#inv: t -> slprop) (#q1 #q2: perm) (w: mailbox t)
  requires writer w #q1 inv ** writer w #q2 inv
  ensures  writer w #(q1 +. q2) inv
{
  unfold (writer w #q1 inv);
  unfold (writer w #q2 inv);
  C.gather w;
  C.gather_open w;
  fold (writer w #(q1 +. q2) inv);
}

ghost fn share_reader (#t: Type0) (#inv: t -> slprop) (#p: perm) (r: mailbox t)
  requires reader r #p inv
  ensures  reader r #(p /. 2.0R) inv ** reader r #(p /. 2.0R) inv
{
  unfold (reader r #p inv);
  C.share r;
  fold (reader r #(p /. 2.0R) inv);
  fold (reader r #(p /. 2.0R) inv);
}

[@@allow_ambiguous]
ghost fn gather_reader (#t: Type0) (#inv: t -> slprop) (#p1 #p2: perm) (r: mailbox t)
  requires reader r #p1 inv ** reader r #p2 inv
  ensures  reader r #(p1 +. p2) inv
{
  unfold (reader r #p1 inv);
  unfold (reader r #p2 inv);
  C.gather r;
  fold (reader r #(p1 +. p2) inv);
}

/// An endpoint no longer used is dropped at whatever share is held (a C# reference going
/// out of scope). Dropping a writer gives up its right to post, so the mailbox can then
/// never be completed: its receiver waits forever, which partial correctness allows.
ghost fn drop_reader (#t: Type0) (#inv: t -> slprop) (#p: perm) (r: mailbox t)
  requires reader r #p inv
{
  drop_ (reader r #p inv)
}

ghost fn drop_writer (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t)
  requires writer w #q inv
{
  drop_ (writer w #q inv)
}

(* ---- R36.9. Tags ---- *)

/// `var tag = writer.Tag();`: the tag is the same mailbox, holding part of the writer's handle.
fn tag_of (#t: Type0) (#inv: t -> slprop) (#q: perm) (w: mailbox t)
  preserves writer w #q inv
  returns   g: mailbox t
  ensures   tag g inv ** pure (g == w)
{
  unfold (writer w #q inv);
  C.share w;
  fold (writer w #q inv);
  fold (tag w inv);
  w
}

ghost
fn tag_dup (#t: Type0) (g: mailbox t) (inv: t -> slprop) ()
  : duplicable_f (tag g inv) =
{
  unfold (tag g inv);
  C.share g;
  fold (tag g inv);
  fold (tag g inv);
}

instance duplicable_tag (#t: Type0) (g: mailbox t) (inv: t -> slprop) : duplicable (tag g inv) =
  { dup_f = tag_dup g inv }

instance is_send_tag (#t: Type0) (g: mailbox t) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |}
  : is_send (tag g inv) = FStar.Tactics.Typeclasses.solve

/// `tag.Post(x)`: true when posted; false once the mailbox is complete, and then the message
/// is the poster's again.
divergent
fn post_tag (#t: Type0) (#inv: t -> slprop) (g: mailbox t) (x: t)
  preserves tag g inv
  requires  inv x
  returns   ok: bool
  ensures   (if ok then emp else inv x)
{
  unfold (tag g inv);
  let ok = C.send_ok g x;
  fold (tag g inv);
  ok
}

/// A message `post_tag` handed back is dropped: C# has no way to name it again (R36.9).
ghost fn unsent (#t: Type0) (#inv: t -> slprop) (ok: bool) (x: t)
  requires (if ok then emp else inv x)
{
  drop_ (if ok then emp else inv x)
}

ghost fn drop_tag (#t: Type0) (#inv: t -> slprop) (g: mailbox t)
  requires tag g inv
{
  drop_ (tag g inv)
}

instance is_send_writer (#t: Type0) (w: mailbox t) (#q: perm) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |}
  : is_send (writer w #q inv) = FStar.Tactics.Typeclasses.solve

instance is_send_reader (#t: Type0) (r: mailbox t) (#p: perm) (inv: t -> slprop) {| (x: t -> is_send (inv x)) |}
  : is_send (reader r #p inv) = FStar.Tactics.Typeclasses.solve

(* Message predicates, chosen by the emitter from the C# message type. *)

/// A value message (`int`, a struct of values): carries nothing.
let msg_value (#t: Type0) (x: t) : slprop = emp
instance is_send_msg_value (#t: Type0) (x: t) : is_send (msg_value x) = FStar.Tactics.Typeclasses.solve

/// An array message: the array itself, owned outright (`iso`); the sender gives it up.
let msg_array (#t: Type0) (a: A.array t) : slprop = exists* (s: Seq.seq t). A.pts_to a s
instance is_send_msg_array (#t: Type0) (a: A.array t) : is_send (msg_array a) = FStar.Tactics.Typeclasses.solve

(* ---- R36.10. Request/reply: `Ask<TReq, TResp>`, `Answer<T>` ---- *)

/// A request and the channel its one reply goes back on. The reply channel has capacity 1:
/// the server sends once and closes it, the client receives once.
noeq type ask (a: Type0) (b: Type0) = { req: a; rep: C.chan b }

/// The server's right to answer: the whole right to send on the reply channel, and half
/// its handle. `reply` spends it; nothing else can, so a server that never drops one has
/// answered every request it received (the translator refuses the drop, R36.10).
let reply_right (#b: Type0) ([@@@mkey] r: C.chan b) : slprop =
  C.chan_live r #(1.0R /. 2.0R) msg_value ** C.chan_open r #1.0R ** pure (C.capacity r == 1)

/// The client's half: what `await` receives through, once.
let answer (#b: Type0) ([@@@mkey] r: C.chan b) : slprop =
  C.chan_live r #(1.0R /. 2.0R) msg_value

/// An `Ask` message carries its reply right to the server.
let msg_ask (#a #b: Type0) (x: ask a b) : slprop = reply_right x.rep

instance is_send_msg_ask (#a #b: Type0) (x: ask a b) : is_send (msg_ask x) =
  FStar.Tactics.Typeclasses.solve

instance is_send_answer (#b: Type0) (r: C.chan b) : is_send (answer r) =
  FStar.Tactics.Typeclasses.solve

/// `outbox.Ask(x)`: a fresh reply channel, the request posted with its reply right, and
/// the answer kept. A writer's post cannot fail, so the request is always delivered.
divergent
fn ask_post (#a #b: Type0) (#q: perm) (w: mailbox (ask a b)) (x: a)
  preserves writer w #q msg_ask
  returns   r: C.chan b
  ensures   answer r
{
  let r = C.new_chan #b msg_value 1;
  C.share r;
  fold (reply_right r);
  let m : ask a b = { req = x; rep = r };
  rewrite (reply_right r) as (reply_right m.rep);
  fold (msg_ask m);
  post w m;
  fold (answer r);
  r
}

/// `answer.Await()`: the reply, once. `def` stands for a reply the channel never carried,
/// which a server that answers every request (R36.10) never leaves it to.
divergent
fn await (#b: Type0) (r: C.chan b) (def: b)
  requires answer r
  returns  v: b
{
  unfold (answer r);
  let res = C.recv_ok #_ #msg_value r def;
  drop_ (if snd res then msg_value (fst res) else emp);
  drop_ (C.chan_live r #(1.0R /. 2.0R) msg_value);
  fst res
}

/// `ask.Reply(v)`: the one reply, then the channel closed. Spends the reply right.
divergent
fn reply (#a #b: Type0) (x: ask a b) (v: b)
  requires msg_ask x
{
  unfold (msg_ask x);
  unfold (reply_right x.rep);
  fold (msg_value v);
  C.send x.rep v;
  C.close x.rep;
  drop_ (C.chan_live x.rep #(1.0R /. 2.0R) msg_value);
}

/// What a receive of an `Ask` returns once the mailbox is complete. No code reads it (the
/// loop breaks); it is a real value only because `receive` needs one of the message type.
fn no_ask (#a #b: Type0) (x: a)
  requires emp
  returns  m: ask a b
{
  let r = C.new_chan #b msg_value 1;
  drop_ (C.chan_live r #1.0R msg_value);
  drop_ (C.chan_open r #1.0R);
  let m : ask a b = { req = x; rep = r };
  m
}

ghost fn drop_answer (#b: Type0) (r: C.chan b)
  requires answer r
{
  drop_ (answer r)
}
