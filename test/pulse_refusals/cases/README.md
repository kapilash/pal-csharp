# The obligations, and a program that fails each of them

Every case here is C# that `palcs` translates without complaint and F* then refuses. The
suite is indexed by *obligation kind* — by what the translation asks the prover to
establish — rather than by C# feature, because a suite grouped by feature tends to exercise
the same two obligations from a dozen angles and still leave whole rules untested. Grouped
this way the table below is an inventory: it says which obligations the scheme generates,
and every row is a program that makes exactly that one fail.

Two kinds of case live here and they are worth telling apart.

Most are **the obligation working**: the frontend deliberately declines to rule on these,
because a rule about what a separation logic can prove belongs in the separation logic. §0
rule 3 says the emitter never invents a proof step; these are the same rule pointed the
other way, and they are the evidence that the checker does its half.

Four are **counter-tests**: the exact program that verified before a soundness bug was
fixed. They are marked below, and they are the reason a fix cannot silently regress —
each one is a false theorem that `palcs` once proved.

## Safety obligations, from expressions

| Case | The obligation |
|---|---|
| `IndexInBounds` | An array index is below the length. |
| `SumOverflows` | A machine-integer sum is representable at its width. |
| `DivisorNonZero` | A divisor is non-zero, and the quotient representable. |
| `FloorDivContract` † | A specification's `/` is C#'s truncating division, not F*'s floor. |
| `BitAndContract` † | A specification's `&` is bitwise-and, not addition. |
| `BitNotContract` † | A specification's `~` is complement, not the operand unchanged. |

## Contract obligations

| Case | The obligation |
|---|---|
| `PostconditionFalse` | The body computes what the postcondition claims. |
| `PreservesViolated` | An argument a method claims to leave alone is left alone. |
| `CalleePrecondition` | A call site establishes the callee's precondition. |
| `StepCountedTwice` † | An l-value with a side effect is evaluated once, not twice. |
| `BranchMissesPostcondition` | The postcondition holds on *every* path, not on one. |
| `MissingLemma` | A recursive specification is not unfolded at a symbolic index; the step has to be supplied, and this is what happens when it is not. |
| `ImplementsOverclaims` | An `[Implements]` binder's contract is proved of the model it names; one that claims more is refused. |
| `LemmaNotProved` | A `[Lemma]` is proved, not declared. The most load-bearing case here: were lemma bodies admitted rather than checked, nothing else in this directory would mean anything. |

## Loop obligations

All three parts of the loop rule, separately — a suite that tests only preservation tests
a third of it.

| Case | The obligation |
|---|---|
| `InvariantNotEstablished` | The invariant holds on entry. |
| `InvariantNotPreserved` | The body restores the invariant. |
| `InvariantTooWeak` | Invariant and negated guard together give the postcondition. |
| `LoopContentsChanged` | Type-derived array-length preservation does not preserve overwritten elements. |
| `MeasureNotDecreasing` | The `[Decreases]` measure falls on every iteration. |

## Ownership and permissions

| Case | The obligation |
|---|---|
| `AliasedArrays` | Two array parameters are separate; a caller cannot pass one twice. |
| `AliasedObjects` | The same, for objects. |
| `FracMutates` | A write needs full ownership, which `[Frac]` does not grant. |
| `ConsumeSharedArray` | A constructor taking full array ownership cannot consume a fractional observation. |
| `FracOwnerArrayWrite` | Lending one array fractionally does not make a method that lends an owned array to a full-ownership parameter callable on a fractional receiver. |
| `WriteAfterShare` | A full-ownership call after sharing without gathering is refused at that call, not the preceding share. |
| `WriteAfterSharedRead` | The same refusal after a discarded fractional read is located at the write, not the discarded read or a later statement. |
| `BorrowNotReturned` | A span's borrow is given back before the parent is spoken about again. |
| `JaggedHoleAtExit` | A row moved out of a jagged array's slot is put back before the method returns (R35.3). |
| `JaggedUseAfterPut` | A row written into a slot belongs to the jagged array, not to the writer (R35.5). |
| `JaggedRowMaybeNull` | Reading through a row owes that the row is not null (R35.4). |
| `JaggedTakeTwice` | One slot's row moves out once; a second move finds the slot empty (R35.7). |
| `JaggedFieldHole` | An object that owns a jagged field fills every slot it emptied before it is given back: a free list that forgets to null the slot it handed out (R35.8). |
| `SharedWriteUnlocked` | A guarded field of a shared object is written only between `Wait()` and `Release()` (R34.7). |
| `SharedReleaseBroken` | `Release()` re-establishes the class's `[Invariant]` for the next thread (R34.7). |
| `SharedReleaseUnheld` | `Release()` follows this thread's own `Wait()` (R34.7). |
| `SharedArrayUnlocked` | A guarded array's contents are written only between `Wait()` and `Release()`; its reference is readable anywhere (R34.5). |
| `SharedPoolHole` | A row moved out of a lock-owned jagged array leaves a hole that must be filled before `Release()` (R34.5, R35.8). |
| `SharedFrozenBroken` | An invariant over readonly fields alone is the constructor's obligation, at the handle's fold (R34.5, R34.8). |
| `MailboxPostAfterComplete` | `Complete()` spends the whole right to post: no `Post` follows it (R36.6). |
| `MailboxCompleteWhileLent` | A mailbox is completed only once every thread given its writer has been joined (R36.6). |
| `MailboxUseAfterPost` | An array message belongs to its receiver once posted (R36.4). |
| `MailboxObjectAfterPost` | An owned object message belongs to its receiver once posted (R36.4). |
| `MailboxTagUseAfterPost` | An owned message a tag posted is the receiver's in the arm where the post succeeded (R36.9). |
| `MailboxAwaitTwice` | An answer is awaited once (R36.10). |
| `ThreadRace` | An array a thread owns is not used between `Start()` and `Join()` (R34.10). |
| `ThreadNotJoined` | What a thread was given is not handed back by a method that never joins it (R34.10). |

## Objects and inheritance

| Case | The obligation |
|---|---|
| `ConstructorInvariant` | The constructor establishes the class invariant. |
| `ClassInvariantBroken` | Every method restores it by the time it returns. |
| `FracSlotOverride` | An override honours the contract in the vtable slot. |
| `UpcastParameter` | An upcast carries the sub-object's invariant to the base. |
| `ListModelWrong` | The §10 inductive model refuses a false claim too. |
| `GenericModelWrong` | So does §15's, at the class's type binders. |

† Counter-test: this program verified before the bug named in `SOUNDNESS_FINDINGS.md` was
fixed.

## Writing a case

Two lines are load-bearing.

`// EXPECT-PULSE: <text>` on the first line names what must appear in the *mapped* message
— the one a user is shown, after `palcs report` has put F*'s complaint back against the C#.
Naming the failed property rather than merely asserting that something failed is what stops
a case from passing for the wrong reason, which is the failure mode a negative suite is
prone to: the program is *meant* to be broken, so any error at all looks like success.

`// MARKER` sits on the line *above* the offending construct, so the C# below it stays
exactly what a reader would write, and so the assertion moves when the file is edited. Note
where the marker goes for a postcondition: an obligation discharged at a method's implicit
exit is reported at the *method*, because the statement that happens to be last is very
often innocent — `BorrowNotReturned` writes through a span and it is the method, not the
write, that then cannot speak about the array. An explicit `return` keeps its own location.

Iterate on one case with `run.sh <CaseName>`; the whole suite is `run.sh`, which runs cases
in parallel (`PAL_JOBS`, default 16).

The quickest way to get the expectation right is to write the case with a placeholder, run
it, and read what the harness prints when the expectation does not match: it dumps the
mapped message, which is the text to choose from. Prefer a fragment naming the property or
the resource; avoid the generated `__v<name>_<n>` counters, whose numbering is not a stable
interface.
