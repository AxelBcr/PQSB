# The gate, formalized

A Lean 4 development of the statements S1 to S11 of
`multisig/research/gate-proof-brief.md`, written 27 November 2026 from
that brief and from `multisig/research/gate-argument.md`.

**State.** S1 to S11 are proved. `lake build` passes with no `sorry` and
no added axiom: every theorem rests on `propext`, `Classical.choice` and
`Quot.sound` only, the three axioms of Lean's own library. Five
statements of the brief were changed to make them true or provable, and
four of the later task after the first review. They are listed in the
section "What had to change". The definitions had one second
reading, by a session of the same model that had not seen the author's
reasoning. No person has reviewed them.

What the proof covers is the count: which signatures exist, and for how
many digests. Since 27 November 2026 it also covers the step from a
count to a chance, the owner's side conditions, a table of openings, a
lock of several gates, and a model of the gate's script. A1 is then one
definition: the digests are a uniform draw. Whether real digests behave
so, and A2, stay assumptions. Of A3, the opcodes are a model with a
theorem, compared with Bitcoin Core on 3,000 witnesses. How bytes parse
and the digest of BIP 143 stay parameters of that model.

Later on 27 November 2026, after the first review
(`multisig/research/gate-review-1.md`), four files were added on top of
the algebra, which is unchanged: the gate lock as `gate_lock.py` emits
it, as bytes, with soundness from any witness stack (`Emit.lean`); the
shown opening without a unique preimage, three cases for each gate
after a spend, and the count of what a spend leaves hidden
(`Shown.lean`); the signing preimage of BIP 143 as bytes and what each
type covers (`Preimage.lean`); and the bound for repeated tries
(`Tries.lean`). The sections "The script as emitted", "The shown
opening and the hidden ones", "The signing preimage" and "Repeated
tries" say what each theorem states and what it assumes. What is still
assumed after them: that the digests of new preimages are a uniform
draw (M1), that `HASH160` has no preimage or second preimage to be
found (A2), and that Bitcoin parses bytes and runs the opcodes as the
model does (A3).

On 29 November 2026 ten more files were added for the gate lock with
secret choices of its digests and schedules of limits
(`multisig/research/gate-private-choices.md` §4c): the owner's chance
with several digests, a script model with `OP_IF` as an instruction and
separators inside its branches, the cases for a party with one spend,
and two statements of research. The section "The gate lock with secret
choices and schedules" has them. Nothing that was there was changed.

Later the same day: the lock with one pool of commitments for all
gates, the pool in two banks, and a reader's form of it with a first
number of 21 bytes and neighbouring gates that share a digest. The
sections "The third round", "The pool in two banks" and "The short
first number and the chain" have them.

On 1 December 2026: the P2WSH lock of `qsb2/p2wsh.py` without a clamp,
in the builder's own layout, its eight levels as bytes that the kernel
checks, and a fifth contract with Bitcoin Core, that a key has 33 or 65
bytes. The section "The P2WSH lock without a clamp" has them.

On 3 December 2026: the P2WSH lock of `qsb2/p2wsh_pins.py` with pins, its
two levels as bytes that the kernel checks, what a party with one spend
can show, the count of arrangements, the chance with that count, and a
sixth contract with Bitcoin Core, that `OP_HASH160` is `OP_RIPEMD160`
after `OP_SHA256`. The section "The P2WSH lock with pins" has them.

On 7 December 2026: the lock with pins as `qsb2/p2wsh_pins.py` builds it
at 36660a8, its six levels of eight positions and the paper's third
SegWit profile as bytes that the kernel checks, the two mainnet spends
against the model, and the second part of the bound in the form that
the quoted figures use, which closes the gap at level 88. Also the
candidate with tags over groups (`research/tagfirst/`): its script from
any witness, its walk and count of arrangements, what a party with one
spend can show, the bound, and its two layouts as bytes; and two lemmas
for search hints. The sections "The lock with pins at 36660a8", "The
second part in the quoted form", "Tags over groups, checked first,
interleaved" and "Search hints" have them, and "The paper's SegWit
statements" maps the paper's statements to theorems.

## Layout

| Path | What it is |
|---|---|
| `lean/GateProof/Basic.lean` | The setting, `Verify`, the four checks, and S1 |
| `lean/GateProof/Opening.lean` | S2, S3, S4 |
| `lean/GateProof/Cases.lean` | S5, S6, S7, S8 |
| `lean/GateProof/Length.lean` | The encoding length, S9, S10 |
| `lean/GateProof/Count.lean` | S11 |
| `lean/GateProof/Curve.lean` | Points against scalars, `r0 >= p - n`, and S11 for the script's byte limit |
| `lean/GateProof/Model.lean` | A first number for which all hypotheses hold, so the theorems are not empty |
| `lean/GateProof/Strict.lean` | The four checks with keys that are points, and when the owner's spend passes them |
| `lean/GateProof/Chance.lean` | A1 as a uniform draw, and the chance that a transaction passes a gate, with one digest `X` and with two |
| `lean/GateProof/Lock.lean` | A table of openings, and several gates: the owner's chance and the chance with one opening a gate |
| `lean/GateProof/Script.lean` | The opcodes of a gate as a stack machine, and that the script accepts exactly what the algebra assumes |
| `lean/GateProof/Pick.lean` | The table pick of `gate_lock.py` for one bank: the opening shown is the one at the index |
| `lean/GateProof/Tight.lean` | The gate lock in its current form, several gates in one script: it accepts exactly what the model assumes |
| `lean/GateProof/Emit.lean` | The gate lock as `gate_lock.py` emits it, as bytes, with banks behind `OP_IF`, a limit for each gate and padding: where each separator's script code starts, and soundness from any witness stack |
| `lean/GateProof/Shown.lean` | The same in script bytes; the shown opening as a choice of two with no unique preimage; three cases for each gate after a spend; the count of what a spend leaves hidden |
| `lean/GateProof/Preimage.lean` | The signing preimage of BIP 143 as bytes, when two are equal, and what the types `ALL`, `SINGLE` and `NONE` cover |
| `lean/GateProof/Tries.lean` | The bound of a gate and of a lock with the digests of the other types given, and the sum over `q` tries |
| `lean/GateProof/Secp.lean` | The sizes of secp256k1's two primes: a first number of 30 bytes meets the hypotheses on `r0` |
| `lean/GateProof/Pratt.lean` | A primality certificate that Lean's kernel checks |
| `lean/GateProof/SecpPrime.lean` | The group order of secp256k1 is prime, and S11 at that order |
| `lean/GateProof/Draws.lean`, `Choices.lean`, `Fold.lean`, `XScript.lean`, `XGate.lean`, `XLock.lean`, `XCases.lean`, `Schedule.lean`, `Pool.lean`, `Exact.lean` | The gate lock with secret choices and schedules: see the section of that name |
| `lean/GateProof/Width.lean`, `Chain.lean`, `ChainScript.lean`, `ChainTen.lean` | The short first number and the chain (`gate-private-choices.md` §4k): the lengths for a first number of any byte length, the bound for a chain of `g` gates that share digests, its script, the lock without banks, and the ten gates of the chain as bytes that the kernel checks. See "The short first number and the chain" |
| `lean/GateProof/NoClamp.lean`, `ChainNoClamp64.lean` to `ChainNoClamp92.lean` | The P2WSH lock of `qsb2/p2wsh.py` without a clamp, in its own layout, from any witness, and its eight levels as bytes that the kernel checks. See "The P2WSH lock without a clamp" |
| `lean/GateProof/Pins.lean`, `PinsBytes.lean`, `PinsCount.lean`, `PinsCases.lean`, `PinsChance.lean`, `PinLevel80.lean`, `PinLevel88.lean` | The P2WSH lock of `qsb2/p2wsh_pins.py` with pins: its script from any witness, as bytes, a party with one spend, the count of arrangements, the chance. See "The P2WSH lock with pins" |
| `lean/GateProof/PinLevel64.lean`, `PinLevel72.lean`, `PinLevel77.lean`, `PinLevel79.lean`, `PinLevel85.lean`, `PinLevel87.lean`, `PinLevel93.lean`, `PinLevel95.lean`, `PinLevel91.lean` | The other levels of the PQSB repository's builder and of `p2wsh_pins.LEVELS` at 36660a8, and the paper's third SegWit profile, as bytes that the kernel checks. See "The lock with pins at 36660a8" |
| `lean/GateProof/ChainFirst.lean` | The second part of the bound in the quoted form, for a chain, the lock's gates, pins and `q` tries. See "The second part in the quoted form" |
| `lean/GateProof/TagFirst.lean`, `TagFirstBytes.lean`, `TagFirstCases.lean`, `TagFirstChance.lean`, `TagLevel8.lean`, `TagLevel9.lean` | The candidate with tags over groups of `research/tagfirst/`: its script from any witness, as bytes, the walk and the count of arrangements, a party with one spend, the chance, and its two layouts as bytes. See "Tags over groups, checked first, interleaved" |
| `lean/GateProof/TagFirstLevel64.lean` to `TagFirstLevel104.lean` | The thirteen locks of the levels of tags over groups (veilgets/test-pqsb-stuff, branch `tagfirst-levels`), as bytes. See "The levels of tags over groups" |
| `lean/GateProof/TagFirstNear64.lean` to `TagFirstNear93.lean` | The seven further locks nearest the shipped levels, as bytes. See "The levels of tags over groups" |
| `lean/GateProof/Hints.lean` | Search hints: the setup rule from the high parts, the search's test over a hint's range. See "Search hints" |
| `lean/GateProof/Axioms.lean` | Prints the axioms of 580 theorems during the build |
| `check/script_model_check.py` | The script model against an unmodified Bitcoin Core, on random witnesses |
| `check/EmitCheck.lean`, `check/banked_model_check.py` | The script that `Emit.lean` writes out against the one `gate_lock.py` builds, for 186 locks; then the model's verdict against Bitcoin Core on witnesses of eight of them |
| `check/review_counts.py` | The two counts of the first review, on the curve of order 67 |
| `check/XEmitCheck.lean`, `check/xlock_model_check.py` | The lock with secret choices: the script that `XLock.lean` writes out, run by the model and by Bitcoin Core |
| `check/choice_bound.py` | The proved bounds for the baseline of `gate-private-choices.md` §4c, as numbers |
| `check/choice_model_check.py` | The same model against the scripts that `gate_lock.py` builds for that form: bytes, the places of the separators, the parser of `XParse.lean`, and the verdict against Bitcoin Core |
| `check/pool_count_check.py`, `check/pool_bound.py` | The pool of openings with an order: what its count of the stack holds, on Bitcoin Core; the setup check on two secret values and the owner's bound as numbers |
| `check/pool_lock_check.py`, `check/pool_lock_bound.py` | The lock with one pool of commitments for all gates (`gate-private-choices.md` §4k): the model's script against `gate_pool.py` and `gate_pool_lock.py`, byte for byte, and against Bitcoin Core; the bound for a party with one spend and the owner's count as numbers |
| `check/pool_reader_check.py` | The pool lock with two banks: the model against the scripts and witnesses of a reader's four spends, read as data |
| `check/chain_lock_check.py`, `check/chain_bound.py`, `check/chain_instance.py` | The chain: the model's script against the five layouts that `gate_pool_lock.py` builds with a first number of 21 bytes, byte for byte, against Bitcoin Core, and against the gates of a reader's script read as data; the proved bounds and the owner's counts as numbers; and the generator of `ChainTen.lean` from a script's bytes |
| `check/noclamp_lock_check.py`, `check/noclamp_bound.py`, `check/p2wsh_levels.py` | The P2WSH lock without a clamp: the model against `p2wsh.py`'s bytes and Bitcoin Core, contract 5 on the node, and the bounds of its eight levels as numbers. `chain_instance.py --noclamp` writes its eight Lean files |
| `check/pins_lock_check.py`, `check/pins_bound.py`, `check/p2wsh_pins_levels.py` | The P2WSH lock with pins: the model against `p2wsh_pins.py`'s bytes and Bitcoin Core, the walk of claim 3 on a small lock, the variant with the tag next to the pool, contract 6 on the node, and the bounds as numbers. `chain_instance.py --pins` writes its nine Lean files |
| `check/pins_mainnet_check.py` | The two locks with pins spent on mainnet, read as data, against the model: the script, the verdict on the mined witness, the picks, and Lean's count of arrangements |
| `check/TagEmitCheck.lean`, `check/tagfirst_check.py`, `check/tagfirst_instance.py`, `check/tagfirst_bound.py`, `check/tagfirst_levels.py`, `check/tagfirst_contracts_check.py` | The candidate with tags over groups: the model against `ilock.script_of`, Lean's count of arrangements against `isolve.count_forge` and `count.cc`, the writer of its two Lean files, the bound as numbers, and contracts 7 and 8 on the node |
| `review-companion/` | Four files from the reviewer, kept as received. Not built here: see its `STATUS.md` |
| `../.github/workflows/gate-proof.yml` | Builds this on every change to it, refuses a `sorry`, an added axiom or a warning, and runs the checks |
| `check/model_check.py` | The Lean statements tried on a real curve with 67 points |
| `check/bound.py` | The bound of S11 as numbers for 65 to 68 bytes |

## Run

```sh
cd gate-proof/lean
lake exe cache get      # Mathlib, prebuilt: about 6 GB on disk
lake build              # checks every proof and prints the axioms of each theorem
python3 ../check/model_check.py     # seconds
python3 ../check/bound.py
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/script_model_check.py 3000    # about 4 min
python3 ../check/review_counts.py   # about 1 min
python3 ../check/banked_model_check.py --bytes                                  # the emitted bytes alone, about 1 min, no node
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/banked_model_check.py         # with the verdicts, about 2.5 min
python3 ../check/choice_bound.py
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/xlock_model_check.py          # the lock with secret choices, about 3.5 min
python3 ../check/choice_model_check.py --bytes                                  # the model against gate_lock.py's locks with choices: bytes and the parser, about 1 min, no node
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/choice_model_check.py         # with the verdicts, about 2 min
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/pool_count_check.py           # the pool's count of the stack, about 1 min
python3 ../check/pool_bound.py                                                  # the pool: setup check and bound, about 1 min
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/pool_lock_check.py            # the lock with one pool of commitments against gate_pool.py, gate_pool_lock.py and the node, about 2 min
python3 ../check/pool_lock_bound.py                                             # its bound for a party with one spend and the owner's count, seconds
python3 ../check/pool_reader_check.py                                           # the model against a reader's four spends of the pool with two banks, read as data: seconds
python3 ../check/chain_lock_check.py --bytes                                    # the chain: the model against gate_pool_lock.py's scripts and a reader's gates, bytes alone, about 20 s, no node
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/chain_lock_check.py           # with the verdicts, about 1 min
python3 ../check/chain_bound.py                                                 # the chain's bound for a party with one spend and the owner's counts, seconds
python3 ../check/chain_instance.py --check                                      # ChainTen.lean is what gate_pool_lock.py builds now; without --check it writes it again
# the P2WSH lock without a clamp: its builder, qsb2/p2wsh.py, from a worktree of the branch pqai-btc-main
git fetch origin pqai-btc-main && git worktree add ../../qsb2-tree 44d80c3fff0152b5ef381e70dfbad58ad4848471
export QSB2_TREE=$PWD/../../qsb2-tree
python3 ../check/noclamp_lock_check.py --bytes                                  # the model against p2wsh.py's eight levels, bytes alone, seconds, no node
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/noclamp_lock_check.py         # with the verdicts and contract 5, about 10 s
python3 ../check/noclamp_bound.py                                               # the eight levels' bounds and owner's counts, seconds
python3 ../check/chain_instance.py --noclamp --check                            # ChainNoClamp*.lean are what p2wsh.py builds; without --check it writes them
# the P2WSH lock with pins: its builder, qsb2/p2wsh_pins.py, from a worktree of the branch pqai-btc-pins
git fetch origin pqai-btc-pins && git worktree add ../../qsb2-pins-tree 36660a8b5b119dedfb377060fb1b95193166221e
export QSB2_PINS_TREE=$PWD/../../qsb2-pins-tree
python3 ../check/pins_lock_check.py --bytes                                     # the model against p2wsh_pins.py's nine layouts, bytes alone, seconds, no node
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/pins_lock_check.py            # the verdicts on five layouts, the walk, the variant and contract 6
python3 ../check/pins_bound.py                                                  # the bounds of the nine levels, seconds
python3 ../check/chain_instance.py --pins --check                               # PinLevel*.lean are what p2wsh_pins.py builds
python3 ../check/pins_mainnet_check.py                                          # the two mainnet spends against the model, about 20 s, no node
# the candidate with tags over groups: research/tagfirst, from a worktree of the branch pqai-btc-tagfirst
git fetch origin pqai-btc-tagfirst && git worktree add ../../qsb2-tagfirst-tree 33dbd7be5d9169a518f1ad716c433c0f167bfab1
export QSB2_TAGFIRST_TREE=$PWD/../../qsb2-tagfirst-tree
python3 ../check/tagfirst_check.py --bytes                                      # the model against ilock.script_of, seconds
python3 ../check/tagfirst_check.py                                              # and the arrangements against isolve.py and count.cc: long, Lean's interpreter; g++
python3 ../check/tagfirst_instance.py --check                                   # TagLevel8.lean and TagLevel9.lean are what ilock.py builds
python3 ../check/tagfirst_bound.py                                              # the bound as numbers, seconds
BITCOIN_BIN=/path/to/bitcoin/bin python3 ../check/tagfirst_contracts_check.py   # contracts 7 and 8 on the node, seconds
```

The build prints, for each of 580 theorems, the axioms it rests on. Every
line names `propext`, `Classical.choice` and `Quot.sound`, or some of
them: 188 theorems, most of them about bytes, need fewer than the
three. CI refuses any other name.

Lean 4.24.0, as in `burn-proof/lean`. Unlike that project, this one
depends on Mathlib, pinned to its tag `v4.24.0` in `lake-manifest.json`.
The reason is S9 to S11: they count finite sets of numbers modulo `n`,
and Mathlib has the integers modulo a prime as a field and the finite
sets. S1 to S8 use field reasoning only.

## The definitions

The brief's setting, with one choice made: a point is represented by its
scalar, so `q : ZMod n` stands for `q G` and `0` for the identity.

| Brief | Lean | Note |
|---|---|---|
| the group order `n`, prime | `{n : ℕ} [Fact n.Prime]` | |
| the first number | `fn : ZMod n → ZMod n` | its value at `0` is never used |
| a point and its negative have the same first number | hypothesis `∀ N, fn (-N) = fn N` | stated where used |
| the points with first number `r0` are exactly `R0` and `-R0` | `OnlyPair fn r0 k` | stated where used |
| the nonce point `N = (z/s) G + (r/s) Q` | `noncePoint Q z r s` | |
| `Verify(Q, z, (r, s))` | `Verify fn Q z r s`: `r ≠ 0`, `s ≠ 0`, `N ≠ 0`, `fn N = r` | |
| the four checks | `Checks`, and `Passes` when `T` has the type of `H` | |
| `a`, `b` | `keyScalar σ s0 k z r0 = (σ s0 k - z) / r0` | |
| `t` | `tScalar e s0 k X Y = e s0 + (Y - X) / k` | |
| the bytes of a number | `derIntLen v = Nat.size v / 8 + 1` | a definition, with the brief's fact proved from it |
| the bytes of a signature | `sigLen r s = 7 + derIntLen r + derIntLen s` | |
| `L` | `lenBound cap = 2^(8 (cap - 37) - 1) - 1` | |
| `t` or `n - t` is at most `L` | `Near L t` | |
| `λ(r)` | `lam fn r` | |

Two layers tie this to a curve, in `Curve.lean`:

* `verifyPt_iff`: verification on a module of points over `ZMod n`, for
  the key `q G`, is `Verify` on scalars.
* `FirstCoord`: the first number as a first coordinate below `p`,
  reduced modulo `n`, where two points with the same first coordinate
  are equal or opposite. From it, `FirstCoord.onlyPair` proves
  `OnlyPair` for every `r0 >= p - n`. This is the step from A4 to the
  hypothesis of S2, S5 and S11.

**Not constructed:** secp256k1's group. That its points satisfy
`FirstCoord` is taken from the curve, not proved here. That its `n` is
prime is proved (`secpN_prime`).

## The theorems and what each one uses

`k`, `r0`, `s0`, `s`, `t` "not zero" are abbreviated. Signs are
`σ = ±1`, `ρ = ±1`, `e = ±1`.

| | Theorem | Hypotheses it uses |
|---|---|---|
| S1 | `verify_iff_recover` | none |
| S2 | `opening_verify_iff`, `opening_verify_iff'` | `k`, `r0`, `s0` not zero; `OnlyPair` |
| S3 | `checks_T_iff`, `noncePoint_key` | none |
| S4 | `owner_passes` | `k`, `r0`, `s0`, `t` not zero; `fn k = r0`; `fn (-N) = fn N`. **Not** `OnlyPair` |
| S5 | `same_first_number`, `passes_same_first_number` | `n ≠ 2`; `k`, `r0`, `s0` not zero; `OnlyPair` |
| S6 | `other_first_number_unique` | `r0`, `s` not zero; `r ≠ r0`, `r ≠ -r0`. Nothing on signs, `k`, `s0` or `fn` |
| S7 | `opposite_first_number` | `n ≠ 2`; `k`, `r0`, `s0`, `s` not zero. Nothing on `fn` |
| S8 | `other_type_unique`, `other_type_unique_pair` | `s` not zero |
| S9 | `derIntLen_le_iff`, `sigLen_le_iff`, `construction_len_iff` | `r0` has 30 bytes; `cap >= 38`; `t` not zero |
| S9 | `card_passSet`, `card_nearSet` | `2L < n` |
| S9 | `passSet_disjoint` | `L < s0` and `2 s0 + 2L < n` |
| S10 | `passAll_disjoint_of_apart`, `card_table` | the same range for every opening; second numbers more than `2L` apart |
| S11 | `gate_count`, `gatePass_subset`, `card_otherPairs_le`, `card_intendedPairs` | `n ≠ 2`; `k`, `r0`, `s0` not zero; `OnlyPair`; `fn (-N) = fn N`; the range of `s0`; `W` agrees with `L` at `r0` |
| S11 | `gatePassOther_subset`, `card_otherTypeTuples_le` | `k`, `r0`, `s0` not zero; `OnlyPair` |
| S11 | `gate_transaction`, `gate_transaction_intended` | as `gate_count` |
| S11 | `gate_count_curve` | `n ≠ 2`; `k`, `s0` not zero; `FirstCoord`; `fn k = r0`; `r0 >= p - n`; `r0` has 30 bytes; `cap >= 38`; the range of `s0` |
| S11 | `card_otherType_fixed_XY_le`, `card_otherType_fixed_X'Y'_le` | `k`, `r0`, `s0` not zero; `OnlyPair` |
| | `verify_neg_s` | `fn (-N) = fn N` |
| S4 on Bitcoin | `owner_passes_strict_iff`, `gate_count_strict` | as S4, and as `gate_count` |
| chance | `gate_chance`, `gate_chance_two_digests` | as `gate_count` |
| table | `GateSetup.chance_one`, `GateSetup.chance_table` | as `gate_count` for every opening of the table; second numbers more than `2L` apart |
| lock | `lock_chance_one_opening`, `lock_chance_owner` | the same for every gate |
| script | `gateScript_accepts_iff`, `run_pickOps` | the byte limit, and for the pick the table size, below 2^31 |
| script | `TightGate.run_ops`, `lock_accepts_iff` | every table has an entry; table size and byte limit below 2^31 (`TightGate.Sized`); as many gates as sets of witness items |
| script | `gateScript_sound`, `gateScript_txPass2` | only the committed opening has its hash; a signature's bytes are as long as its strict encoding; the byte limit below 2^31 |
| script as emitted | `drop_posX`, `drop_posMid` | none |
| script as emitted | `BGate.run_sound`, `lock_sound` | every gate is `BGate.Valid`: every bank has `m` hashes, `m >= 1`, `m + 1` and the byte limit below 2^31 |
| script as emitted | `lock_sound_bytes` | the same, and `hdig`: the digest for a position is the digest of the script's bytes from there |
| openings | `gate_cases`, `gate_three_cases`, `lock_three_cases` | `Committed`: every table entry is the hash of a committed opening, each a signature with the gate's `r0` and type; `hlen`: a signature's bytes are as long as its strict encoding. For the lock also `BGate.Valid` and `hdig` |
| openings | `gateScript_sound_or_hash` | `hlen`; the byte limit below 2^31. **Not** that the hash has one preimage |
| openings | `inEvent_txPass` | the opening parses |
| openings | `cellValue_inj`, `card_cellValues`, `chance_hidden_le` | none: counts. The uniform draw is the sample space of `chance_hidden_le` |
| preimage | `varint_inj`, `serOuts_inj` | lengths below 2^32; values of 8 bytes |
| preimage | `preimage_eq_iff`, `preimage_code` | `Comparable`: the inner hash gives 32 bytes, the transactions are well formed, script codes below 2^32 bytes, amounts of 8 bytes |
| preimage | `preimage_all_outputs`, `preimage_ne_of_outputs_ne`, `preimage_all_tx` | `Comparable`; the type has base `ALL`; for the last also no `ANYONECANPAY`. The conclusion allows a collision of the inner hash |
| preimage | `preimage_single`, `preimage_single_no_output`, `preimage_none` | the base of the type |
| tries | `chance_fibre_le`, `chance_tries_le` | none beyond a finite outcome |
| tries | `mem_txPass_iff` | none |
| tries | `gate_chance_given` | as the upper bound of `gate_chance`: `n ≠ 2`; `k`, `r0`, `s0` not zero; `OnlyPair`; the range of `s0`; `W` agrees with `L` at `r0` |
| tries | `lock_chance_given`, `lock_chance_tries` | a `GateSetup` for every gate; `n ≠ 2`; the opening of each gate is in its table |
| secp256k1 | `secpN_prime` | none |
| secp256k1 | `secp_onlyPair`, `secp_lam_le_four`, `secp_gate_count` | `FirstCoord` with secp256k1's primes; `fn k = r0`; `r0` has 30 bytes; for the count also `cap >= 38` and the range of `s0` |

### What S11 says

`W` is the set of signatures within the limit. `gate_count`:

```
n · 4L  <=  #{(X, Y) : some T in W of the type of H passes with some keys}
        <=  n · 4L  +  4 · Σ over (r, s) in W with r ≠ r0 of  λ(r)^2 · wt(r)
```

with `wt(r) = n` for `r = -r0` and `1` otherwise. The first term is the
`T` of the construction. The factor 4 is the pairs of signs, `λ(r)^2`
the pairs of nonce points.

For a `T` of another type the count is over four digests, not two.
`card_otherTypeTuples_le`:

```
#{(X, Y, X', Y') : some T in W passes}  <=  n^2 · 4 · Σ over (r, s) in W of λ(r)^2
```

`gate_transaction` puts the two together. A transaction gives a pair of
digests `dig τ` for every type `τ`, and `h` is the type of `H`. If any
signature within the limit passes, of any type and with any keys, then
`dig h` is an intended pair, or it is in the set bounded by
`card_otherPairs_le`, or `(dig h, dig τ)` for some other `τ` is in the
set bounded by `card_otherTypeTuples_le`.

### From a count to a chance

`Chance.lean` states A1 as a definition. An outcome is drawn uniformly
from a finite type, and `chance E` is the share of it that the event `E`
takes. For one gate the outcome is a transaction's digests, a pair
`(X, Y)` for every signature type. `gate_chance`, with `Ty` the type of
signature types:

```
4L / n  <=  chance that a transaction passes the gate, with one opening
        <=  4L / n  +  4 Σ' λ(r)^2 wt(r) / n^2  +  (#Ty - 1) · 4 Σ λ(r)^2 / n^2
```

`Σ'` is over the signatures in `W` with `r ≠ r0`, `Σ` over all of `W`.
`check/bound.py` evaluates the two sides for secp256k1.

`gate_chance_two_digests` is the gate that lets the spender choose
between two digests `X`: at least the chance with one, at most twice its
upper bound. The better lower figure `1 - (1 - 4L/n)^2` for the `T` of
the construction is proved since 29 November 2026, for a table and any
number of digests: `owner_firsts_eq`, in the section on secret
choices.

**A spender who holds one pair of digests fixed.** A `T` whose type
covers no output keeps its digests `(X', Y')` while the outputs, and
with them `(X, Y)`, change. That is outside a uniform draw of all four.
`card_otherType_fixed_X'Y'_le` gives the same bound for it: for fixed
`(X', Y')`, at most `4 Σ λ(r)^2` pairs `(X, Y)` let such a `T` pass.
`card_otherType_fixed_XY_le` is the other way round. So the bound for
another type holds for whichever pair is held fixed.

### The lock

`Lock.lean`. A `GateSetup` is a gate with its table: the nonce and its
first number, the limit, and the second numbers of the openings, each in
range and any two more than `2L` apart.

* `GateSetup.chance_table`: with every opening of a table of `m`, a
  transaction passes the gate with chance at least `m · 4L / n` and at
  most `m` times the upper bound for one opening.
* `lock_chance_one_opening`: for someone with one opening a gate, the
  chance that a transaction passes all gates is between the product of
  `4L / n` and the product of the upper bounds.
* `lock_chance_owner`: the same for the owner, with `m · 4L / n` and
  `m` times the upper bound for each gate.

That the gates multiply is `chance_pi`: the outcome for a lock is one
draw of digests for each gate, which is what A1 says of the digests of
different places in a script. With tables of 4 x 31 openings at 68 bytes
and one digest a gate, `m · 4L / n` is 0.969 a gate, and
`gate_lock.py --spaced` measured 0.966.

**Not in the lock theorems:** the first puzzle, the ordinary signature
at the end, and the choice between two digests `X` together with a
table.

### The script

`Script.lean` is a stack machine with the seventeen opcodes that the two
forms of a gate use.
A stack item is a byte string. A separator carries the position at
which the script code starts once it has run, and `OP_CHECKSIGVERIFY`
takes the digest for that position and for the type of the signature.
The script ends well with exactly one true item, as a witness script
must.

* `gateScript_accepts_iff`: the gate of `crossed_gate.py`, opcode for
  opcode, accepts the witness `T`, `A`, `B`, `H`, slot exactly when `H`
  hashes to the stored value, `T` has at most `cap` bytes, and the four
  checks succeed: `H` under `A` and `T` under `B` for the script code
  after the slot's separator, `H` under `B` and `T` under `A` after the
  middle one.
* `gateScript_sound`, `gateScript_txPass2`: an accepting witness gives
  a signature in `shortSigs cap` and keys for which `Checks` holds. So
  the transaction is in the event `txPass2` whose chance
  `gate_chance_two_digests` bounds. This is the step from the script to
  the algebra. It uses two assumptions on the parameters, which are A2
  and one line of A3: only the committed opening has its hash, and the
  bytes of a signature are as long as its strict encoding.
* `run_pickOps`, in `Pick.lean`: the pick of one bank of `gate_lock.py`,
  for a bank of any size. With the index item on top of the opening, it
  leaves the opening exactly when its hash is the entry of the bank at
  `min(index, m - 1)`, counted from the last one pushed. So the opening
  shown is the one at the index and no other entry. This is item 6 of
  `gate-argument.md` §6, which had been tested and not argued.

* `lock_accepts_iff`, in `Tight.lean`: the gate lock in its current
  form, `GateLock(first=False, slots=False, tight=True)`, for any number
  of gates with tables of one bank. Each gate is a separator, the pick,
  the length test, the four checks in nine opcodes with a second
  separator between them, and the lock ends with
  `<fresh key> OP_CHECKSIG`. It accepts exactly when, for every gate,
  the index is a number and the opening hashes to the entry of the table
  at `min(index, m - 1)`, `T` is within the gate's limit, and the four
  checks succeed, and the last signature verifies under the fresh key
  for the script code after the last separator. Each gate may have its
  own limit.

**Parameters of the model, not proved:** how bytes parse into a
signature or a key, the hash, and the digest as a function of the
position and the type. The digest of BIP 143 is not computed.
`lock_accepts_iff` has tables of one bank and starts from a witness
that is already laid out. The choice of a bank by `OP_IF`, a start from
any stack, and the step to the counted event are in the next two
sections.

**Numbers.** The model asks of the two maps between numbers and stack
items one thing: a number below 2^31 comes back as it was
(`Env.numOf_ofNum`). That is what Bitcoin gives, which reads a number
from at most four bytes. `OP_SIZE` fails in the model on an item of
2^31 bytes or more. Bitcoin has no such item: 520 bytes is the most.
The theorems of this section and the next take the table size and the
byte limit to be below 2^31.

### The script as emitted, from any witness

`Emit.lean`. Step 1 of the first review. The lock is
`GateLock(first=False, spaced=True, slots=False, tight=True)`, with any
number of banks, a byte limit for each gate, and the optional padding of
`fit=True`.

* **The bytes.** `scriptBytes` writes the script out opcode for opcode:
  for each gate `OP_CODESEPARATOR`, the table as nested
  `OP_IF <bank> OP_ELSE <bank> OP_ENDIF` with a push of 20 bytes for
  each hash, the pick `m OP_ROLL (m-1) OP_MIN OP_ROLL (m+1) OP_PICK
  OP_HASH160 OP_EQUALVERIFY`, the drops, the length test, the two checks
  in front of the second `OP_CODESEPARATOR` and the two after it. Then
  nothing, `OP_NOP`, or a push and `OP_DROP`; then the fresh key and
  `OP_CHECKSIG`. Numbers are pushed as Bitcoin's shortest form.
* **The meaning.** `LockAccepts` runs the gates on a stack of byte
  strings and asks for exactly one true item at the end. A table takes
  one item from the stack at each branch point and goes to the first
  branch when it is true (`Bank.select`). The bank reached pushes its
  hashes. A separator sets where the script code starts: `runGates`
  gives each gate the byte offset at which it begins and computes the
  two positions from the lengths of the bytes in front.
* **`drop_posX`, `drop_posMid`**: what follows those two positions in
  the script's bytes is the rest of the gate from after its first
  separator, and from after its second, each followed by everything
  after the gate.
* **`lock_sound`**: if the lock accepts a witness stack, whatever is on
  it, then the stack is, from the top, for each gate the items that
  chose its bank and its five items index, `B`, `H`, `A`, `T`, and at
  the bottom one last item. For each gate the hash of `H` is an entry of
  the gate's table, `T` has at most the gate's limit of bytes, and the
  four checks hold at the positions of that gate's separators. The last
  item verifies under the fresh key at the position of the last
  separator.
* **`lock_sound_bytes`**, in `Shown.lean`: the same with digests of
  script code as bytes. The first two checks of a gate are for the bytes
  of the script from after its first separator to the end, the last two
  from after its second (`GateHolds`, `GatesHold`).

**Hypotheses, named.**

* `BGate.Valid`: every bank of the gate has `m` hashes, `m` is at least
  1, and `m + 1` and the byte limit are below 2^31. `GateLock` builds
  banks of one size, and a script of 10,000 bytes has no number near
  2^31.
* `hdig`: `E.digest pos τ = dig (script.drop pos) τ`. The digest that a
  check uses at a position is some function `dig` of the script's bytes
  from that position and of the type. BIP 143 has this form: the script
  code is a field of the preimage. Which function `dig` is stays open
  here.

**Not in the theorem.** The model does not decode bytes. A lock is a
list of gates, each with its tree of banks. `scriptBytes` and
`LockAccepts` are both defined from that list: the first writes
`OP_IF`, `OP_ELSE` and `OP_ENDIF` around the banks, the second gives
the tree its meaning with `Bank.select`. There is no interpreter that
reads `OP_IF` from a byte string, and so no theorem that Bitcoin's
reading of the bytes is this run. That is A3. It is compared with
Bitcoin Core on 1,566 witnesses and not proved. What the bytes are used
for in the proof is the script code: which suffix each check signs.

That the bytes are those of `gate_lock.py` is
checked for 186 locks, not proved (`check/banked_model_check.py`). The
conclusion is "the hash of `H` is an entry of the table". That it is the
entry at the index is in `lock_accepts_iff` for one bank and is not
restated here, since the count does not need it. The theorem gives
soundness only: it does not say that every witness with these
properties is accepted.

### The shown opening and the hidden ones

`Shown.lean`. Step 2 of the first review.

* **`gate_cases`**: if a gate's conditions hold for a witness, then for
  one committed opening `O` of its table either the witness shows `O`
  and is in the counted event for `O` (`InEvent`: `O` parses as
  `(r0, s0)` with the gate's type, and some signature in
  `shortSigs cap`, of some type, with some keys, passes `Checks` for
  the digests of the gate's two script codes), or the witness shows a
  byte string that differs from `O` and has its hash (`HashEvent`).
  Nothing is assumed about the hash.
* **`gateScript_sound_or_hash`**: the same choice of two for the
  earlier script with one opening. `gateScript_sound` is kept as it
  was. It is this theorem with the second case assumed away.
* **`gate_three_cases`, `lock_three_cases`**: with one opening of each
  gate named as shown before, a gate whose conditions hold is in one of
  three cases: it shows that opening and is in the counted event for
  it; it shows another committed opening and is in the counted event
  for that one; or the hash event. `lock_three_cases` starts from "the
  lock accepts this witness stack" and gives the three cases for every
  gate, for the bytes of the script that its checks sign (`GatesAll`).
* **`inEvent_txPass`**: the counted event for an opening is the event
  `txPass` of `Chance.lean`, for the digests of the gate's two script
  codes. So `gate_chance` bounds case 1, and `lock_chance_tries` below
  bounds it for a lock and repeated tries.
* **`cellValue_inj`, `card_cellValues`**: `GateLock` gives entry `i` of
  a table set apart the second number
  `2L + 1 + c (2L + 1 + S) + v`, with a cell `c` and a place `v < S`,
  `S = 2^200`. Different cells or places give different second
  numbers, so a set of cells holds `cells · S` of them.
* **`chance_hidden_le`**: when the cell and the place of a hidden
  opening are a uniform draw from a set of cells and the `S` places, a
  set of guesses holds it with chance at most the number of guesses
  over `cells · S`.

**Hypotheses, named.**

* `Committed E g opens r0 τ0`: every hash of the gate's table is the
  hash of a byte string of the list `opens`, and every byte string of
  `opens` parses as a signature with first number `r0` and type `τ0`.
  This is what the owner's setup does: the table is made of the hashes
  of the openings. It is a statement about the setup, not about the
  hash.
* `hlen`: the bytes of a signature that parses are as long as its strict
  encoding. One line of A3, as in `gateScript_sound`.

**What is assumed and not proved.** That case 2 and case 3 do not
happen: nobody has a committed opening that was not shown, and nobody
finds another byte string with a hash of the table. Both are A2, with
all entries of a table as targets. `chance_hidden_le` is the chance of
naming a hidden opening without the script. It is not a bound on
finding one with the script, where each candidate can be tested against
the hashes. `gate-argument.md` §7c, step 2, says what the count and A2
give together and does not go past it. Not proved either: that the
cells and places are a uniform draw (A5), and a union over the `m - 1`
hidden openings, which is one addition.

**Case 3 is outside every count here.** The counts are for an opening
with the committed first number `r0`. A byte string of case 3 is some
other signature `(r', s')`. If its holder knows the scalar of a point
with first number `r'`, then `owner_passes` applies to it as to an
owner, and with a first number shorter than 30 bytes the `T` of the
construction is within the limit for more transactions: for all of
them when `r'` is the publicly known first number of 21 bytes. So the
hash event costs a gate whole. Its price is the search for a preimage,
which is A2.

**Against the reviewer's companion.** `review-companion/GatePayout.lean`
came in while this was written. It was read. It does not compile
against the project as it is now: it was written before `OP_NOP` and
the limit on numbers were added to `Script.lean`. Neither side contains
the other.

* *Step 1.* Its `bankedLockSound` also starts from any stack and also
  gives the banks their meaning by a function on a tree. It says more
  about the table: the opening's hash is the entry at the index of the
  bank that the witness chose. `lock_sound` says only that it is an
  entry of the table, which is what the count needs. `lock_sound` has
  what the companion leaves out: the bytes, the places of the
  separators computed from them where the companion takes them as
  given, the padding, and the last signature.
* *Step 2a.* Its second case is "the opening shown differs from the one
  named as disclosed, and its hash is in the chosen bank". It needs no
  record of the setup. `gate_three_cases` takes that record
  (`Committed`) and splits the case in two: another committed opening,
  or a byte string that is no committed opening.
* *Step 3.* Its `payoutChange` takes the last 40 bytes of the hashed
  string as given. `Preimage.lean` defines the whole preimage and
  proves that different lists of outputs are hashed as different bytes.

The companion's file is kept as received and is not part of the build.

### The signing preimage

`Preimage.lean`. Step 3 of the first review, first part. A transaction
is the part a signature can cover: version, the outpoint and sequence
of every input, the outputs, the locktime. `H` is the double SHA-256 of
BIP 143's three inner hashes, a parameter.

* **`preimage`**: the ten fields in BIP 143's order, as bytes: version;
  the hash of all outpoints, or 32 zero bytes with `ANYONECANPAY`; the
  hash of all sequences, or zero bytes with `ANYONECANPAY` or a base
  other than `ALL`; this input's outpoint; the script code with its
  length in front as a compact size; the amount; this input's sequence;
  the hash of the outputs; the locktime; the type byte as four bytes.
  The hash of the outputs is of all outputs for base `ALL`, of the
  output at the input's index for `SINGLE` when there is one, and zero
  bytes otherwise. The base is read from the low five bits of the type
  byte: 2 is `NONE`, 3 is `SINGLE`, anything else `ALL`.
* **`preimage_eq_iff`**: two preimages are the same bytes exactly when
  their ten fields are the same. `varint_inj` is the step that makes
  this work for the script code: a compact size tells where it ends.
* **`preimage_code`**: equal preimages have equal script code and type.
* **`preimage_all_outputs`**: if a preimage of a type of base `ALL`
  equals another preimage, the two transactions have the same list of
  outputs, or `H` has a collision. `serOuts_inj` is the step: different
  lists of outputs are hashed as different bytes.
* **`preimage_ne_of_outputs_ne`**: so when the outputs differ and `H`
  has no collision, no preimage of a type of base `ALL` of one
  transaction is a preimage of the other, for any input, script code or
  type.
* **`preimage_all_tx`**: for `ALL` without `ANYONECANPAY`, equal
  preimages come from the same transaction, or `H` has a collision.
* **`preimage_single`**: for base `SINGLE` the preimage is the same for
  two lists of outputs that agree at the input's index.
  **`preimage_single_no_output`**: with no output at the index it is
  the same for every such list. **`preimage_none`**: for base `NONE` it
  does not depend on the outputs.

**Hypotheses, named.** `Comparable`: `H` returns 32 bytes; each
transaction is well formed (`Tx.WF`: version and locktime of 4 bytes,
outpoints of 36, sequences of 4, output values of 8, output scripts
below 2^32 bytes); the two script codes are below 2^32 bytes; the two
amounts have 8 bytes. `Collision H`: two different byte strings with
the same `H`. It appears in conclusions, as the second of two cases,
never as an assumption.

**Not here.** SHA-256 itself, and so the digest: the outer double
SHA-256 of the preimage and its reduction modulo `n` are not modelled.
The layout was written from BIP 143 and from the digest code of
`multisig/research/scripts/gate_rules_check.py`, which agrees with
Bitcoin Core on 67,916 cases (`gate-argument.md` §7b). The Lean
definition was not itself run against Bitcoin Core.

### Repeated tries

`Tries.lean`. Step 3 of the first review, second part.

* **`gate_chance_given`**: the two digests of the opening's type are a
  uniform draw. The digests of every other type are given, whatever
  they are. The chance that some signature within the limit passes the
  gate, of any type and with any keys (`passGiven`), is at most the
  upper bound of `gate_chance`. `mem_txPass_iff` says that `txPass` is
  this event read off a transaction's digests.
* **`lock_chance_given`**: the same for a lock, the gates independent:
  at most the product of the upper bounds, the bound of
  `lock_chance_one_opening`.
* **`chance_fibre_le`, `chance_tries_le`**: the outcome is split, for
  each try, into a part that is the try's own and a rest. A try passes
  when its part lies in a set that may depend on the rest. If every
  such set has chance at most `c`, the chance that some try passes is at
  most the number of tries times `c`.
* **`lock_chance_tries`**: there are `q` tries. Each has, for every
  gate, a pair of digests of the opening's type: a uniform draw, the
  tries and the gates independent. The digests of the other types of a
  try may be any function of the digests of all other tries. The chance
  that some try passes every gate with the openings shown is at most
  `q` times the product of the upper bounds.

**What the theorem takes as its model.** The outcome is a sequence of
`q` independent uniform draws, one for each try. That a new preimage
gives such a draw, and that a party choosing its transactions one after
the other gets a sequence of them, is M1 of `gate-argument.md` §7c with
the usual argument for a random function. Neither M1 nor that argument
is in Lean. What is in Lean beyond a plain union bound: the digests of
other types need not be new, and what a try has to hit may depend on
every other try.

**Not here.** A quantum party. Tries at a gate in case 2 or 3 of the
section above. More than one shown opening a gate.

### secp256k1

`Secp.lean` has the two primes. From their sizes alone:
`secp_onlyPair` shows that a first number of 30 bytes has exactly one
pair of points and its negative at most two, given `FirstCoord` for
these primes. So the hypotheses on `r0` of S2, S5, S7 and S11 follow
from "`r0` encodes in exactly 30 bytes". `same_first_coordinate` is the
property `x_inj` of `FirstCoord` on coordinates: on `y^2 = x^3 + 7` two
points with the same first coordinate are equal or opposite.

`SecpPrime.lean` proves that the group order `n` of secp256k1 is prime
(`secpN_prime`), by a Pratt certificate: for `n` and for nine smaller
primes that the certificate rests on, a witness and the prime factors
of the number below. Lean's kernel checks every product and every
power, so nothing rests on how the factors were found.
`secp_gate_count` is then S11 at the order of secp256k1 with no
hypothesis on `n` left.

**Not proved:** `FirstCoord` for the curve's group. It needs the group
of the curve and that it has `n` points, which is a point count. That
the field prime `p` is prime is not needed by any theorem here.

## The gate lock with secret choices and schedules

Added 29 November 2026, for the form of
`multisig/research/gate-private-choices.md` §4c: a gate whose first and
middle separators sit in branches behind hashed secrets, the length test
inside the second check, no separator at the start of the first gate,
and three schedules of limits of which a spend runs one. Parts A to E
are those of the task. Each is in files of its own, and none changes a
file that was there before. Part B3, an exact length, was added to the
note while this was written and is covered as well.

| part | files | what it is |
|---|---|---|
| A2, A3, A4 | `Draws.lean`, `Choices.lean` | the owner's chance with several digests at a gate, and at a lock |
| B1 | `Fold.lean` | the length test inside the second check |
| B3 | `XGate.lean`, `Exact.lean` | a gate that asks for an exact length |
| A1, B2, E | `XScript.lean`, `XGate.lean`, `XLock.lean`, `XCases.lean` | a script model with `OP_IF`, separators inside branches and the alt stack; the gate and the lock in it, from any witness; the cases for a party with one spend |
| C | `XLock.lean`, `XCases.lean`, `Schedule.lean` | the schedules: in the script, and as bounds |
| C2, D | `Pool.lean` | research: a pool with an order, a digest shared by two gates |
| E | `check/XEmitCheck.lean`, `check/xlock_model_check.py` | the model's script against Bitcoin Core |
| | `check/choice_bound.py` | the proved bounds as numbers for the baseline of §4c |
| second round | `XGate.lean`, `XLock.lean`, `XParse.lean`, `PoolScript.lean`, `PoolBound.lean`, `Contracts.lean` | what the list of this section left open: see "The second round" below |

All 55 new theorems of `Axioms.lean` rest on `propext`,
`Classical.choice` and `Quot.sound`, all three, and on nothing else.

**Two assumptions stay outside Lean, as expected, and three more.**

* **Digests at different places are independent uniform draws.** A
  place is a byte of the script at which the script code can start. The
  outcome of `Draws.lean` is one digest for every place. This is A1,
  and M1 of `gate-argument.md` §7c is what would give it: the script
  codes from two places are different byte strings, so their preimages
  differ (`preimage_code`).
* **No hash of a branch secret, a schedule secret or an opening is
  inverted,** and no second preimage is found. A2, now with the hashes
  of the choices and schedules among the targets.
* That Bitcoin runs the opcodes as the model does (A3). Compared with
  Bitcoin Core for four locks, not proved.
* That the bytes are the ones a builder emits. Since the second round
  the model's script is compared with `gate_lock.py`'s for 16 locks,
  byte for byte. The exact length is not an option of `gate_lock.py`
  yet; for it the layout is the one of §4d of the note.
* The setup: the branches of a choice have different secrets, and each
  schedule its own. The script shows the hashes, so anyone can check
  that they differ.

### A. Secret choices of the digests

**A1. The party that has seen one spend.** `XGate.lean`, `XLock.lean`,
`XCases.lean`.

* `xgate_sound`: if a gate runs to its end from any stack, then the
  stack held the gate's items; exactly one branch of its lead ran, and
  the witness gave an item with that branch's hash (`LeadOK`); the same
  for its middle (`MidOK`); the opening hashes to an entry of the
  table; `T` is within the limit that was read; the first two checks
  hold for the script code from the place of the lead branch that ran,
  and the last two from the place of the middle branch that ran.
* `xlock_sound`: the same for every gate of a lock that accepts a
  witness stack, with the schedule that ran.
* `xgate_cases`, `xlock_cases`: with one opening and one branch of each
  choice named as shown before, every gate is in one of three cases.
  *Case 1:* it shows that opening and runs those branches with their
  committed secrets, and some signature within the limit passes the
  four checks for the digests of the script's bytes from those
  branches' places (`InEvent`). *Case 2:* it shows another committed
  opening, or runs another branch with that branch's committed secret.
  *Case 3:* it shows a byte string that is no committed value and has
  the hash of one.
* `inEvent_passGiven`: case 1 is the event whose chance
  `gate_chance_given` bounds. So the bound of a gate, of a lock
  (`lock_chance_given`) and of repeated tries (`lock_chance_tries`) hold
  for it as they stand.

*Hypotheses.* `XGate.Valid`: every bank has `m` hashes, `m >= 1`,
`m + 1` and a constant limit below 2^31. `XSetup`: every table entry is
the hash of a committed opening with the gate's `r0` and type, and `sec`
gives, for each branch hash, a byte string with that hash: the secret
the setup made it from. `hdig`: the digest for a place is the digest of
the script's bytes from that place. `hlen`: a signature's bytes are as
long as its strict encoding.

*One statement of the task needed a change.* The task has a choice of
2, 3 or 4 branches at either separator. The lead is modelled for any
tree of branches. The middle is modelled for 2 only: `OP_2ROT` lifts
two items over the gate's four, a selector and a secret, and a choice
of more needs a third. Every script that was built has a middle choice
of 2. The counting of A3 holds for any number.

*Case 2 says "another branch", not "a secret that was not shown".* The
two are the same when the branches of a choice have different secrets.
The theorem does not assume that, and the setup has to see to it.

**A2. The owner, one choice.** `chance_firsts`, `owner_firsts_eq`. With
one second place and `a` first places, the chance that the table passes
on at least one is exactly `1 - (1 - p)^a`, where `p = m · 4L / n`
(`GateSetup.rate`). For `a = 2` this is `1 - (1 - p)^2`, the figure
that this README listed as not proved. `owner_seconds_eq` is the same
with one first place and `c` second places. The event is the one of the
construction's signature (`ChoiceGate.ownerHit`), and in it the gate
passes (`ownerHit_passes`). So it is a lower bound for the owner's
chance of passing, and exact for the construction.

**A3. The owner, both choices.** `chance_pairs_ge`, `owner_pairs_ge`:

```
a c p  -  choose(a c, 2) p^2   <=   the chance that the table passes on one of the a c pairs
                               <=   a c p                                       (owner_le)
```

Any two of the `a c` events are independent (`chance_hit_inter`): two
different pairs of places differ in a place that only one of them uses.
All of them together are not, which is why the bound stops at the
second order. `ChoiceGate.lower` is the best of this and of the two
figures of A2. For the baseline's gates at 67 bytes the second term is
0.2 to 0.5 percent of the first.

**A4. The lock.** `lock_owner_choices`: the gates multiply, so the
owner's chance is at least the product of the gates' lower figures.
`lock_choices_gap` puts it beside the bound for a party with one
opening and one pair of places at each gate, the product of the gates'
upper bounds, and states the two against each other without a
division: the party's chance times the owner's lower figure is at most
the party's bound times the owner's chance. Gates may differ in their
tables, limits and choices. The owner's bound is over the digests of
the opening's type at all places. The party's is over its two digests
of that type at each gate, whatever the other types give.

### B. The gate itself

**B1. The length test inside the second check.** `Fold.lean`.
`run_foldedX_eq`: on every stack, the order `OP_OVER 3 OP_PICK
OP_CHECKSIGVERIFY 3 OP_PICK OP_SIZE <cap> OP_LESSTHANOREQUAL OP_VERIFY
OP_OVER OP_CHECKSIGVERIFY` and the order of `Tight.lean` both fail or
both go on, to the same state. `BGate.runF_eq` and `runGatesF_eq` carry
that to a gate and to a row of gates of `Emit.lean`. The new model
follows the folded order (`foldedXOps`). *What "the same witnesses"
means:* the same for the same places of the separators. The folded
script is other bytes, so its digests are other numbers.

**B2. No separator at the start of the first gate.** `Lead.none` in
`XGate.lean`. The script code then starts where it started before the
gate. For the first gate that is byte 0, and `hdig` at place 0 is the
digest of the whole script. `XLockAccepts` starts a run there.

**B3. An exact length.** Added to the note's §4a on the day of this
work: `OP_SIZE <cap> OP_EQUALVERIFY` in place of `OP_SIZE <cap>
OP_LESSTHANOREQUAL OP_VERIFY`, and `OP_SIZE OP_FROMALTSTACK
OP_EQUALVERIFY` with a limit from the alt stack.

* *In the script.* `CapSrc.fixedEq` and `CapSrc.altEq` in `XGate.lean`.
  `folded_from_any` and `xgate_sound` say for them that `T` has exactly
  the length that was read. The test compares bytes: the number that
  `OP_SIZE` leaves against the pushed limit. That equal bytes mean
  equal numbers follows from the one thing the model asks of numbers,
  that a number below 2^31 comes back as it was.
* *A party with one spend.* Nothing changes. `exactSigs_subset`: a
  signature of exactly `cap` bytes is one of at most `cap` bytes, so
  the cases and every upper bound stand as they are.
* *The owner.* `GateSetup.card_diffsExact`: an opening passes for
  `4 (L - L')` differences where it passed for `4L`, with `L'` the
  bound for one byte less. `hitsOn_exact_passes`: for those, a
  signature of exactly the length passes the four checks
  (`exactSigs_r0` ties the bytes to the two bounds). `hitsOn_firsts_eq`,
  `hitsOn_pairs_ge`, `hitsOn_le` and `lock_hitsOn` are the owner's
  bounds of A2 to A4 for any set of differences, and so for these. The
  owner loses one part in 256 at each gate.

### C. The schedules

In the script: `XLock.lean`, `XCases.lean`. The block of schedules is a
tree of branches. A branch pushes the hash of its secret and its
limits. Then `OP_TOALTSTACK` once for each limit, and the secret test.
A gate with `CapSrc.alt` reads its limit with `OP_FROMALTSTACK`.

* `sched_from_any`: an accepted run took exactly one branch, the
  witness gave an item with that branch's hash, and the alt stack then
  holds that branch's limits, the first on top.
* `XGatesRun.altRead`: the limits that the gates read are the first
  limits of that schedule, in order.
* `sched_strict`: if every schedule has the limit `c` among its limits,
  and the lock has as many gates that read from the alt stack as a
  schedule has limits, an accepted witness has a gate whose `T` is at
  most `c` bytes, whichever schedule ran.
* `xlock_cases`: the schedule is in one of three cases: the one that
  was shown with its secret, another with its own secret, or another
  preimage. In the first, every gate in case 1 is in the counted event
  at the limit of that schedule.

As bounds: `Schedule.lean`.

* `GateSetup.atLimit`: a gate's setup at a smaller limit. One table
  serves every schedule: what is in range and apart at the larger limit
  is so at the smaller.
* `lock_schedules_gap`, second part: a party held to the schedule that
  was shown passes with chance at most the product of the gates' upper
  bounds at that schedule's limits.
* `lock_owner_schedules`, the owner with any schedule. The bound that
  is proved: if `P` is at most the product of the gates' lower figures
  for every schedule, and `Q` at least the product over the gates of
  the smaller of two schedules' `a c p`, for any two schedules, then the
  owner's chance is at least `S · P - choose(S, 2) · Q` for `S`
  schedules. `lock_owner_one_schedule`: and at least the product for
  any one schedule.

*Not proved, as asked:* the form in which each gate has a secret of its
own that loosens it.

### C2 and D. Research

**C2. A pool of openings with an order.** `Pool.lean`. No script for it
was built or modelled when this was written, so what is proved here does
not depend on one. Part D of the second round takes up the script as
built since, and the owner's sum: the hypothesis of `pool_owner_eq`
cannot be met at the sizes of the lock, and `pool_owner_ge` is the bound
that holds without it.

* `pool_one_combination`: a spend showed one opening at each of `G`
  gates, from families that increase from gate to gate. A later witness
  uses at every gate one of those openings, and its families increase.
  Then it uses at every gate the opening that was shown there. So a
  party in case 1 at every gate has one combination, and its bound is
  the product of the gates' upper bounds as before.
* `pool_owner_eq`: the owner's chance is the sum over the combinations
  that the script allows of the product over the gates, **if** at no
  gate two families can pass together. `hit_disjoint` is the condition.
* *The ratio* is that sum over the party's product. With `F` families
  of `m` and `G` gates at one limit it is `choose(F, G) (m p1)^G` over
  the product of the upper bounds, where `p1 = 4L / n`.

*What the setup has to check,* beyond what it checks today: a nonce of
its own for every family; every family's table in range and apart at
the largest limit of any gate that can use it; all hashes different;
and, for the sum to be exact, that no value of `Y - X` is accepted by
two families: the sets `k_f · D_f` do not meet. That last check is new.
Without it the sum is an upper figure and the owner's chance is lower
by the overlaps. How to make that check for sets of 2^240 values was
not worked out. The script has to enforce that the order is strict and
that each gate's opening is from the family that the witness names.
That is not modelled.

**D. A branch that takes over the second digest of the gate before.**
The model of the script covers it: a branch with no separator leaves the
script code where it was (`place`), and the comparison with Bitcoin
Core has such a lock. The bound is the question.

* `chance_chain_intended`: for the signatures of the construction the
  two gates stay independent. Proved.
* **The bound for every other signature does not follow, and in this
  model it does not hold as a product.** `chance_chain_le` is what does
  hold: with `B1` and `B2` the events that some other signature passes
  at the first and at the second gate,

  ```
  both gates pass   <=   p1 p2  +  p1 · chance(B2)  +  chance(B1) · p2  +  min(chance(B1), chance(B2))
  ```

  The last term is not a product. The reason is in the count. S6 and
  S11 count pairs `(X, Y)`: for a signature `(r, s)`, signs and nonce
  points, the two checks are two equations in two unknowns. With `X`
  given there is one unknown, and the two equations fix `s`. Whether
  that `s` is short depends on the first-number map, of which the model
  assumes nothing beyond `OnlyPair`. So the model cannot exclude that
  the other signatures of both gates sit on the same values of the
  shared digest.
* *As numbers:* at 67 bytes the other signatures are bounded by
  2^-19.7 a gate, against 2^-15 for the construction. Two gates that
  share a digest are then bounded by about 2^-19.7 together, where two
  separate gates give 2^-29.9. The proof would count the pair as ten
  bits weaker.
* *What would close it:* a bound on the other signatures that holds for
  every value of the first digest. For secp256k1 that is a statement
  about how the `s` fixed by the two equations is spread, a new
  assumption on the curve. It was not looked for.

### E. The script as emitted

`XScript.lean` is the model. A script is a tree (`Prog`): an opcode, a
separator, or `OP_IF` with two scripts inside. `Prog.bytes` writes it
out. `xrun` runs it from a given byte of the whole script: `OP_IF`
takes the top item and runs one branch; a separator that runs sets the
start of the script code to the byte after it, which `xrun` knows from
the lengths of the bytes in front. A separator in the branch that is not
taken does nothing, since that branch does not run. `tree_run` is the
general statement about nested `OP_IF`. This removes one thing that the
section "The script as emitted" lists as outside: the choice of a bank
is now made by `OP_IF` as an instruction of the model, where `Emit.lean`
had a function on a tree.

*Since the second round* `XParse.lean` reads bytes as a `Prog`
(part F below). A lock is still built as a `Prog`; the parser is how a
script given as bytes is compared with it.

**Against Bitcoin Core. [unmodified node and consensus library,
`check/xlock_model_check.py`]** `check/XEmitCheck.lean` prints, for a
lock, the bytes of `XLock.bytes` and the script as `xrun` reads it, each
separator with the place it sets. The Python script makes spends with
the owner's arithmetic and changes each in one of 20 ways. Five locks:
two gates with both choices at the second; three schedules of two
limits with first choices of 3 and 4; a lock where a branch has no
separator and takes the digest of the gate before; the three
schedules of §4c with one limit lower in each, at 67 and 68 bytes; and
the same with exact lengths and first choices of 4. 990 witnesses, 401
accepted by the node and 589 refused in the last run, and the model
agrees on every one. The split differs a little from run to run, since
the coin that is spent does; an earlier run had 392 and 598. Accepted spends run a branch of every choice, so
the node took its digests from the places the model gives. Refused,
each 20 to 50 times: another branch with the secret of the one shown,
another branch with its own secret, a wrong secret, the same for the
middle choice and for the schedule, and the changes of the earlier
checks.

**The layout. [counted]** The model's script for the baseline of §4c,
with stand-ins for the hashes, has 3,573 bytes and 201 counted
operations. With an exact length at every gate and a first choice of 4
at the second gate it has 3,594 and 201. Those are the figures of the
reader's two scripts of these layouts (§4a and §4d of the note). The
reader's bytes are not in the repository, so nothing more could be
compared.

**Not done.** Limits of 66 bytes in the comparison with
Bitcoin Core, where the owner's search in Python is too slow. The
comparison with `gate_lock.py` and a parser from bytes to a `Prog` were
on this list and are done: parts B and F of the second round. For the
exact length, the owner's bound over
the schedules is put together from `chance_schedules_ge` and the
bounds for a set of differences in `check/choice_bound.py`, not in one
Lean theorem as `lock_owner_schedules` is for a limit.

### The baseline as numbers

**[computed, `check/choice_bound.py`]** Tables of 32, 30, 30 and 45; no
choice at the first gate and choices of 3 and 2, 4 and 2, 4 and 2 at
the others; the first gate at 67 bytes and one of the schedules
(66, 67, 67), (67, 66, 67), (67, 67, 66) for the rest.

| | bound | by |
|---|---|---|
| the owner, one schedule | 2^-39.12 each | `lock_owner_choices` |
| the owner, any schedule | at least 2^-37.54: at most 200 billion tries on average | `lock_owner_schedules` |
| a party with one spend | at most 2^-67.77 | `lock_schedules_gap` |
| the two against each other | 2^30.2 | |

The note counts 198 billion tries and 2^67.8.

The later baseline, with an exact length at every gate and choices of 4
and 2 at all three later gates:

| | bound | by |
|---|---|---|
| the owner, one schedule | 2^-38.73 each | `lock_hitsOn`, `hitsOn_pairs_ge`, `GateSetup.card_diffsExact` |
| the owner, any schedule | at least 2^-37.15: at most 152 billion tries on average | `chance_schedules_ge`, `hitsOn_le` |
| a party with one spend | at most 2^-67.77, unchanged | `lock_schedules_gap`, `exactSigs_subset` |
| the two against each other | 2^30.6 | |

The note counts 151 billion tries.

### The second round

Added 29 November 2026, for the second task on this form: what the list
above left open. Parts A to G are those of that task.

| part | files | what it is |
|---|---|---|
| A | `check/choice_bound.py` | the proved figures for the reference build and two other table layouts |
| B | `XGate.lean`, `XLock.lean`, `check/choice_model_check.py` | the model in the layout of `gate_lock.py`, compared with its scripts and with Bitcoin Core |
| C | `XGate.lean`, `XCases.lean` | middle choices of 3 and 4 |
| D | `PoolScript.lean`, `PoolBound.lean`, `check/pool_count_check.py`, `check/pool_bound.py` | the pool: the script's count, and the owner when two families can pass together |
| E | `Contracts.lean` | the three contracts with Bitcoin Core, by name |
| F | `XParse.lean`, `check/XEmitCheck.lean` | a parser from bytes to the model's script |
| G | `multisig/research/gate-review-2-brief.md` | a brief for an outside reviewer of the new definitions |

The 30 new theorems of `Axioms.lean` rest on `propext`,
`Classical.choice` and `Quot.sound` and on nothing else. Two need
`propext` alone: `chosen_sublist` and `Env.numberContract`.

**A. The reference build. [computed, `check/choice_bound.py`]** The
script of 3,594 bytes and 201 operations of §4c: no choice at the first
gate, choices of 4 and 2 at the others, exact lengths, the first gate at
67 bytes and the schedules (66, 67, 67), (67, 66, 67), (67, 67, 66) for
the rest, every separator in the script.

| tables | the owner, each schedule | the owner, any schedule: at least | tries at most | a party with one spend: at most |
|---|---|---|---|---|
| 32, 30, 30, 45 (the reference build) | 2^-38.73 | 2^-37.149 | 152.4 billion | 2^-67.768 |
| 30, 39, 34, 34 | 2^-38.67 | 2^-37.087 | 146.0 billion | 2^-67.768 |
| 36, 33, 34, 34 | 2^-38.64 | 2^-37.065 | 143.7 billion | 2^-67.768 |

* *The owner's figure* is a mean: one over a proved lower bound of the
  chance that a transaction passes. By `lock_hitsOn`, `hitsOn_pairs_ge`
  and `GateSetup.card_diffsExact` for one schedule, and
  `chance_schedules_ge` with `hitsOn_le` for any. At 2.30 billion tries
  a second, the rate measured for the lock without choices
  (`gpu-run.md` §3f), that is 66, 63 and 62 seconds. For these locks the
  rate is an assumption until a GPU run measures it.
* *The second figure is a count in a model.* It bounds the chance that
  one new transaction passes, for a party without a quantum computer
  that has seen one spend and is held to the opening, the branches and
  the schedule of that spend, when every try has new digests that are a
  uniform draw. By `lock_schedules_gap` and `exactSigs_subset`. One over
  it, 2^67.8, is the mean number of tries of such a party. It is not a
  time and not the chance of winning the race to a block. It does not
  depend on the tables: such a party has one opening a gate. It does not
  cover a party that gets an opening or a secret that was not shown:
  that rests on HASH160 (cases 2 and 3 of `xlock_cases`).
* The 3,594 bytes are those of the model's script in this layout
  (`xlock_model_check.py --layout`). The reader's bytes are not in the
  repository, and `gate_lock.py` does not build the exact length yet.
  So the script itself was compared with Bitcoin Core in the model's
  own layout (the fifth lock of `xlock_model_check.py`), not with a
  build.

**B. The comparison with `gate_lock.py`. [byte for byte; unmodified
node and consensus library, `check/choice_model_check.py`]**
`gate_lock.py` lays the form out in its own way. The block of schedules
pushes a schedule's limits before its hash, fetches the secret with
`<k + 1> OP_ROLL` and tests it before the limits go to the alt stack.
The length test can stand in front of the two checks. The model has
both now: `schedProgR` with `schedR_from_any`, which says what
`sched_from_any` says, and `CapSrc.plain` with `front_from_any`, which
follows from `run_foldedX_eq`.

* *The bytes.* For each of the 16 locks of `gate_lock.choice_locks()`
  the script that `XLock.lean` writes out from the lock's shape, hashes
  and limits is `GateLock.script`, byte for byte, and every separator
  sets the place that `GateLock` records in `slot_at` and `mids_at`.
  The locks: 3a, both 3b, both 3c of four gates, 3c of five, 3d, the two
  small locks, and the twins. 1,154 to 8,086 bytes.
* *The verdict.* Five of them, which Python can search: the small lock
  3e and the twins of 3a, 3b, 3c with middle choices of 4, and 3c with
  five gates. Spends by the owner's arithmetic of `gate_rules_check.py`,
  each changed in one place, 36 kinds of change, and two kinds of spend
  that are built to fail: signatures made for another branch than the
  one shown, and a `T` over the limit of the schedule shown. 1,668
  witnesses, 554 accepted by the node and 1,114 refused, in the run
  recorded here. The model agrees on every one, and so does the
  consensus library.
* *Not included:* the exact length. `gate_lock.py` does not build it
  yet. The model's form of it, `OP_SIZE <limit> OP_EQUALVERIFY`, is the
  fifth lock of `xlock_model_check.py`. When `gate_lock.py` has the
  option, `spec` in `choice_model_check.py` has to read it: a line.
  Limits of 66 bytes are compared as bytes only, for the reason above.
  A limit from the alt stack with the length test in front is not in
  the model; `gate_lock.py` can build it and no named lock does.

**C. Middle choices of 3 and 4. [machine-checked]** `Mid.three` and
`Mid.four`, as `gate_lock.py` builds them. `OP_2ROT` lifts the two
branch items over the gate's four items, the branches run, and
`5 OP_ROLL OP_HASH160 OP_EQUALVERIFY` fetches the secret from under the
four items and tests it (`rollSecret_from_any`). In a choice of 3 the
branch behind one `OP_IF` starts with an `OP_DROP` for the second item.
`mid_from_any`, `xgate_sound`, `xgate_cases` and `xlock_cases` cover
them with their statements unchanged: the middle that ran is one of the
branches, the witness showed an item with that branch's hash, and the
last two checks hold for the script code from that branch's separator.
For the branch with the `OP_DROP` that is the byte after the drop and
the separator (`threeLeaves`). The dropped item is not constrained: any
value passes, which `gate_rules_check.py` and the comparison above both
test. The bounds needed nothing new: `ChoiceGate` takes any number of
second places.

**D. The pool with an order.** Two results, one of them a defect.

*The script as built does not enforce the number of families.
[machine-checked; unmodified node, `check/pool_count_check.py`]* §7i
of the note says that `OP_DEPTH <d> OP_EQUALVERIFY`, behind the
families' blocks, asks that exactly three families were pushed. As
written that is false. The count asks that the stack has `d` items, and
the witness sets how many items it brings. A witness with one flag less
and twelve items more has `d` items too, and its twelve items stand
where the hashes of a family would. The membership test of the first
pooled gate then reads hashes that the witness supplied, so that gate
is held to no opening of the pool.

* `poolBuilt_from_any`: if the script as built runs through its count,
  the items of the witness under the flags and `m` times the number of
  families pushed are `d` together. Nothing else follows.
* On Bitcoin Core, with the pool of nine families of 12 that fits 201
  operations: the owner's spend is accepted; the same transaction and
  signatures with the flag of the lowest family cleared and its 12
  hashes given by the witness is accepted; so is the same with all
  three flags cleared and the 36 hashes given. Nothing was forged: the
  hashes given are the pool's own. The refusals that §7i records, one
  family more and one family less with nothing else changed, hold, and
  do not cover this.
* *The corrected statement.* With the count in front of the blocks,
  `OP_DEPTH <d - 36> OP_EQUALVERIFY` after the flags have gone to the
  alt stack, the items of the witness are counted before any family is
  pushed. `poolSelect_from_any`: the witness's stack is then a flag for
  each family and exactly `d - 36` items. `pool_exact_families`: if the
  stack behind the blocks has `d` items, exactly three families were
  pushed, and they are a sublist of the script's families, so in
  increasing order (`chosen_sublist`). It costs no operation: the count
  behind the blocks is not needed. On Bitcoin Core the script with the
  count moved, 3,505 bytes and 201 operations as before, accepts the
  owner's spend and refuses both changed witnesses.
* *What is not modelled.* The membership tests, which reach to the
  bottom of the stack with depths that depend on the whole layout, and
  the pooled gates, whose checks stand in another order. So
  `pool_exact_families` takes the size of the stack behind the blocks
  as a hypothesis. In the script it follows from the rest: every later
  instruction takes a fixed number of items and one item has to be
  left. That step is not in Lean. The reason for stopping there: the
  note's own result is that the pool does not pay with this encoding,
  and the part that carries the order is the part that was wrong.

*The owner, when two families can pass together. [machine-checked;
numbers computed, `check/pool_bound.py`]* `pool_owner_eq` needs that at
no gate two families pass together. That cannot be had. A family of 12
at 67 bytes accepts about 2^245 differences of digests, two such sets
under different secret values meet in about 2^233 values, and no draw of
the tables makes them disjoint. So the task's two ways out were both
taken, as one: a check that the setup can make, and a lower bound that
holds with it.

* `NoShort k k' B`: no pair of integers `(i, j)` of size at most `B`,
  not both zero, has `i k = j k'`. It is a statement about the two
  secret values alone. The setup can test it: such pairs are a lattice
  of determinant `n` in the plane, and Lagrange's reduction finds the
  vector with the smallest larger coordinate in a few hundred steps
  (`no_short` in `pool_bound.py`).
* `card_commonPairs_le`: then an opening of one family and an opening
  of the other accept at most `(2L / (B + 1) + 1)²` differences in
  common. A count by boxes: two common differences in one box of side
  `B + 1` would differ by a short pair.
* `chance_hit_same_le`, `owner_common_le`: so two families pass together
  at a gate with `N` pairs of branches with chance at most
  `N (C C' (2L / (B + 1) + 1)² / n + N r r')`, for `C` and `C'` centres
  and rates `r` and `r'`. `GateSetup.diffs_subset`: a table of `m` has
  at most `2m` centres.
* `pool_owner_ge`: the owner's chance is at least the number of ways
  times `p`, less the number of pairs of ways times `Q`, where `p`
  bounds one way from below and `Q` bounds two families together at one
  gate times one family at each other gate.
* *As numbers*, for nine families of 12 and three pooled gates with 4,
  4 and 2 pairs of branches, one pooled gate at 66 bytes: with
  `B = 2^127` the owner has at least 87.7 % of the sum over the 84
  ways, with `B = 2^126` at least 69.5 %. **With the nine secret values
  of the lock as built the bound says nothing:** `B` runs from 2^124.4
  to 2^128.0 over the 36 pairs, and at 2^124.4 the subtracted term is
  the larger. So the bound has a price: the setup draws a family's
  value again until `B` is at least 2^127 with every family before it.
  Of 20,000 pairs drawn here 69.9 % have that, so nine families take
  about 56 draws in all. [estimate, from the sample]
* *Not tight.* The count by boxes gives up a factor `n / B²` against
  the density of the lattice, and the bound takes every pair of ways at
  its worst. The DP count of `PoolLock.owner_odds` is an estimate that
  takes the families as independent at a gate; nothing here proves it.

**E. The contracts with Bitcoin Core. [named, not proved]**
`Contracts.lean`. The model does not contain Bitcoin Core. Three
statements connect it to what Bitcoin Core does. Each is one hypothesis
with a name, and a reader who checks the proof against Bitcoin Core
checks these three.

| name | what it says | what it rests on | where it is used |
|---|---|---|---|
| `CurveContract E core` | A signature that the curve library accepts satisfies the signature equation for that key and digest: if Bitcoin Core's `OP_CHECKSIG` succeeds on `sig` and `key` with the script code from `sep` (`core sep sig key`), the bytes are `(r, s)` with a type and a key `Q`, `r` and `s` are not zero, and the first number of `(z / s) G + (r / s) Q` is `r`, for `z` the digest of that script code and type (`CurveContract.equation`). | libsecp256k1's verification, Bitcoin Core's parsing of signatures and keys, BIP 143 for the digest | Every theorem reads the script's `OP_CHECKSIG` as `CheckSig`. In them `CheckSig` only follows from a run that went through, so a check that implies it gives the same conclusions. That step is an argument, not a theorem. |
| `LengthContract E` | The length of a signature is that of the bytes given: 6 bytes of framing, the two numbers as they stand, the type byte. | BIP 66: one string of bytes for each pair of numbers and type | The hypothesis `hlen` of `gateScript_sound`, `gate_cases`, `xgate_cases`, `xlock_cases` (`xlock_cases_named`). The check uses the lower form of the second number; `lower_form` says that changes no verdict in the model, by `verify_neg_s`. |
| `NumberContract E` | A number below 2^31, which Bitcoin Core reads from at most four bytes, comes back from its encoding. | `CScriptNum` | A field of the environment (`Env.numOf_ofNum`, `Env.numberContract`); every `OP_PICK`, `OP_ROLL`, `OP_MIN`, `OP_SIZE` and limit test. Its companion `NumberBytes E`, a number that the script pushes is the bytes of that number, is the hypothesis of `xrun_norm`. |

`check/` tests the three on cases: the verdicts of the model against
Bitcoin Core, signatures in both forms, keys in three encodings,
numbers in other forms. A test is not a proof.

**F. A parser from bytes to the model's script. [machine-checked; run
on 16 scripts]** `XParse.lean`.

* `parse : Bytes → Option Prog`. It knows the 24 opcodes of the model,
  `OP_IF` with and without `OP_ELSE`, and pushes in their shortest
  form. Anything else, a push that is cut off or an `OP_IF` that is not
  closed gives `none`.
* `parse_bytes`: what the parser returns has the bytes that were given.
  So it cannot read a script as another script.
* Two scripts of the model can have the same bytes: `Op.num 67` and a
  push of the byte `0x43` are both `01 43`. `Prog.norm` is the form the
  parser returns. `Prog.norm_bytes`: the same bytes. `xrun_norm`: the
  same run, from every state, under `NumberBytes`.
* `parsed_lock_runs`: if the parser reads `b` as the form of a lock
  `L`, then `b` is `L.bytes` and the script that was read runs as
  `L.prog` does. Lean decides the premise by running the parser.
* *Run.* `XEmitCheck.lean` takes the bytes of `GateLock.script` beside
  the description of the lock, parses them and compares the result with
  `L.prog.norm`. The same for all 16 locks of `choice_locks()`.
* *What this does not show:* that Bitcoin Core reads these bytes as
  these opcodes. That is the table `singles` with `readOp` and
  `parseSeq`, to be read against Bitcoin Core's `script.h`, and the
  comparison of verdicts.

**G. A brief for an outside reviewer.**
[`multisig/research/gate-review-2-brief.md`](../multisig/research/gate-review-2-brief.md):
what to read, what each new definition is meant to say, and what would
count as a mistake. Nobody but their author has read the definitions of
this section.

**What changed in statements, second round.**

1. `XLock` has a field more, `roll`, false unless given, and
   `XLock.Valid` a third part for it: with `roll` the number of limits
   of a schedule, and one more, is below 2^31. For a lock without
   `roll` every earlier theorem says what it said.
2. `Mid` has two constructors more, `CapSrc` one (`plain`), `XOp` one
   (`OP_DEPTH`) and `Prog` one (`OP_IF` without `OP_ELSE`). A gate's
   script is built with `frontOps`, which is `foldedXOps` but for
   `plain`. The theorems about a gate and a lock now cover the new
   cases too. None was weakened or removed.
3. `pool_owner_eq` stays as proved. Its hypothesis cannot be met at the
   sizes of the lock; `pool_owner_ge` is what to use.
4. The note's statement on the pool's count is false as written; see D.

**Not done in the second round.** The exact length in the comparison
with `gate_lock.py`, until it is built there. The membership tests and
the pooled gates of the pool. A Lean proof that Lagrange's reduction is
right: `NoShort` is a hypothesis, and the check that computes `B` is
Python. The owner's bound for the pool as one figure for the whole
lock with its first gate and its schedules: `pool_bound.py` gives the
pool's part for each place of the strict gate. Not taken up, as asked:
the branch with no separator, and the form in which each gate has its
own secret that loosens it.

### After the second round: the reference build as `gate_lock.py` builds it

29 November 2026. `gate_lock.py` builds the exact length since
(`exact=True`), and the schedule check in the reader's order
(`sched_swap=True`). That closes what part B of the second round left
out. **[byte for byte; unmodified node and consensus library,
`check/choice_model_check.py`]**

* The reader's order of the schedule check is the order of the model's
  first block, `schedProg`. The exact length is `CapSrc.fixedEq` and
  `CapSrc.altEq`. Nothing in Lean changed.
* `choice_locks()` now has 25 locks, among them `ref`, the reference
  build of §4c, and its layouts with tables of 30, 39, 34, 34 and of
  36, 33, 34, 34. For all 25 the model's script is `GateLock.script`
  byte for byte, with every separator at the place `GateLock` records,
  and the parser reads `GateLock`'s bytes back as the model's script.
  `ref` has 3,594 bytes and 201 operations; the other two 3,597 and
  3,600.
* Verdicts for seven locks, two of them with exact lengths, the small
  lock and the twin of `ref`: 2,340 witnesses, 738 accepted by the node
  and 1,602 refused, in the run recorded here. The model agrees on
  every one.
* Between `gate_lock.py` gaining these options and this fix, the check
  failed in CI: it described the new locks to the model with the other
  order of the schedule check.

### The third round: one pool for all gates

Added 29 November 2026, for the lock of
`multisig/research/gate-private-choices.md` §4k: one pool of
commitments, pushed once; each gate takes one out by an index of the
witness and tests its opening against it; then the gates run without
tables. The report on the six questions of that task, with what each
answer assumes, is in §6 of the note, "The lock with one pool of §4k".
Here are the files and the theorems.

| file | what it is |
|---|---|
| `PoolLock.lean` | the script as `gate_pool.py` builds it, from any witness; the places of the digests; the cases for a party with one spend |
| `PoolParty.lean` | the bound over the placements of the shown openings; the owner's count with one scalar |
| `check/pool_lock_check.py` | the model's script against both builders and against Bitcoin Core |
| `check/pool_lock_bound.py` | the bounds as numbers, and the hypotheses on the locks as built |

The 15 new theorems of `Axioms.lean` rest on `propext`,
`Classical.choice` and `Quot.sound` and on nothing else.
`poollock_used_nodup` and `codes_ne` need only `propext` and
`Quot.sound`.

**The script. [machine-checked]**

* `poolPick_from_any`: one pick. The index under the pool is a number,
  the entry at `min(index, m - 1)` is taken out of the pool, and the
  item at the depth the script names hashes to it.
  `poolPicks_from_any`: all picks; the entries taken and the entries
  left are together the pool.
* `pgate_sound`, `pgates_sound`: a gate without a table, with an exact
  length, and the gates in a row.
* `poollock_sound`: an accepted witness is an index for each gate, the
  gates' items and one last item. The hashes of the gates' openings
  with some rest are a rearrangement of the script's pool. Every `T`
  has exactly its length, the four checks of each gate hold from its
  two places, and the last item verifies under the fresh key.
  `poollock_used_nodup`: with different commitments, no commitment
  serves two gates.
* `PGatesRun.places`, `poollock_codes`: the `2g` places increase
  strictly from 0, and the `2g` script codes are pairwise different
  byte strings.

**A party with one spend. [machine-checked]**

* `pool_cases`: another preimage of a commitment, a committed opening
  that was not shown, or the shown openings in some order, each at one
  gate and each gate in the counted event for the opening it got.
* `pool_party_le`: the chance that some placement passes is at most
  `g!` times the product of the gates' bounds. It applies
  `lock_chance_given` to each placement. That theorem has no
  hypothesis across gates, so the openings may share a scalar.
  `pool_party_tries`: `q g!` times the product for `q` tries.

**The owner, one scalar for the pool. [machine-checked]**

* `pool_owner_exact`: openings in range and more than `2L` apart at
  every gate's limit pass at a gate one at a time, and the owner's
  chance is exactly `P (P - 1) .. (P - g + 1)` times the product of the
  gates' chances `(4L - 4L') / n`.
* `pool_party_intended`: the same for the `g` shown openings, exactly
  `g!` times that product.

**Run. [byte for byte; unmodified node and consensus library,
`check/pool_lock_check.py`]** 14 scripts, of `gate_pool.py` and of
`gate_pool_lock.py`: the model's bytes are the builder's, every
separator sets the place the builder records, and the parser reads the
builder's bytes back as the model's script. 2,885 bytes and 201
operations for eight gates and a pool of 122. Verdicts for five locks:
816 witnesses, 157 accepted by the node and 659 refused, in the run
recorded here, and the model agrees on every one.

**As numbers. [computed, `check/pool_lock_bound.py`]** Eight gates, a
pool of 122, first numbers of 30 bytes.

| strict gates | a party with one spend: at most | the owner, one scalar: mean tries |
|---|---|---|
| 3 | 2^-64.31 | 2^24.94 |
| 4 | 2^-72.30 | 2^32.94 |
| 5, the reference | 2^-80.29 | 2^40.94 |
| 6 | 2^-88.28 | 2^48.94 |

The first figure is a count in a model, as in part A of the second
round. With first numbers of 32 bytes, as `gate_pool.py` has them, the
upper bound of a gate is above 1 at 70 bytes and 2^-4.41 at 69: the
proof covers the lock of `gate_pool_lock.py` and not that one.

**Outside Lean.** The hash assumption for the first two cases of
`pool_cases`. That an unshown opening stays hidden when eight with the
same scalar are public: A5 of `gate-argument.md`, as for a table. That
digests of different script codes are independent uniform draws (A1).
The three contracts of `Contracts.lean`. The step from `pool_cases` to
the event of `pool_party_le` is `inEvent_passGiven` for each gate and
not one theorem. Not done: the owner's count with a scalar for each
opening, and the script without the clamp of the index.

### The pool in two banks

Added 29 November 2026, for the two banked layouts of §4k. The report
is in §6 of the note, "The pool in two banks of §4k".

* `PoolBanked.lean`. `poolPickU_from_any`, `poolPicksU_from_any`: picks
  without the clamp, all but the last; no pick goes below the pool if
  no commitment reads as a number (`hnum`). `bpoollock_sound`: the lock
  with `OP_IF` in front of two banks, from any witness.
  `pool_cases_core`, `bpool_cases`: the cases for a party with one
  spend. `codes_of_run`: the script codes are pairwise different.
* `PoolParty.lean`. `banked_owner_le`, `banked_owner_ge`: the owner's
  chance when the wallet may use either bank is between
  `2 M (M-1) .. (M-g+1)` ways less the ways through one bank with
  common openings at the strict gates, and `2 M (M-1) .. (M-g+1)`
  ways, times the product of the gates' chances.
* The 8 new theorems of `Axioms.lean` rest on `propext`,
  `Classical.choice` and `Quot.sound` and on nothing else.
* **[byte for byte; unmodified node and consensus library,
  `check/pool_lock_check.py`]** 22 scripts now, eight of them with banks:
  3,597 bytes and 201 operations with every clamp, 3,584 and 200 with
  the clamp at the last gate. 1,368 witnesses, 262 accepted and 1,106
  refused in the run recorded here; the model agrees on every one.
* **[computed, `check/pool_lock_bound.py`, part 5]** For the reference
  of five strict gates: 2^40.54 to 2^40.62 tries with every clamp, and
  2^39.46 to 2^39.67 with the clamp at the last gate. The setup
  conditions hold on the builder's locks.
* *Outside Lean:* that a commitment of 20 bytes is no number for
  Bitcoin Core, and the formula for the count that the lower bound
  subtracts.
* *Added the same day, for the six questions on the two layouts.*
  `bpool_pool_from_any`: either arm leaves its bank and then the
  common hashes as the pool. `PGatesRun.places_unique`,
  `bpool_codes_same`, `bpoollock_codes`: the 16 script codes are the
  same byte strings in both arms and pairwise different.
  `bpool_other_bank`: an opening of the bank that did not run has no
  hash in the pool. `Contracts.lean` has a fourth contract,
  `LongNumberContract`, an item of more than four bytes is no number,
  with `bpoollock_sound_long`, the lock with the clamp at the last
  pick only under it.
* **[byte for byte; consensus library, `check/pool_reader_check.py`]**
  A reader's four spends of the two layouts, read from
  `multisig/research/readers/2026-11-29-banked-shared-pool/` as data
  and not run: each script is the model's script byte for byte, for
  the description read from its own bytes; the model accepts the four
  witnesses and refuses each with one satoshi less paid, as Bitcoin
  Core's consensus library does.

### The short first number and the chain

Added 29 November 2026, for a reader's form of §4k: every opening on
the scalar `(n + 1) / 2`, whose first number has 21 bytes, limits of 58
and 59 bytes, and no separator between gates, so that gate `i` takes
its first digest where gate `i - 1` took its second. The report is in
§6 of the note, "The short first number and the chain of §4k". No
existing theorem was changed.

* `Width.lean`. `lenBoundW w cap`, the limit for a first number of `w`
  bytes; `lenBound` is its instance at 30. `sigLen_le_iff_w`,
  `construction_len_iff_w`, `shortSigs_r0_w`, `exactSigs_r0_w`,
  `gate_count_script_w`, `gate_count_curve_w`, `secp_gate_count_w`,
  `secp_onlyPair_w`, `gate_chance_w`: the statements of `Length.lean`,
  `Exact.lean`, `Curve.lean` and `Secp.lean` for `w` bytes, on
  secp256k1 for 18 to 32. `lenBoundW_21_58`, `lenBoundW_21_59`: 58 and
  59 bytes with 21 have the limits of 67 and 68 with 30. `half_setup`:
  the scalar with `2 k = 1` and its first number meet every hypothesis
  that the theorems put on a scalar.
* `Chain.lean`. The outcome is a digest at each of `g + 1` places.
  `chance_chain_forced`: the signatures of the construction at the `g`
  gates are independent, for any assignment of openings.
  `chain_party_le`, `chain_party_gates`, `chain_party_tries`: a party
  with one spend passes with chance at most `g!` times the product of
  the forced chances, plus for every gate `g (g - 1)` times its other
  signatures times the whole chance of a gate that shares no place
  with it. `chain_owner_exact`, `chain_banked_owner_le`,
  `chain_banked_owner_ge`: the owner's count along a chain.
* `ChainScript.lean`. Gates of which none has a separator in front.
  `PGatesRun.chain_at`: gate `i` takes the places `i` and `i + 1`.
  `chain_codes_of_run`: the `g + 1` script codes are pairwise
  different. `chain_case3`: case 3 of the `cases` theorems in those
  codes. `CPoolLock`, the lock without banks with every clamp or the
  last only: `cpoollock_sound`, `cpool_cases`, and
  `cpoollock_sound_long` under `LongNumberContract`.
* The 40 new theorems of `Axioms.lean` rest on `propext`,
  `Classical.choice` and `Quot.sound` or fewer, and on nothing else.
* **[byte for byte; unmodified node and consensus library,
  `check/chain_lock_check.py`]** 14 scripts of `gate_pool_lock.py`:
  the chain of eight gates, 3,598 bytes and 200 operations; of ten
  gates, 2,165 and 201; of ten with every clamp, 1,805 and 201; and the
  short first number without the chain. 1,008 witnesses with every
  gate at 59 bytes, 154 accepted and 854 refused in the run recorded
  here; the model agrees on every one. A reader's script, read from
  `multisig/research/readers/2026-11-29-half-generator-chain/` as data
  and not run: from its first gate to its end it is the model's gates
  byte for byte.
* **[computed, `check/chain_bound.py`]** A party with one spend: at
  most 2^-80.70 for eight gates with five strict, and 2^-80.20 for ten
  with four. The owner: 2^39.46 to 2^39.67 mean tries for eight gates
  with 98 common openings and banks of 29, and 2^38.23 for ten gates
  with 88 openings. With digests of its own for every gate and a first
  number of 21 bytes: 2^-80.70 where 30 bytes gave 2^-80.29.
* *Assumed:* A1 for the `g + 1` digests of a chain, the same A1 as
  before for other places. A2 and A5 for the openings not shown, which
  with a public scalar hide the second number alone.
* *Added 30 November 2026.* `outOfPool_next_fails`: a pick below the
  pool at a gate without a clamp leaves every commitment in place, and
  the next pick reads a commitment as its index and ends the run, for
  every witness. `cpool_bytes_sound`, `cpool_bytes_chain`: a lock
  without banks given as bytes that the parser reads as its script.
  `ChainTen.lean`, written by `check/chain_instance.py` from the 2,165
  bytes of chain ten: `bytes_eq` and `parse_eq` by `decide +kernel`, no
  axiom, so the kernel itself checks that the model is these bytes;
  `ChainTen.sound`, every witness they accept. CI checks that the file
  is what the builder gives now. The 11 new theorems rest on the three
  axioms or fewer.
* *Outside Lean:* that the first number of `((n + 1) / 2) G` is the
  value of 21 bytes; that every gate of the two layouts has a strict
  gate that shares no digest with it, counted for every arrangement;
  the composition of the cases with the chance; and the setup rule
  that a second number is used in one lock only.

### The P2WSH lock without a clamp

Added 1 December 2026, for the lock of `qsb2/p2wsh.py` on the branch
`pqai-btc-main` (commit 44d80c3), `script_of(coms, pub, limits,
clamp=False)`: the chain of the section above, `N` commitments, `h`
gates that share digests, first numbers of 21 bytes and one fresh key
at the end, with no `OP_MIN` at any pick. The operation that the last
clamp took goes to one more `OP_2DROP`: ten gates with 90 commitments
and nine with 121 fit in 201 operations. No existing theorem or
statement was changed.

**The builder's layout is not the layout of `CPoolLock`.** `p2wsh.py`
puts each gate's index next to that gate's items, not all indexes on
top. The witness, top first, is `idx_0 B_0 H_0 A_0 T_0 idx_1 ... T_(h-1)
last`, and pick `i` is `<n + 3i> OP_ROLL OP_ROLL <n + 3i + 1> OP_PICK
OP_HASH160 OP_EQUALVERIFY`. `ChainTen.lean`, from `gate_pool_lock.py`,
has `<m> OP_ROLL` with `m` the pool's length. Both are 2,165 bytes with
88 commitments, but the bytes differ from the first pick on. That
changes the argument for a pick below the pool before the last one:
`outOfPool_next_fails` holds for `CPoolLock`, where the next pick then
fetches a commitment, and not for this layout, where every fetch reads
under the pool and so reads the spender's items. The model here,
`NPoolLock`, is the builder's layout, and the proof is the builder's
own count: a pick takes at most one commitment, so a pick that takes
anything else leaves one commitment more than the drops remove, on top,
where the first gate takes its key `B`. The check below runs that case
on the node: an earlier pick below the pool, with the rest of the
witness shifted so that the later picks pass, reaches the first gate
and is refused there.

| file | what it is |
|---|---|
| `NoClamp.lean` | the lock without a clamp in the builder's layout, from any witness; the cases for a party with one spend; the lock given as bytes |
| `Contracts.lean` | contract 5, `KeyLengthContract` |
| `ChainNoClamp64.lean` to `ChainNoClamp92.lean` | the eight levels of `p2wsh.LEVELS` as bytes that the kernel checks, written by `check/chain_instance.py --noclamp` |
| `check/noclamp_lock_check.py` | the model against the builder's bytes, and against Bitcoin Core and its consensus library; contract 5 on the node |
| `check/noclamp_bound.py` | the bounds as numbers for the eight levels, beside the quoted figures |
| `check/p2wsh_levels.py` | the builder, read from a worktree of `pqai-btc-main` named by `QSB2_TREE`; test locks from a public label |

**The script. [machine-checked]**

* `npick_keep`, `npicks_keep`: on a stack whose top part holds no
  number, a pick without a clamp, from any depths, leaves that part or
  that part less one entry on top, in order.
* `npick_from_any`, `npicks_from_any`: either every pick took an entry
  of the pool, and then the entries taken and the entries left are the
  pool and pick `i` tests item `5i + 2` of the witness; or some pick
  took an item from under the pool, and then at least `N - h + 1`
  commitments are on top after the picks.
* `nfirst_gate_fails`: an item that is no key on top when the gates
  start ends the run in the first gate. This is the model's reading of
  step 4, checked against `pcore`: `front_from_any` gives
  `CheckSig E sep T B` with `B` the top item, and `CheckSig` asks
  `parseKey B = some Q`.
* `nlast_below_fails`: steps 3 and 4 alone. After a last pick below the
  pool whose own test passes, the drops leave one commitment on top and
  the run ends in the first gate, for every witness.
* `npoollock_sound`: **the lock without a clamp, from any witness**,
  under `Valid`, no commitment a number and no commitment a key. An
  accepted witness is the gates' items with an index in front of each
  (`iflat idx rs`) and one last item; the hashes of the gates' openings
  with some rest are a rearrangement of the pool; every gate's
  conditions hold; and the last item verifies under the fresh key. This
  is the statement of `cpoollock_sound`. Only the place of the indexes
  differs: `w = iflat idx rs ++ [last]` where `cpoollock_sound` has
  `w = idx ++ (flat rs ++ [last])`. `npoollock_sound_contracts`: the
  same under contracts 4 and 5 for commitments of 20 bytes.
* `npool_cases`, `npoollock_chain_codes`: the three cases of
  `cpool_cases` and the `h + 1` pairwise different script codes of
  `cpoollock_chain_codes`, for this lock. With them `chain_case3`,
  `chance_chain_forced` and `chain_party_le` of `Chain.lean` apply as
  they do to chain ten.
* `npool_bytes_sound`, `npool_bytes_chain`: the lock given as bytes
  that the parser reads as its script.
* The 18 new theorems of `NoClamp.lean` and `Contracts.lean` rest on `propext`,
  `Classical.choice` and `Quot.sound` or fewer, and on nothing else.

**Contract 5, `KeyLengthContract` [assumed; checked on the node].** A
key that parses has 33 or 65 bytes. In Bitcoin Core `OP_CHECKSIG` builds
a `CPubKey` from the bytes (`CheckECDSASignature`). `CPubKey::Set` takes
the length from the first byte (`GetLen`: 33 for `02`, `03`; 65 for
`04`, `06`, `07`), and bytes of any other length make the key invalid,
so the check is false. This is a rule of consensus, not of relay. A
commitment has 20 bytes, so under this contract it is no key.
`check/noclamp_lock_check.py`, part 3: a valid signature with the key in
20, 32, 33, 34, 64, 65 and 66 bytes (and the hybrid form of 65) is
accepted by block validity on an unmodified Bitcoin Core 28.1, by the
consensus library and by the model for 33 and 65 bytes only.

**The scripts as bytes. [machine-checked]** `ChainNoClamp64.lean` to
`ChainNoClamp92.lean`, one for each level, written by
`check/chain_instance.py --noclamp` from the bytes that `p2wsh.py` at
44d80c3 builds for that level from the public test label
`'p2wsh no clamp check'`. `bytes_eq` and `parse_eq` hold by
`decide +kernel` and rest on no axiom; `sound` is `npool_bytes_chain`
for the bytes, for every witness. All eight levels were done. The
kernel takes about 7 s a file. The 56 theorems rest on `propext`,
`Classical.choice` and `Quot.sound` or fewer. Each test lock's secrets
follow from its label. They are test locks, never to be funded.

**Run. [byte for byte; unmodified node and consensus library,
`check/noclamp_lock_check.py`]** 16 scripts of `p2wsh.py`, the eight
levels at their lengths and with every gate at 59 bytes: the model's
bytes are the builder's, every separator sets the place that the
builder records (`Lock.codes`), the parser reads the bytes back as the
model's script, and each has 201 operations. Verdicts on two locks,
ten gates with 90 commitments and nine with 121, every gate at 59
bytes: 1,221 witnesses in the run recorded here, 4 accepted and 1,217
refused, and the model, the node and the library agree on every one.
The witnesses: the honest spend; the last index at every value from 0
to past the depth of the stack; an item planted under the witness, the
hash of a witness item, with the last index on it; the same at every
earlier pick; and at every earlier pick with the witness shifted so
that the later picks pass. The model's run ends where the proof says.
A last pick below the pool whose own test passes ends in the first gate
(2 of 2). An earlier pick below the pool ends at the next pick, or, with
the witness shifted, in the first gate (17 of 17).

**As numbers. [computed, `check/noclamp_bound.py`]** For each level,
the bound for a party with one spend that `chain_party_gates` proves,
`h! prod p_i + sum_i h (h - 1) b_i (p_far(i) + b_far(i))`, and the
owner's count of `chain_owner_exact`, beside the quoted figures.

| level | gates | commitments | lengths | script | owner's tries | proved bound a try | quoted |
|---|---|---|---|---|---|---|---|
| 64 | 10 | 90 | 2 × 58, 8 × 59 | 2,205 bytes | 2^21.89 | 2^-64.21 | 2^-64.21 |
| 68 | 9 | 121 | 3 × 58, 6 × 59 | 2,861 bytes | 2^25.22 | 2^-68.53 | 2^-68.53 |
| 72 | 10 | 90 | 3 × 58, 7 × 59 | 2,205 bytes | 2^29.89 | 2^-72.21 | 2^-72.21 |
| 76 | 9 | 121 | 4 × 58, 5 × 59 | 2,861 bytes | 2^33.22 | 2^-76.53 | 2^-76.53 |
| 80 | 10 | 90 | 4 × 58, 6 × 59 | 2,205 bytes | 2^37.89 | 2^-80.20 | 2^-80.19 |
| 84 | 9 | 121 | 57, 3 × 58, 5 × 59 | 2,861 bytes | 2^41.22 | 2^-84.53 | 2^-84.53 |
| 88 | 10 | 90 | 57, 3 × 58, 6 × 59 | 2,205 bytes | 2^45.89 | 2^-88.20 | 2^-88.19 |
| 92 | 9 | 121 | 56, 3 × 58, 5 × 59 | 2,861 bytes | 2^49.22 | 2^-92.51 | 2^-92.53 |

The owner's counts are the quoted ones. The first parts of the two
forms are equal, `h! prod p_i`. They differ in the second part. The
quoted form `sum_l (h)_l prod_{j<l} p_j Delta_l` has a term `h Delta_1`
with no factor `p`. The proved form pays `b_i (p_far + b_far)` for each
of `h (h - 1)` placements. So the proved bound is the smaller at levels
80 and 88 (by 0.01 bits) and the larger at level 92 (by 0.02 bits), where
the first gate is at 56 bytes and the quoted term `h Delta_1` is tiny.
At every level the second part is 6.47 bits or more below the first.
For `q` tries the bound is `q` times this (`chain_party_tries`).

The step that the section above left outside Lean, "every gate has a
strict gate that shares no digest with it", counted again for each
arrangement: it fails at level 64, where gates 0 and 1 are the two
strict gates and are next to each other, and at levels 68 and 72 for
gate 1, whose strict gates are its two neighbours. It holds at levels 76
to 92. The proved bound of the table does not need it.
`chain_party_le` takes any gate two or more apart, and the figures take
it at its own length, here a gate at 59 bytes. So for these figures the
step is no longer outside Lean. What remains outside is the arithmetic
of the table, done in Python with exact fractions.

* *Assumed:* A1 for the `h + 1` digests of the chain; A2 and A5 for the
  openings not shown, as for the chain; contracts 1 to 3
  (`CurveContract`, `LengthContract`, `NumberContract` and its
  companion `NumberBytes`), contract 4 (`LongNumberContract`) and
  contract 5 (`KeyLengthContract`).
* *Outside Lean:* that the first number of `((n + 1) / 2) G` is the
  value of 21 bytes; the composition of the cases with the chance, as
  for chain ten; the setup rule that a second number is used in one
  lock only; that `p2wsh.py` builds the bytes it was run to build here,
  which the check compares byte for byte. The real lock and spend of the
  archive `p2wsh90-segwit.zip`, at level 80's lengths, were not
  available to this work and were not compared.
* *Not claimed:* that digests are uniform (A1) or that `HASH160` hides
  an opening (A2, A5). The work proves which witnesses the script
  accepts and carries the chain's bound to this lock.

### The P2WSH lock with pins

Added 3 December 2026, for the lock of `qsb2/p2wsh_pins.py` on the
branch `pqai-btc-pins` (commit fe0ffbb),
`script_of(coms, pub, limits, k)`. It is the lock of the section above,
`NPoolLock`, with pins at its first `k` positions. A commitment is
`HASH160(O) = RIPEMD160(SHA256(O))`, and the tag of an entry is
`SHA256(O)`. Pinned position `i` copies its index for the gate's pick
and takes it again for a second pick, `i` places below. That entry is
opened by the tag, which is fetched from the witness and tested with
`OP_RIPEMD160`. The witness group of a pinned position is, top first,
`idx B H A T tag`. After the picks, the drops clear the `N - h - k`
commitments left. The gates and the end are unchanged. No existing
theorem or statement was changed.

**The model.** The model of `Script.lean` has neither `OP_ADD` nor
`OP_RIPEMD160`. They are added in a layer of their own, and `Op`,
`Env` and `parse` are left as they are. `POp` is an opcode of the model,
`OP_ADD` or `OP_RIPEMD160`; `pstep` runs it, with `OP_RIPEMD160` given
as a function `rip`; the picks are a list of `POp`, and the gates and the
end are the `Prog` of `NoClamp.lean`, run by `xrun`. `pparse` reads the
picks up to the first `OP_OVER`, with which the first gate starts, and
hands the rest to `parse`.

| file | what it is |
|---|---|
| `Pins.lean` | the opcodes, the picks and pins, the count and the honest path, `PinLock`, claim 1 |
| `PinsBytes.lean` | `pparse`, and the lock given as bytes |
| `PinsCount.lean` | `orders`, the walk `pwalk`, `arrangements` and `prefixes`; the factorization |
| `PinsCases.lean` | claims 2 and 3, `pin_party` |
| `PinsChance.lean` | claim 4, as it stands and with several gates apart; lengths of 55 and 56 bytes |
| `Contracts.lean` | contract 6, `Hash160Contract` |
| `PinLevel80.lean`, `PinLevel88.lean` | levels 80 and 88 as bytes that the kernel checks, written by `check/chain_instance.py --pins` |
| `check/pins_lock_check.py` | the model against the builder's bytes, Bitcoin Core and its consensus library; the walk on a small lock; the variant with the tag next to the pool; contract 6 on the node |
| `check/pins_bound.py` | the bounds as numbers, beside `docs/pins.md` |
| `check/p2wsh_pins_levels.py` | the builder, read from a worktree of `pqai-btc-pins` named by `QSB2_PINS_TREE`; test locks from a public label |

**Claim 1: the script. [machine-checked]** The argument of the task was
checked against the model and holds. One step had to be made precise.

* `half1_keep`, `half2_keep`, `pinPos_keep`, `ppicks_keep`: the count.
  The stack is `P ++ Y`, where `P` is what is left of the pool and holds
  no number. Then every pick takes at most one entry of `P` and keeps the
  rest of `P` on top, in order. A fetch of an index that reads an entry
  of `P` ends the run, since that entry is no number. **The new step:** a
  tag's fetch, from depth `a + 3`, never reads `P`. This needs
  `|P| ≤ a + 2`, and the run keeps the invariant `|P| ≤ m + 2i`, with
  `m` the commitments that the script counts and `i` the position. The
  invariant holds at the start (`P` is the pool, `i = 0`) and is kept,
  since `P` never grows and `m + 2i` never falls. Then
  `|P| ≤ m + 2i ≤ m + 4i + 2 = a + 2`. This is the task's bound of
  `4i + 4` items over at most `2i + 2` picks, in the form that the proof
  uses.
* `half1_honest`, `half2_honest`, `pinPos_honest`, `ppicks_from_any`:
  either every pick took an entry of the pool, and then the indexes run
  `pinRun` (the walk with the same list of entries left that the picks
  use), the opening of each group hashes to its entry and each pinned
  tag's `rip` is its pin's entry; or the top part is at least one entry
  longer than the script counts.
* `pinlock_sound`: **the lock with pins, from any witness**, under
  `Valid`, no commitment a number and none a key. An accepted witness is
  `pflat k 0 idx tags rs ++ [last]`: for each position an index, the
  gate's items and, at the first `k`, a tag; then one last item. The
  indexes, read as numbers, are the `ds` of a run
  `pinRun k 0 pool.reverse ds = some (gate entries, pin entries, left)`.
  So the entry of a pinned position's tag is the one `i` places below the
  entry of its opening, among the entries left at that moment. The gate
  entries are the `HASH160` of the openings and the pin entries the `rip`
  of the tags. These `h + k` entries with some rest are a rearrangement
  of the pool, so they are pairwise different entries of it. Every gate's
  conditions hold, and the last item verifies under the fresh key. When
  some pick took an item from under the pool, a commitment is on top
  when the gates start, and `nfirst_gate_fails` ends the run.
* `pin_bytes_sound`, `pin_bytes_chain`, `pinlock_chain_codes`: the lock
  given as bytes that `pparse` reads as its script, and the `h + 1`
  pairwise different script codes of the chain.

**Claims 2 and 3: a party with one spend. [machine-checked]**
`pin_party`. A spend showed the openings `shown` and the tags `Y`; the
party also has `SHA256` of each shown opening. An accepted witness of
another transaction is in one of six cases:

1. an opening is no committed opening and has the hash of one (A2);
2. an opening is a committed opening that was not shown, and its tag was
   not shown either (A5);
3. an opening is a committed opening that was not shown, and its tag
   was (**A6**);
4. a tag is no tag that the party has, and has the `RIPEMD160` of one
   that it has (**A7**);
5. a tag has as its `RIPEMD160` a commitment for which the party has
   neither the opening nor the tag (**A7**);
6. **the pins bind**: the openings are the shown ones in some order, each
   gate in the counted event for the opening it got; the tags are `k`
   different members of `Y`; and the order is one that the walk of claim
   3 takes (`pinRun_pwalk`), so `arrangements` counts it. No tag is
   `SHA256` of a shown opening. That opening stands at a gate, whose pick
   took its entry `HASH160(O) = RIPEMD160(SHA256(O))`, and the `h + k`
   entries taken are different. This step needs contract 6.

The two new hash assumptions, stated once here, as A2 and A5 are in
`multisig/research/gate-argument.md`. Nothing is proved about them:

* **A6.** From the tag `SHA256(O)` and the commitment `HASH160(O)` of an
  opening that was not shown, no one finds `O`.
* **A7.** No one finds a byte string whose `RIPEMD160` is a commitment
  for which neither the opening nor the tag was shown, nor a second byte
  string with the `RIPEMD160` of one that was shown.

**The count of claim 3. [machine-checked]** `orders l` is every order of
`l`, each once, `l.length!` of them (`orders_perm`, `mem_orders`,
`orders_nodup`, `orders_length`). `pwalk` is the walk of the picks over
the pool for one order of the openings: each pinned position needs an
entry of `T` (the tags' entries) `i` places below its own, and takes it
out. Each member is used once because it leaves the entries left.
`arrangements` is the number of orders that the walk takes, as
`p2wsh_pins.arrangements` counts them. `prefixes` is the number of
admitted prefixes: the openings for the `k` pinned positions with which
every pin finds an entry of `T` and no pin takes an entry of an opening
still to be placed. `arrangements_eq`: **the count is `(h - k)!` times
the number of admitted prefixes.** `arrangements_ge`: **at least
`(h - k)!`** when some order is admitted.

**Claim 4: the chance. [machine-checked]** The union of `chain_party_le`
runs over every permutation. With pins it runs over the admitted
assignments alone (`admittedSet`, at most `arrangements` of them,
`admittedSet_card_le`).

* `chain_party_le_admitted`, `chain_party_gates_admitted`,
  `chain_party_pins`, `chain_party_pins_tries`: the bound with `A` in
  the place of `g!`, and **the second part as it stands**. It holds,
  since it is a sum over gates and pairs of different openings, not over
  assignments. It is weak here: at level 88 it is about `2^-83.1`, above
  the first part (see the table).
* `pairsEvent`, `chance_pairsEvent`: pair events on disjoint places
  multiply. `chain_party_le_far`, `chain_party_gates_far`,
  `chain_party_pins_far`, `chain_party_pins_far_tries`: **a second part
  that holds with pins and is small here.** For gate `i`, the term is
  `g (g - 1) .. (g - |F i|)` times `b i` times the whole chances of its
  far gates `F i`, each sharing no place with `i` nor with the others.
  For `q` tries, `q` times the bound.
* `width_covers_55`: the statements on lengths need `9 + 21 ≤` the
  length, so 55 and 56 bytes are covered; no case was added.
* The 77 new theorems of `Axioms.lean` rest on `propext`,
  `Classical.choice` and `Quot.sound` or fewer, and on nothing else.

**Contract 6, `Hash160Contract` [assumed; checked on the node].**
`OP_HASH160` of an item is `OP_RIPEMD160` of `OP_SHA256` of it: in
Bitcoin Core `CHash160` is `CRIPEMD160` over `CSHA256`. It is a rule of
consensus. The picks never run `OP_SHA256`; the contract ties the
model's `hash160` to its `rip` where claim 3 compares a tag with a
commitment. `check/pins_lock_check.py`, part 5: for items of 0, 1, 20,
32, 33 and 75 bytes, the node and the library agree that `OP_HASH160`
equals `OP_RIPEMD160` after `OP_SHA256` and differs from `OP_RIPEMD160`
alone.

**The scripts as bytes. [machine-checked]** `PinLevel80.lean` and
`PinLevel88.lean` are written by `check/chain_instance.py --pins` from the
bytes that `p2wsh_pins.py` at fe0ffbb builds for those levels from the
public test label `'p2wsh pins check'`. In each, `bytes_eq` and
`parse_eq` hold by `decide +kernel` and rest on no axiom, and `sound` is
`pin_bytes_chain` for the bytes, for every witness. Each file takes the
kernel about 9 s. Each test lock's secrets follow from its label: they
are test locks, never to be funded.

**Run. [byte for byte; unmodified node and consensus library,
`check/pins_lock_check.py`]** The numbers are those of the run recorded
here.

* **The bytes.** Levels 80 and 88, at their lengths and with every gate
  at 59 bytes, 1,985 bytes and 201 operations each: the model's bytes are
  the builder's, every separator sets the place of `Lock.codes`, and
  `pparse` reads the bytes back as the model's script.
* **The verdicts.** 1,224 witnesses at both levels, every gate at 59
  bytes: 10 accepted and 1,214 refused, and the model, the node and the
  library agree on every one. The witnesses:
  * the honest spend;
  * each pinned index at every value from 0 to past the depth of the
    stack;
  * at each pin, an item planted equal to `RIPEMD160` of the tag, with
    the index set so that the pin's pick takes it, and the same with the
    rest of the witness shifted so that the later picks pass;
  * the tag replaced by `SHA256` of a gate's own opening, by another
    pin's tag, and by a commitment;
  * pinned openings exchanged, and an opening moved from an unpinned
    position to a pinned one.

  For the planted items, the gate's entry has to be among the deepest
  `i + 1`. Otherwise the pin's pick, which shares the index, cannot reach
  below the pool. So a transaction was searched for where that holds. In
  the 8 shifted witnesses, one at each pin of each level, the pin's pick
  takes the planted item and the later picks pass. Each ends in the first
  gate, as the count says.
* **The walk.** A pool of 14, 5 positions and 2 pins, the picks of
  `p2wsh_pins.py` alone, and two spends. Every order of the openings,
  with every tag the party could show (the spend's and every opening's
  own): 11,760 witnesses on the node. The orders accepted with some tags
  are exactly those that Lean's `pwalk` takes, 6 for each spend. Lean's
  `arrangements`, run by `XEmitCheck.lean`, gives 6, and so does
  `p2wsh_pins.arrangements`.
* **The variant with the tag next to the pool** (`pinnear` of
  `XEmitCheck.lean`, a test variant that no one builds). The tag stands
  on top of its group and is fetched from next to the pool. Position 0
  takes the deepest entry, and its pin takes an item of the witness equal
  to `RIPEMD160` of the next commitment, which the tag's fetch then reads
  from the pool. The variant accepts this witness with no tag, in the
  model, on the node and in the library. For the lock of `Pins.lean`, 103
  arrangements of the same attempt were tried, and every one is refused.

**As numbers. [computed, `check/pins_bound.py`]** `A = 120 = 5!`, the
fewest arrangements a spend can leave (`arrangements_ge`), so one
admitted prefix.

| level | lengths | first part | second part as it stands | together | with several gates apart | `docs/pins.md` |
|---|---|---|---|---|---|---|
| 80 | 56, 8 × 59 | 2^-80.09 | 2^-83.13 | 2^-79.93 | 2^-80.09 | 2^-80.09 |
| 88 | 55, 8 × 59 | 2^-88.09 | 2^-83.13 | 2^-83.09 | 2^-87.98 | 2^-88.09 |

* The first parts are those of `docs/pins.md`. The figures there take
  the second part of `p2wsh.md`, `sum_l (h)_l prod_{j<l} p_j Delta_l`,
  which no theorem here proves for a chain.
* **As it stands**, the second part pairs gate 1, at 59 bytes, with one
  gate apart. The only strict gate, gate 0, is next to gate 1, so the
  gate apart is at 59 bytes too, about `2^-7`. That gives about
  `2^-83.1`: harmless at level 80, and the whole bound at level 88.
* **With several gates apart**, gate 1 takes gates 3, 5 and 7, and the
  term is `9 · 8 · 7 · 6 · b(59) · (p + b)(59)^3 ≈ 2^-91.7`.
* **The proved bounds are 2^-80.09 for level 80, as quoted, and
  2^-87.98 for level 88, 0.11 bits above the quoted 2^-88.09.** For `q`
  tries, `q` times these.
* The step that the chain's section left outside Lean, a strict gate
  apart from every gate, fails at both levels for gates 0 and 1. The
  bound with several gates apart takes each far gate at its own length
  and does not need it.
* The owner: 2^31.72 and 2^39.72 tries with every solution kept, and
  2^31.79 and 2^39.79 with the 95% that `docs/pins.md` simulates. These
  are counts from the formula of `PinLock.owner_tries`, not theorems:
  `chain_owner_exact` does not cover pins.

* *Assumed:* A1 for the `h + 1` digests of the chain. A2 and A5 for the
  openings, as before. **A6** and **A7**, above. Contracts 1 to 3
  (`CurveContract`, `LengthContract`, `NumberContract` and its companion
  `NumberBytes`), contract 4 (`LongNumberContract`), contract 5
  (`KeyLengthContract`) and contract 6 (`Hash160Contract`).
* *Outside Lean:*
  * the rule that the signer publishes a spend only if it leaves 120
    arrangements or fewer, and how often a solution meets it (about 95%,
    a simulation of `docs/pins.md`); the theorems take `A` as given;
  * the owner's expected tries, a count;
  * the composition of the cases with the chance, as for the chain;
  * that the first number of `((n + 1) / 2) G` is the value of 21 bytes;
  * the setup rule that a second number is used in one lock only;
  * the arithmetic of the table, done in Python with exact fractions.
* *Not claimed:* that digests are uniform (A1), or that the hashes hide
  what A2, A5, A6 and A7 say.

### The lock with pins at 36660a8

Added 7 December 2026, for `qsb2/p2wsh_pins.py` on the branch
`pqai-btc-pins` at 36660a8: six more levels of eight positions
(2dc8be6), a witness refused over the cutoff (78df852), and two spends
on mainnet. No existing theorem or statement was changed.

**The builder.** Of the files that `p2wsh_pins_levels.py` reads
(`qsb2/p2wsh_pins.py`, `p2wsh.py`, `script.py`, `predicate.py`,
`ecc.py`), only `p2wsh_pins.py` differs between fe0ffbb and 36660a8:
`LEVELS` has six more entries, and `PinLock.witness` refuses a solution
whose pins cannot be met or that leaves more than `cutoff`
arrangements. `script_of` and the drawing of a test lock are unchanged.
**[byte for byte]** The scripts of levels 80 and 88 are the same at both
commits (1,985 bytes each), and `chain_instance.py --pins --check`
finds `PinLevel80.lean` and `PinLevel88.lean` unchanged when 36660a8
builds them. `p2wsh_pins_levels.py` now reads 36660a8. The two files
still name fe0ffbb, which built them first.

**The levels as bytes. [machine-checked]** `chain_instance.py --pins`
writes one file for each row, from the bytes that 36660a8 builds from the
public test label `'p2wsh pins check'`. In each, `bytes_eq` and
`parse_eq` hold by `decide +kernel` and rest on no axiom, `valid` and
`shape` hold by `decide +kernel`, and `sound` is `pin_bytes_chain`. Each
test lock's secrets follow from its label: test locks, never to be
funded.

| level | file | positions | commitments | pins | lengths of `T` | script | `A = (h - k)!` | quoted bound | proved, quoted form [computed] | signer's tries [computed] |
|---|---|---|---|---|---|---|---|---|---|---|
| 64 | `PinLevel64.lean` | 9 | 79 | 4 | 58, 8 × 59 | 1,985 bytes | 120 | 2^-64.09 | 2^-64.09 | 2^15.79 |
| 72 | `PinLevel72.lean` | 9 | 79 | 4 | 57, 8 × 59 | 1,985 bytes | 120 | 2^-72.09 | 2^-72.09 | 2^23.79 |
| 77 | `PinLevel77.lean` | 8 | 99 | 5 | 56, 7 × 59 | 2,402 bytes | 6 | 2^-77.42 | 2^-77.42 | 2^28.11 |
| 79 | `PinLevel79.lean` | 8 | 88 | 6 | 56, 7 × 59 | 2,176 bytes | 2 | 2^-79.00 | 2^-79.00 | 2^29.79 |
| 80 | `PinLevel80.lean` | 9 | 79 | 4 | 56, 8 × 59 | 1,985 bytes | 120 | 2^-80.09 | 2^-80.09 | 2^31.79 |
| 85 | `PinLevel85.lean` | 8 | 99 | 5 | 55, 7 × 59 | 2,402 bytes | 6 | 2^-85.42 | 2^-85.42 | 2^36.11 |
| 87 | `PinLevel87.lean` | 8 | 88 | 6 | 55, 7 × 59 | 2,176 bytes | 2 | 2^-87.00 | 2^-87.00 | 2^37.79 |
| 88 | `PinLevel88.lean` | 9 | 79 | 4 | 55, 8 × 59 | 1,985 bytes | 120 | 2^-88.09 | 2^-88.09 | 2^39.79 |
| the paper's third profile | `PinLevel91.lean` | 8 | 110 | 4 | 54, 7 × 59 | 2,629 bytes | 24 | 2^-91.42 | 2^-91.42 | 2^42.64 |
| 93 | `PinLevel93.lean` | 8 | 99 | 5 | 54, 7 × 59 | 2,402 bytes | 6 | 2^-93.42 | 2^-93.42 | 2^44.11 |
| 95 | `PinLevel95.lean` | 8 | 88 | 6 | 55, 58, 6 × 59 | 2,176 bytes | 2 | 2^-95.00 | 2^-95.00 | 2^45.79 |

The third profile is `PinLock.generate((54,) + (59,) * 7, 110, 4)`. It
is not in `LEVELS`; `p2wsh_pins_levels.EXTRA` names it 91.

**The levels of the PQSB repository.** Added 7 December 2026. The
builder of `EspressoSystems/PQSB` (`pqai-btc-everything/implementation-app`)
had levels 64, 72, 80, 87, 88 and 95, where this branch's had 77, 79, 80,
85, 87, 88, 93 and 95. The two are being merged into the union of both.
Its `script_of` is this branch's. Where a level is on both sides, the
layout that needs fewer of the signer's tries is kept:

* At 80, 87 and 88 the layouts are the same.
* At 95 they differ and tie: 55, 58, then six of 59, against 54, then
  seven of 59. Both have 88 commitments and 6 pins, the bound 2^-95.000,
  94.7% of the solutions kept, 2^45.79 tries, and 2,176 bytes. The PQSB
  repository's layout is kept, as its releases built it. `PinLevel95.lean`
  now holds that layout.

`p2wsh_pins_levels.EXTRA` builds 64, 72 and that 95 with this branch's
`script_of`. **[byte for byte]** The PQSB repository's builder, with the
union of the levels, gives the same bytes from the same label for all ten
levels as the `PinLevel` files. "Proved,
quoted form" is the bound of `chain_party_pins_first` (next section)
with `A = (h - k)!`, computed by `pins_bound.py` with exact fractions.
The signer's tries are counts from `PinLock.owner_tries` with the share
of solutions that `docs/pins.md` simulates (95%, 97% and 98%), not
theorems.

**Claims 1 to 4 for eight positions and five or six pins.
[machine-checked]** They hold as stated. `pinlock_sound`, `pin_party`,
`arrangements_eq`, `arrangements_ge` and the bounds of
`PinsChance.lean` and `ChainFirst.lean` take any `PinLock` with `Valid`:
at most as many pins as positions, `h + k ≤ N`, and every number of the
script below 2^31. No hypothesis names nine positions or four pins. Each
of the nine files proves `valid` for its bytes, so `sound` applies to it.
The statements on lengths need `9 + 21 ≤` the length, which 54 bytes
meets as 55 and 56 do.

**The cutoff. [not in Lean]** `PinLock.witness` now refuses a solution
that leaves more than `cutoff` arrangements, `(h - k)!` by default. No
Lean statement is about the signer. The bounds of claim 4 take `A`, the
arrangements of the spend at hand, as `arrangements k T Ge 0 pool _`, and
hold for whatever spend was published, so none of them should name the
cutoff. The cutoff is what makes `A` equal `(h - k)!` for every published
spend. That rule is now enforced in the builder's code and not only
stated in `docs/pins.md`. It stays outside Lean, with the share of
solutions it keeps.

**The mainnet spends. [checked against the model,
`check/pins_mainnet_check.py`]** `mainnet/pins-88-1-*.hex` and
`mainnet/pins-91-1-*.hex` of 36660a8, read as data. No secret is read
and nothing is sent.

| spend | block | script | items before it | indexes | the model | Lean's `arrangements` |
|---|---|---|---|---|---|---|
| `fa160ab0…d57b4`, level 88 | 978,542 | 1,985 bytes, level 88's layout | 50 | 76, 22, 30, 44, 30, 62, 61, 50, 26 | accepts | 120 |
| `d3bbe667…295840`, the third profile | 978,653 | 2,629 bytes, 110 commitments, 4 pins, 54 and 7 × 59 | 45 | 99, 72, 66, 26, 79, 41, 91, 56 | accepts | 24 |

For each spend:

* the witness script hashes to the funded P2WSH output;
* the model writes the same bytes from the script's commitments, pins,
  lengths and key, and `pparse` reads them back;
* the words that Lean prints for the script, run on the mined witness
  with every `OP_CHECKSIG` checked against the BIP 143 digest of the
  mined spend and the funded amount, leave one true item;
* the witness is `pflat`, and its indexes, run through `pinRun` on the
  pool in the order of the stack, take `HASH160` of the opening at each
  position and `RIPEMD160` of the tag at each pin;
* `T` has each gate's length;
* `arrangements` of `PinsCount.lean`, run by `XEmitCheck.lean` on the
  spend's entries, is 120 and 24, the two cutoffs.

**On the node. [unmodified Bitcoin Core 28.1,
`check/pins_lock_check.py --quick`]**

* **The bytes.** 18 scripts: every layout at its lengths and with every
  gate at 59 bytes. The model's bytes are the builder's, every separator
  sets the place the builder records, the parser reads them back, and
  each has 201 operations.
* **The verdicts.** These now also judge level 77 (99 commitments, five
  pins), level 79 (88, six pins) and the third profile (110, four pins)
  at 59 bytes, beside levels 80 and 88. In the run recorded here, 993
  witnesses: 28 accepted and 965 refused, with the model and the node
  agreeing on every one. The 23 shifted witnesses with a planted item
  each end in the first gate.
* **The consensus library was not asked in this run.** `verifier/` was
  not built on the machine that ran it. CI builds it.

**The step outside Lean, counted again.** At every level, eight
positions or nine, the first gate alone is strict, and gates 0 and 1
have no strict gate two or more apart. None of the bounds below needs
it.

### The second part in the quoted form

Added 7 December 2026. The figures of `docs/pins.md` and the paper take
`sum_l (h)_l prod_{j<l} p_j Delta_l` for the second part. Until now no
theorem gave that form for a chain, and the proved bound at level 88 was
2^-87.98. `ChainFirst.lean` proves it, with `b l`, the chance of
`GateSetup.others` at gate `l`, in the place of `Delta_l`:

    chance  <=  A prod_j p_j  +  sum_{l < g} (g)_(l+1) (prod_{j < l} p_j) b_l.

**The argument, checked against the model. [machine-checked]**

1. A try that some admitted assignment passes either passes every gate
   by the construction, or has a first gate `l` that it passes by another
   signature (`Finset.min'` of the failing gates). The gates before `l`
   pass by the construction.
2. The construction's event at gate `j` is `hit`: `(ω (j + 1) - ω j) / k`
   is in `D`. It reads the difference of the two digests alone. The other
   signature's event at `l` is a pair event on the places `l` and
   `l + 1`. `chance_firstOther` peels gate `r` from the front. No other
   event of `firstOther _ _ l _ (r + 1)` reads its first place
   (`firstOther_update`), and for each value of the other places exactly
   `|D r|` of its values pass (`slice_hit_first`). So the chance is the
   product of the `|D j| / n` and the chance of the pair set. This is the
   task's bijection `(z_0 .. z_(l+1)) -> (d_0 .. d_(l-1), z_l, z_(l+1))`,
   taken one place at a time. Step 2 holds in the model: no event reads
   more than the task says.
3. The event depends on the assignment through the openings at gates
   `0 .. l` alone: an embedding `Fin (l + 1) ↪ Fin g` (`extendEmb`), of
   which there are `(g)_(l+1)`.

**The theorems.**

* `chain_party_le_first`: for a chain, over any set `S` of one-to-one
  assignments, with `S.card` in the place of `g!`.
* `chain_party_le_first_perms`: the same over every permutation, with
  `g!`. This is the boxed bound of the paper's appendix "Reusing hashes
  between neighboring positions".
* `chain_party_gates_first`, `chain_party_tries_first`: for the gates of
  the lock (`GateSetup`, with the digests of other types given) and for
  `q` tries, as `chain_party_gates_far` and `chain_party_tries_far`.
* `chain_party_pins_first`, `chain_party_pins_first_tries`: for the lock
  with pins, with `A = arrangements k T Ge 0 pool _`, as
  `chain_party_pins_far` and `chain_party_pins_far_tries`.
* The 9 new theorems rest on `propext`, `Classical.choice` and
  `Quot.sound` or fewer.

**As numbers. [computed, `check/pins_bound.py`]**

* At 54, 55, 56 and 59 bytes, `b` and the quoted `Delta` of
  `qsb2/predicate.py` agree to 0.001 bits: 2^-121.417, 2^-113.680,
  2^-106.001 and 2^-82.304.
* With them, the bound of `chain_party_pins_first` is the quoted figure
  to the second decimal at all nine rows of the table above.
* Its second part is 2^-102.76 at level 80, 2^-110.45 at 88 and
  2^-118.37 at 91, 22 bits or more below the first part.
* For level 88 the proved bound is now 2^-88.09, where
  `chain_party_pins_far` gave 2^-87.98.

The earlier forms fall short at the new levels:

* `chain_party_pins_far`, with the best choice of gates apart, has a
  second part of 2^-92.59 at eight positions. That is above the first
  part at levels 93 and 95, which it puts at 2^-91.94 and 2^-92.34. At
  the third profile it gives 2^-90.89, 0.53 bits short.
* `chain_party_pins`, with one gate apart, gives about 2^-83.5 at eight
  positions.

Only the quoted form gives every quoted figure.

* *Assumed:* A1 for the `h + 1` digests of the chain, as before. The
  rest is as in the section above.
* *Outside Lean:* the arithmetic of the table, done in Python with exact
  fractions, and the comparison of `b` with `Delta` there.

### Tags over groups, checked first, interleaved

Added 7 December 2026, for the candidate of `research/tagfirst/` on the
branch `pqai-btc-tagfirst` (commit 33dbd7b). It is not a lock of `qsb2/`.
One tag covers a group of two or three lookups. The group's indexes are
fetched once and joined into a number (`|w0 - w1|`, `w0 + w1 - w2` or
`w0 - w1 + w2`), which picks the tag's commitment out of the pool. The
tag is checked first, and the groups interleave. No existing theorem or
statement was changed.

| file | what it is |
|---|---|
| `TagFirst.lean` | signed numbers and contracts 7 and 8; the opcodes `OP_SUB`, `OP_ABS`, `OP_2DUP`, `OP_3DUP`, signed `OP_ADD` and `OP_RIPEMD160` (`IOp`); the program for any schedule; the walk and `tarrangements`; claim 1 |
| `TagFirstBytes.lean` | `tparse`, and the lock given as bytes |
| `TagFirstCases.lean` | claim 3, `tag_party` |
| `TagFirstChance.lean` | claim 4 |
| `TagLevel8.lean`, `TagLevel9.lean` | the two layouts of the README as bytes that the kernel checks, written by `check/tagfirst_instance.py` |
| `check/TagEmitCheck.lean`, `check/tagfirst_check.py` | the model against `ilock.script_of`; Lean's `tarrangements` against `isolve.count_forge` and `count.cc` |
| `check/tagfirst_bound.py` | the bound as numbers |
| `check/tagfirst_contracts_check.py` | contracts 7 and 8, and the stack effect of the new opcodes, on an unmodified node |
| `check/tagfirst_levels.py` | the candidate, read from a worktree of `pqai-btc-tagfirst` named by `QSB2_TAGFIRST_TREE`; test locks from a public label |

**The model. [machine-checked, as a model]** The model of `Script.lean`
reads numbers as naturals, which the picks of the earlier locks need and
the joins do not: `OP_SUB` can give a negative number that `OP_ADD` brings
back. The new opcodes are added in a layer of their own, `IOp`, as `POp`
was, and `Op`, `Env`, `parse` and `POp` are left as they are. Signed
numbers are a reading `IArith` given beside `Env`, under two new
contracts stated beside `Hash160Contract`:

* **Contract 7, `IntContract`.** `numOf` is the signed reading where it
  is not negative. An item of more than four bytes is no number. A number
  read is below `2^31` in absolute value. The item of `z` reads back as
  `z` when `|z| < 2^31`, and as no number otherwise. This is Bitcoin's
  `CScriptNum` with its limit of four bytes: an `OP_SUB` whose result
  needs five bytes pushes it, and the next arithmetic or `OP_ROLL`
  refuses it.
* **Contract 8, `DigestLengthContract`.** `OP_HASH160` and `OP_RIPEMD160`
  push 20 bytes.

Both are rules of consensus. **[assumed; checked on the node,
`check/tagfirst_contracts_check.py`]** 34 scripts on an unmodified
Bitcoin Core 28.1, block validity, every one as expected:

* `OP_HASH160` and `OP_RIPEMD160` of 0, 1, 20, 33 and 75 bytes give 20
  bytes, and not 21;
* a negative depth for `OP_ROLL` is refused;
* five bytes are no number for `OP_ADD`;
* an `OP_SUB` that gives 2^31 is refused by the next `OP_ADD`, and one
  that gives 2^31 - 2 is taken;
* signed results read back as themselves (`OP_NUMEQUAL`), and `OP_ABS`;
* `OP_2DUP`, `OP_3DUP` and `OP_SUB` have the stack effect that `istep`
  gives them.

The consensus library was not built on that machine.

`TStep` is one block of the picks: a fetch `<d> OP_ROLL`, a join, the
variable `OP_ROLL`, a tag's check `<d> OP_ROLL OP_RIPEMD160
OP_EQUALVERIFY`, an opening's check `<d> OP_PICK OP_HASH160
OP_EQUALVERIFY`. `genEvs` writes the blocks for any list of events as
`ilock.script_of` does. It keeps the same count: the copies above the pool,
the commitments left, and the witness items under the pool by name
(`TLabel`). A fixed depth is that count plus the item's place.

**Claim 1: what an accepted witness implies. [machine-checked]**
`tlock_sound`, from any witness, under contracts 5, 7 and 8, with the
pool's commitments of 20 bytes, none a key, all different:

* the witness is, by name, each group's tag, each gate's items
  `T A H B` and each position's index, laid out as `ilock.script_of` lays
  them out, and one last item;
* the walk of `ilock.run` (`twalkRun`) takes every event with the entries
  read by name. Position `p` gives `HASH160` of its opening and group `g`
  gives `RIPEMD160` of its tag. Each is an entry of the pool, taken once.
  So every lookup opens a commitment of the pool, the `h + G` commitments
  taken are different, and every tag's `RIPEMD160` is a pool commitment
  that no lookup takes. In the model that is what "the tag is `SHA256` of
  the opening of a pool commitment" can say. That `RIPEMD160` has no
  other preimage is A7;
* every join holds (`twalkJoins`): a group's indexes, read as numbers,
  join to the place of its tag's entry past the copies above the pool;
* every gate's conditions hold on its items, and the last item verifies
  under the fresh key.

**No pick takes an item from below the pool.** This is proved, where the
candidate's README says it is tried by tests. The argument has two parts:

* `evs_keep`: on any stack, each event takes at most one entry of the
  pool. A fixed fetch of an index that reads the pool gets 20 bytes, which
  are no number, so the join or the roll that uses it ends the run.
* `evs_honest`: either every event took an entry of the pool, or from
  some event on the pool keeps one more entry than the count. Then the
  drops leave a commitment on top, and the first gate ends the run
  (`nfirst_gate_fails`, contract 5).

Two steps had to be made precise:

1. A variable roll can land on a copy above the pool. The copy has at
   most four bytes, and the check after it compares it with a 20-byte
   digest. Contract 8 ends the run there.
2. A tag's fixed fetch must never read the pool, or it could take a
   commitment and make up for one taken from below. Every tag lies under
   the gates' items of all positions, which no pick removes. `TLock.ok`
   checks, for each schedule, that each tag is at least as many places
   under the pool as there are events (`twf`). The pool can exceed the
   count by at most one entry an event.

**A join that is negative or past the pool.**

* A negative join is no depth: `numOf` of a negative number is none under
  contract 7, and the roll ends the run (`grp_honest`).
* A join past the stack ends the run at the roll.
* A join past the pool but within the stack takes a witness item: the
  pool keeps an extra commitment, and the run ends in the first gate.
* A join that lands on a copy ends at the tag's check, by contract 8.

**What `tlock_sound` asks of the schedule.** `TLock.ok`, a value the
kernel computes for an instance:

* every join of a known kind, with as many lookups as copies;
* the tags far enough under the pool, as above;
* a copy on top for each lookup;
* each item fetched present under the pool, all different;
* no copy and only the gates' items left at the end;
* every copy's position looked up.

`TLock.cover`, which claim 3 also asks: every position is looked up once
and every group checked once.

**Claim 2: the arrangements. [definition]** `twalk` is the walk of
`ilock.run`, event by event. A group's tag takes its entry, and records
its place and the copies above the pool. A lookup takes its entry, and its
witness number is that entry's place plus the copies above the pool. At
the end every join is checked, as `run` checks it at the group's last
lookup. `tarrangements` counts the pairs of an order of the spend's
openings over the positions and an aim of its tags at the groups that the
walk accepts.

**Claim 3: a party with one spend. [machine-checked]** `tag_party`. A
spend showed `h` openings and `G` tags `Y`, and the party has `SHA256` of
each shown opening too. An accepted witness of its own is in one of six
cases. The first five are the hash events of `pin_party`:

1. an opening that is no committed opening but has the hash of one (A2);
2. a committed opening not shown, its tag not shown (A5);
3. a committed opening not shown, its tag shown (A6);
4. a tag the party does not have, with the `RIPEMD160` of one it has (A7);
5. a tag whose `RIPEMD160` is a commitment for which the party has
   neither opening nor tag (A7).

In the sixth, the openings are the shown ones in some order, every tag
is one of `Y`, and that order with that aim of the tags is accepted by
the walk, so `tarrangements` counts it. `count.cc` assumes this. Here it
is proved. A tag that is `SHA256` of a shown opening `O` opens
`HASH160(O)`, which a lookup also takes, and the walk takes each entry
once (contract 6).

**Claim 4: the bound. [machine-checked]** `chain_party_tag_first`,
`chain_party_tag_first_tries`. The admitted orders, as maps
(`admittedT`), number at most `tarrangements`, since each takes at least
one aim (`admittedT_card_le`). With the second part of `ChainFirst.lean`:

    chance  <=  A prod p_i  +  sum_{l < h} (h)_(l+1) (prod_{j<l} p_j) b_l,

for a spend that leaves `A` arrangements, and `q` times that for `q`
tries. `ofOrderN_mem_admittedT`: the order of a party's own witness in the
sixth case of `tag_party` is among them.

**The layouts as bytes. [machine-checked]** `TagLevel8.lean` and
`TagLevel9.lean` are written by `check/tagfirst_instance.py`. Each takes
`ilock.script_of`'s bytes through `irun.ILock`, at 33dbd7b, from the
public test label `'tagfirst check'`. Each test lock's secrets follow
from its label: test locks, never to be funded. In each:

* `bytes_eq`, `parse_eq`, `nodup`, `len20` and `chain` hold by
  `decide +kernel`; `bytes_eq` and `parse_eq` rest on no axiom;
* `ok` and `cover` hold by `decide +kernel`;
* `sound` is `tag_bytes_chain` for the bytes, for every witness.

| file | schedule | positions | commitments | lengths of `T` | script | the signer publishes when |
|---|---|---|---|---|---|---|
| `TagLevel8.lean` | `AlBllCllllf`, joins `232` | 8 | 113 | 56, 7 × 59 | 2,686 bytes, 201 operations | `A = 1` |
| `TagLevel9.lean` | `AllBllClflll`, joins `324` | 9 | 82 | 55, 8 × 59 | 2,036 bytes, 201 operations | `A <= 3` (or `A <= 5`) |

**Checked. [`check/tagfirst_check.py`]**

* **The bytes.** Both layouts, at their lengths and with every gate at
  59 bytes. The model's script is `ilock.script_of`'s byte for byte,
  `TLock.ok` and `TLock.cover` hold, the parser reads the bytes back, and
  each has 201 operations.
* **The arrangements.** Both schedules without their free lookup
  (`AlBllCllll 232`, `AllBllCllll 324`), on a pool of 16. The spends are
  those that `count.cc` draws with seed 7 (`std::mt19937_64`, reproduced
  in Python), each with the tags that `isolve.solve_tags` finds. For each
  spend, Lean's `tarrangements` is run by `TagEmitCheck.lean` and
  compared with `isolve.count_forge`. The histogram of Lean's counts is
  compared with the one `count.cc` prints itself, built with g++ from the
  worktree. In the run recorded here, 400 draws for each schedule, 11
  minutes in Lean's interpreter:
  * `AlBllCllll 232`: 11 spends with tags (389 draws had none).
    Lean's count equals `count_forge` on all 11, with counts from 2 to
    33.
  * `AllBllCllll 324`: 12 spends with tags. Lean equals `count_forge` on
    all 12, with counts from 26 to 122.
  * Both histograms, capped at 40, are `count.cc`'s.
  * Most draws on a pool of 16 leave the signer no tags, so the check
    has few spends: it confirms the definition and does not measure the
    shares. CI runs `--bytes` alone.

**As numbers. [computed, `check/tagfirst_bound.py`]** For the README's
rows, `A` at the cap: the first term is the README's figure at every row
(2^-80.00, 2^-88.00, 2^-96.00, 2^-104.00 for eight positions; 2^-93.42,
2^-100.68, 2^-101.42 for nine). The second part, which the README leaves
out, is 2^-102.94 to 2^-126.16, 17 bits or more below the first. So the
whole bound rounds to the first term.

* *Computed, not proved:* the share of draws that the signer keeps. The
  prompt quotes 32.2% for eight positions with `A = 1` and 13.8% for nine
  with `A <= 3`; the candidate's README gives 32.5% and 14.2% from its
  own runs. Also the head start, and the signer's tries. These are counts
  and simulations of `count.cc` and `isolve.py`, not theorems.
* *Assumed:* A1 for the `h + 1` digests of the chain; A2, A5, A6 and A7;
  contracts 1 to 3, 5 and 6; contracts 7 and 8 (new, checked on the
  node).
* *Outside Lean:* the composition of the cases with the chance, as for
  the pinned lock; the setup rule that a second number is used in one
  lock only; the arithmetic of the table.
* *Not tried:* the candidate on Bitcoin Core in this work. Its README
  reports the consensus library on whole locks at test lengths and on
  every forger order on a pool of 16.

### The levels of tags over groups (veilgets/test-pqsb-stuff)

Added 7 December 2026 on the branch `tagfirst-levels` of the test copy
`veilgets/test-pqsb-stuff`, where the candidate sits in
`pqai-btc-everything/implementation-app/research/tagfirst/` beside that
repository's `qsb2` (branch `tagfirst-import`). No existing theorem or
statement was changed.

* `TagFirstLevel64.lean` to `TagFirstLevel104.lean`: the thirteen locks
  of `research/tagfirst/levels/levels.json`, one for each target level,
  as bytes that the kernel checks, written by
  `check/tagfirst_instance.py --levels` from the public test label
  `'tagfirst check'`. Schedules `AllBlCllllf 422` and `AlBllCllllf 224`
  (8 positions, 113 commitments) and `AllBlClllllf 424` (9 positions, 82
  commitments). **[machine-checked]** In each, `bytes_eq`, `parse_eq`,
  `nodup`, `len20`, `chain`, `shape`, `ok`, `cover` and `sound`, as in
  `TagLevel8.lean`; `lake build` passes with them, and `Axioms.lean`
  prints their axioms: none for the first six, `propext` and `Quot.sound`
  for `ok`, the three for `cover` and `sound`.
* `TagFirstNear64.lean`, `72`, `77`, `79`, `85`, `87` and `93`: the seven
  locks of `research/tagfirst/levels/near.json` (the lock with the fewest
  signer's tries within half a bit of each shipped level) that are not
  already level locks, written by `check/tagfirst_instance.py --near`.
  **[machine-checked]** The same nine theorems, with the same axioms;
  `check/tagfirst_check.py --bytes --near` puts their bytes through part 1.
* `check/tagfirst_levels.py` reads that tree by default and checks the
  builder's files by their git blob ids on `tagfirst-import`, in place of
  a worktree at 33dbd7b. `check/tagfirst_check.py --levels` adds the
  level locks to part 1 and their schedules to part 2.
  `check/tagfirst_contracts_check.py` uses that repository's `qsb2` for
  the scripts, the transactions, the consensus library and the node.
* The levels themselves, what was counted, measured and estimated, are
  in `research/tagfirst/levels/README.md` there.
* Since then that repository's `qsb2/p2wsh_tags.py` makes the ten locks
  nearest the levels of the lock with pins as SegWit PQSB's lock
  (`docs/tags.md` there). **[tested, not proved]** Its `tests/tags.py`
  builds the test lock of each level with that module and finds its
  bytes in the level's file here: `TagFirstNear64`, `72`, `77`, `79`,
  `85`, `87`, `93`, and `TagFirstLevel79`, `87` and `95` for levels 80,
  88 and 95. Nothing in Lean refers to that module.

### Search hints

Added 7 December 2026, for `research/search-hints.md` on the branch
`pqai-btc-tagfirst` (33dbd7b). The note proposes to publish the high part
of every scalar, `s >> G`, so that the search needs no secret. `G` is 179
to 203 bits for strict lengths of 53 to 56 bytes. No existing theorem or
statement was changed. `Hints.lean` has the two lemmas below.

**1. What uses the secrecy of an opening that a spend does not show.**
No theorem of this project takes that secrecy as a hypothesis. It
enters only through these assumptions of `gate-argument.md` and of this
README:

| assumption | what it says | where it is used here |
|---|---|---|
| A4 | among the setup's conditions: `k` and `s0` secret until the spend | Lemmas 1 and 2 and Theorem 2 of `gate-argument.md`; here only through the setup rule (`InRange`, `Apart`), which asks nothing about secrecy |
| A5 | each `s0` uniform among 2^200 values of its own, and which entry has which range secret | case 2 of `pool_cases`, `pin_party` and `tag_party` (a committed opening not shown, its tag not shown); `chance_hidden_le` |
| A6 | from the tag `SHA256(O)` and the commitment `HASH160(O)` of an opening not shown, no one finds `O` | case 3 of `pin_party` and `tag_party` |
| `docs/security.md` | every opening has more than 2^200 values of its own | the security figures of the builder's branch |

A2 (no second preimage of `HASH160`) and A7 (no preimage of `RIPEMD160`
for a commitment, or second preimage of a shown tag) are about the
hashes and not about a hidden opening. A1 is about the digests.

**2. Restated for a party that also has the high part of every
scalar.**

* **A4 and A5** do not hold as stated: the hints show which entry has
  which range, and each `s0` has 2^G values left, not 2^200. Restated as
  A5_G: given its hint, each `s0` is uniform among the 2^G values of the
  hint's range. A4 keeps its conditions on the setup but not its
  secrecy.
* **A6** restated as A6_G: from `SHA256(O)`, `HASH160(O)` and the high
  part of `O`'s scalar, no one finds `O`.
* **The theorems that go through unchanged.**
  * Every theorem of the script: `pinlock_sound`, `tlock_sound` and the
    others.
  * The counts: `arrangements_eq`, `tarrangements`.
  * The cases, `pin_party` and `tag_party`: they state the hash events
    as events and bound nothing about them.
  * The chance bounds `chain_party_*`, which hold for every value of the
    shown openings and every placement of the windows. Hints for the
    other entries tell a forger where those windows are, and the bounds
    do not use their secrecy.
  * The owner's counts `chain_owner_exact` and the banked bounds, which
    ask the setup rule, `InRange` and `Apart`. These now follow from the
    hints (`inRange_of_hint`, `hints_apart`).
* **The one that changes.** `chance_hidden_le` counts a hidden opening's
  values as a uniform draw over the cells left and `S` offsets. With
  hints the cell is known and the offset's high part too.
  `chance_hidden_hint_le` is the same theorem with one cell and
  `S = 2^G`: a set of `q` guesses is right with chance at most `q / 2^G`.
  [machine-checked]

**3. The two lemmas. [machine-checked]**

* `apart_of_hints`, `hints_apart`: if two high parts, times `2^G`, are
  `2L + 2^G` apart, the scalars are more than `2L` apart (`Apart L`).
  `inRange_of_hint`: if the hint's range lies past `L` and twice its top,
  with `2L`, is below `n`, the scalar is `InRange L`. So the setup rule,
  windows pairwise apart, follows from the same rule on the high parts
  with a margin of `2^G`, and anyone with the hints can check it.
* `hint_range`: let `t = d + e s` with `e = ±1`, and fold it to its
  distance from 0 modulo `N`, `min(t, N - t)`. Suppose that this folded
  value lies in `[a, L]` at both ends of `[lo, hi]` and differs between
  the ends by `hi - lo`, so there is no fold between them. Then it lies
  in `[a, L]` for every `s` of `[lo, hi]`. The proof: the folded value
  moves by at most one a step (`fold_step`, `lip_le`), so a difference of
  the full width forces it to run straight between the ends
  (`between_of_tight`). `hint_exact` is the same in the model's terms,
  no `Near L'` and `Near L` (`near_iff_fold`), which is "`T` has exactly
  `D` bytes".
* This is the test `hint_sign` of `research/hints/hint_search.py` makes,
  read as data:
  * `ends = [(d + e * lo) % N, (d + e * hi) % N]`;
  * `us = [min(t, N - t) for t in ends]`;
  * accept when both lie in `[a, L] = predicate.bounds(D)` and
    `|us[0] - us[1]| == hi - lo`;
  * with `lo = hint << G` and `hi = ((hint + 1) << G) - 1`.

  So a position that `hint_sign` accepts passes at exactly `D` bytes for
  every scalar with that hint. That `predicate.bounds(D)` gives `a` one
  past the limit of `D - 1` bytes is read from the code, not proved.

**4. What the model cannot state.**

* **How many values an opening has left for a party.** The model has no
  distribution over the secrets but the one of `chance_hidden_le`, and
  no notion of what a party knows. It can count the scalars with a given
  hint (2^G). It cannot say that the party's uncertainty is that count.
* **What guessing an opening costs.** There is no model of computation.
  A candidate low part is tested against a 160-bit commitment. Whether
  the cost is 2^G evaluations, a generic preimage of `HASH160` at about
  2^160, or a quantum search at about 2^(G/2) (2^90 to 2^101) is outside
  Lean. As arithmetic, not proved: since `G >= 179 > 160`, finding the
  opening by its low part costs more than a generic preimage of the
  commitment, which A2 already rules out.

### The paper's SegWit statements

The paper is `Paper/introspection-pqsb.tex` of `EspressoSystems/PQSB`,
read at its branch `qsb-citation` (commit 29df194): the section
"PQSB-segwit" and its appendices. Its own appendix names a separate Lean
project, `pqsb-lean`, which models entries as indices and does not model
Script. The table below maps the paper's statements to this project.

| the paper's statement | where | Lean theorem here | status |
|---|---|---|---|
| Lemma "Relaxed predicate": `p_acc ≤ p_D + Delta_D` for one gate | §"The relaxed ECDSA predicate", Appendix "Soundness of the relaxed predicate" | `GateSetup.upper_eq`, `chance_otherGiven_le`, `gate_chance_w`, `secp_gate_count_w` | proved, with `GateSetup.others` for `Delta_D`; the two are the same number at 54 to 59 bytes [computed] |
| The values of `p_D` and `Delta_D` at 54 to 59 bytes | Appendix "Soundness of the relaxed predicate" | `card_passAll`, `lenBoundW_21_58`, `lenBoundW_21_59`, `width_covers_55` | the lengths proved; the values computed (`noclamp_bound.py`, `pins_bound.py`) |
| The chained bound `h! prod p + sum (h)_l prod_{j<l} p_j Delta_l` | §"The relaxed ECDSA predicate", Appendix "Reusing hashes between neighboring positions" | `chain_party_le_first_perms` | proved, with `b` for `Delta` |
| Its argument: all distance tests pass, or a first position uses an exceptional pair; the map `(z_0 .. z_l) -> (d_1 .. d_(l-1), z_(l-1), z_l)` makes the two independent | the same appendix | `chain_party_le_first`, `chance_firstOther` | proved |
| With `mu` arrangements in the place of `h!`: `alpha ≤ mu prod p + sum (h)_l prod p_j Delta_l` | §"Resources, signing and forging", the same appendix | `chain_party_pins_first`, with `A` the arrangements of the released spend | proved for `A`. That a released spend has `A ≤ mu` is the signer's rule, enforced by `PinLock.witness` and not by Lean |
| `(Q + 1) alpha` over `Q` tries | §"Resources, signing and forging" | `chain_party_pins_first_tries` (`q` times the bound) | proved for `q` tries; the composition with Theorem "One-time unforgeability in Script" is not done here |
| The pool rule and its selection argument: only the `h + c` variable rolls remove originals, every accepting execution removes `h + c` distinct ones, and `m = 5h + c + 1` | Appendix "PQSB-segwit implementation", which says "This argument is not machine-checked" | `pinlock_sound`, `ppicks_from_any`, `pinRun_perm`, `nfirst_gate_fails`, and `pin_bytes_chain` for bytes | proved in this project's model of Script, under contracts 4 and 5 |
| A pin can be met only with a shown tag, and a forger's witness uses the shown openings in an admitted order | §"Step 2: pins" | `pin_party` | proved, with the hash events of A2, A5, A6 and A7 as cases |
| The arrangements: `(h - c)!` times the ways to fill the pinned positions, so at least `(h - c)!` | §"Step 2: pins" | `arrangements_eq`, `arrangements_ge` | proved |
| Proposition "Commit-and-reveal signatures" with the two-link chain | §"Change 2: a malleable multi-time signature" | none | not here: A2, A5, A6 and A7 stay assumptions. The paper lists it as not formalized |
| Resources: `16h + 6c + ceil((N - h - c) / 2)` operations, so `N ≤ 402 - 31h - 11c` | §"Resources, signing and forging" | none | not proved as a formula. For each of the nine layouts, the 201 operations are counted on the model's words and on the node [checked] |
| `W = prod (N - 3i + 2) prod (N - c - l + 1)`, `theta ≈ f W prod a_l`, `Q_nonce` | §"Resources, signing and forging" | none | not here; computed (`pins_bound.py`, `PinLock.owner_tries`), with `f` simulated |
| Row 80.09: `h = 9`, `N = 79`, `c = 4`, `mu = 120`, 56 and 8 × 59, 1,985 bytes | Table "Parameter choices" | `PinLevel80.sound`, `.shape`, `.valid` | the script of a test lock of this layout as bytes [machine-checked]; the target 2^-80.09 from `chain_party_pins_first` [computed] |
| Row 88.09: the same with 55 bytes | the same | `PinLevel88.*` | as row 80.09; target 2^-88.09 |
| Row 91.42: `h = 8`, `N = 110`, `c = 4`, `mu = 24`, 54 and 7 × 59, 2,629 bytes | the same | `PinLevel91.*` | as row 80.09; target 2^-91.42. The paper lists "the script size of the 91-bit lock" as not formalized; here the 2,629 bytes of a test lock of that layout are kernel-checked |
| The two terms: 2^-88.09 and 2^-110.45, 2^-80.09 and 2^-102.76, 2^-91.42 and 2^-118.37 | §"Instantiation", the appendix | the two parts of `chain_party_pins_first` | computed, to the second decimal |
| The mainnet spends at 88 and 91 bits | §"Implementation and measured search times" | `pins_mainnet_check.py`, against the model | checked: accepted by the model, with 120 and 24 arrangements by Lean's `arrangements` |
| `Q_nonce`, the times, and `f ≈ 0.95` and `0.98` | Table, §"Instantiation" | none | computed and simulated, not proved |

## What had to change

1. **S9 and S10: the count is `2L`, not `2L + 1`.** Of the `2L + 1`
   values of `(Y - X) / k` within `L` of `-e s0`, one is `-e s0` itself.
   There `t = 0`, and `(r0, 0)` is no signature. So an opening passes for
   `4L` values, and `m` openings for `m · 4L`, not `m (4L + 2)`. Both
   counts are proved: `card_nearSet` is `2L + 1`, `card_passSet` is `2L`.
   `gate-argument.md` already has `4L / n` in `P_int`, so no figure
   changes.
2. **S5 and S7 need `n ≠ 2`.** Both conclude "`σ = ρ`" or "`σ = -ρ`" from
   `(σ ± ρ) s0 k = 0`, which needs `2 ≠ 0`. True on secp256k1. It is a
   hypothesis outside the brief's list.
3. **S7 is stated for any two nonce points.** The brief has the cases
   `ν1 = ν2` and `ν1 = -ν2`. Those are all when at most two points have
   the first number `n - r0`. The brief does not assume that. The Lean
   statement gives what holds always: each check names one value of
   `X + Y`, and nothing else is fixed. The brief's two cases follow as
   its third and fourth conclusions. S11 then needs no hypothesis on
   `λ(n - r0)`: the bound has `λ(-r0)^2 · n` for each `s`. On secp256k1,
   `λ(n - r0) <= 2` holds anyway for a 30-byte `r0`, since
   `n - r0 > 2^255 > p - n`.
4. **S11: no separate term for `X = Y` or `X + Y = 0`.** With first
   number `r0` and `X = Y`, the only other signature is the opening or
   its negative (S5), and the range of `s0` puts both over the limit. So
   within the limit, a `T` with first number `r0` passes exactly for the
   intended pairs (`intended_of_passes_r0`). The pairs with `X + Y = 0`
   are inside the term for `r = -r0`.
5. **S11 for another type counts four digests.** S8 fixes `(X', Y')` for
   given `(X, Y)`, so the set is `n^2` out of `n^4`, not a set of pairs.

After the first review, 27 November 2026. The task was the three steps
of `multisig/research/gate-review-1.md` §3 and some smaller items.

6. **The number round trip, and with it three existing theorems.** The
   task asked to limit `Env.numOf_ofNum` to the numbers that occur. It
   now holds for numbers below 2^31 only. Two things had to follow.
   `OP_SIZE` fails in the model on an item of 2^31 bytes or more, since
   the length of such an item is a number the model can no longer read
   back. And the theorems about scripts take the numbers that the
   script pushes to be below 2^31: `gateScript_accepts_iff`,
   `gateScript_sound` and `gateScript_txPass2` have the new hypothesis
   `cap < 2^31`, `run_pickOps` has `m < 2^31`, and `TightGate.run_ops`
   and `lock_accepts_iff` take `TightGate.Sized` where they took "the
   table is not empty". Each is the same statement about fewer scripts
   and for more environments. No script of 10,000 bytes is left out.
7. **Step 2c: the count is not the bound.** The task asked for a bound
   on producing another usable opening, over the cells that remain and
   the 2^200 values of a cell. That count is proved
   (`card_cellValues`, `chance_hidden_le`), and it bounds one thing:
   naming a committed hidden opening without the script. It is not a
   bound on producing a usable opening. The script shows the hash of
   every hidden opening, so candidates can be tested, and the
   candidates are more than 2^160, so most that match are other
   preimages. With `k` disclosed those are usable too. The limit is
   then `HASH160`, an assumption, at 160 bits less the size of the
   table. `gate-argument.md` §7c states the two together and claims no
   more.
8. **Step 3: the theorem is about a sequence of draws.** The task
   asked for the union bound under the model in which a new preimage
   gives a fresh uniform digest. `lock_chance_tries` is proved for an
   outcome that is one independent uniform draw for each try. The step
   from a random function, evaluated at new preimages one after the
   other, to that sequence is not in Lean. In the other direction the
   theorem is stronger than asked: only the digests of the opening's
   type have to be new (`gate_chance_given`), and what a try has to hit
   may depend on every other try.
9. **The axioms line.** Nine of the new theorems rest on fewer than
   Lean's three axioms, most on `propext` and `Quot.sound`. The build
   check asked for exactly the three and now accepts any of them and
   nothing else.

**Not done from that task.** The exact count `4L (n - 2)` of intended
pairs with keys that are points is not proved in Lean. `gate_count_strict`
has `4L n - 4n` as the lower bound. The exact figure is confirmed on
the curve of order 67 by `check/review_counts.py`, 780 against 804. A
quantum bound for repeated tries was left open, as asked.

## What this says about A4

* **The range of `s0` can be weaker.** `L < s0 < n/2 - L` is enough for
  S9, S10 and S11 (`InRange`: `L < s0` and `2 s0 + 2L < n`). The
  construction's `2L < s0 < n/2 - 2L` implies it
  (`inRange_of_construction`). Whether `L < s0` is needed was not
  proved. It is what puts the opening itself over the limit.
* **"More than `2L` apart" cannot be weaker.** Two openings exactly `2L`
  apart share a value (`check/model_check.py`).
* **`r0 >= p - n` is used for soundness only.** S2, S5 and S11 need it,
  through `OnlyPair`. S4 does not: the preparing party's spend is valid
  for any `r0`.
* **That `r0` has exactly 30 bytes** is used only to turn bytes into
  `L` (`sigLen_le_iff`, `shortSigs_r0`). The count is proved for any set
  `W` that agrees with `L` at `r0`.
* **Any byte length from 18 to 32 does** (`Width.lean`). With 21 bytes
  and limits of 58 and 59, the limits `L` are those of 67 and 68 with
  30, and the count of the other signatures falls from 2^-19.7 and
  2^-12.0 to 2^-90.2 and 2^-82.3.
* **Not used by any statement here: that the scalar is unknown.** The
  scalar `(n + 1) / 2`, public and the same for every lock, meets every
  hypothesis on a scalar (`half_setup`). What a commitment then hides
  is the second number alone. §6 of `gate-private-choices.md`, "The
  short first number and the chain of §4k", part D, lists every place
  that names the scalar.
* **Not used by any of S1 to S11:** a fresh `k` for every gate, `k` and
  `s0` secret, one spend per lock. They belong to A2 and to what a lock
  of several gates adds up to, which are outside this proof. Discrete
  logarithms appear nowhere.

## Where the model differs from Bitcoin

* **The identity as a key.** The model's `Verify` lets the key be the
  identity, as the brief's definition does. Bitcoin has no encoding for
  it. The upper bounds of S5 to S11 count at least what Bitcoin accepts,
  so they stand. S4 does not transfer as written: on Bitcoin the
  preparing party's spend also needs `a ≠ 0` and `b ≠ 0`. `Strict.lean`
  has the checks with keys that are points. The owner's spend passes
  them exactly when `X ≠ e s0 k`, `Y ≠ -e s0 k` and `t ≠ 0`
  (`owner_passes_strict_iff`), and the count loses at most `4n` pairs
  below (`gate_count_strict`). `gate_lock.py` tests the two conditions
  before it calls a gate passed.
* **One digest `X`.** The brief's gate has no slot. The gate of
  `gate-argument.md` §3 chooses between two `OP_CODESEPARATOR`.
  `gate_chance_two_digests` covers it by a union bound.
* **The script.** The stack, `OP_SIZE` and `OP_CODESEPARATOR` are
  modelled in `Script.lean`. The digest of BIP 143 and the parsing of
  bytes are parameters of that model.
* **Limits.** The model has no limit on the number of stack items, on
  the size of an item, on the size of a script or on its number of
  opcodes. Bitcoin refuses a witness of more than 1,000 items or with
  an item over 520 bytes, a script over 10,000 bytes and one with more
  than 201 opcodes that are not pushes. So the model accepts at least
  what Bitcoin accepts, which is the direction that soundness needs.
* **Negative numbers.** The model's numbers are natural numbers. An
  item that Bitcoin reads as a negative number has no value in the
  model. In a gate lock the one number that a witness supplies is the
  index, and `OP_ROLL` refuses a negative one on Bitcoin, so the
  verdicts agree (`check/banked_model_check.py`, the row "index
  negative").

## The bound as numbers

**[computed, `check/bound.py`]** For secp256k1, with `W` counted exactly
by byte lengths, `λ(r) <= 2` for `r >= p - n` and `λ(r) <= 4` below, 256
types. Both bounds on `λ` are proved from `FirstCoord`
(`FirstCoord.lam_le_two`, `FirstCoord.lam_le_four`). The division and
the sums are not in Lean.

| `cap` | intended | others, type of `H` | of which `r = n - r0` | others, other types | all others | others / intended |
|---|---|---|---|---|---|---|
| 65 | 2^-31.000 | 2^-43.194 | 2^-53.000 | 2^-35.202 | 2^-35.196 | 5.46 % |
| 66 | 2^-23.000 | 2^-35.416 | 2^-45.000 | 2^-27.424 | 2^-27.418 | 4.68 % |
| 67 | 2^-15.000 | 2^-27.678 | 2^-37.000 | 2^-19.686 | 2^-19.680 | 3.90 % |
| 68 | 2^-7.000 | 2^-19.999 | 2^-29.000 | 2^-12.007 | 2^-12.001 | 3.12 % |

The chance that a transaction passes a gate with one opening, under A1:

| `cap` | one digest `X`: at least | at most | two digests `X`: at least | at most |
|---|---|---|---|---|
| 65 | 2^-31.000 | 2^-30.923 | 2^-30.000 | 2^-29.923 |
| 66 | 2^-23.000 | 2^-22.934 | 2^-22.000 | 2^-21.934 |
| 67 | 2^-15.000 | 2^-14.945 | 2^-14.000 | 2^-13.945 |
| 68 | 2^-7.000 | 2^-6.956 | 2^-6.006 | 2^-5.961 |

The rows for 67 and 68 bytes with two digests agree with the table of
`gate-argument.md` Lemma 3: 2^-13.945 and 2^-5.961. The rows for 65 and
66 bytes are new.

## What was checked, and how

* **[machine-checked]** S1 to S11 as listed above, for every prime `n`
  and every first-number map with the stated properties.
* **[machine-checked]** The hypotheses can all hold at once
  (`Model.lean`): with the square of the scalar as first number, every
  `R0` has exactly one pair of points, and `gate_count` is applied for
  `n = 67`.
* **[enumeration, `check/model_check.py`]** On `y^2 = x^3 + 7` over the
  field of 79 elements, group order 67, with points and not with the
  formulas, for four openings, among them one with `λ(n - r0) = 4`: the
  opening verifies under exactly the two keys of S2 for every digest.
  `2L` values pass for each sign, and the two sets do not meet. The
  intended pairs are `n · 4L = 804`, all of them pass, and the number of
  pairs that pass is inside the bound of `gate_count`: 1,669 to 3,637
  against bounds of 2,532 to 29,604. This tests that the Lean
  definitions describe ECDSA on a curve, which a proof cannot show.
* **[consistent with the node runs]** The refused spends of
  `gate-argument.md` §7, in the model: a `T` one byte over the limit is
  not in `W`, whatever its checks (`not_short_of_long`). Exchanged keys
  do not fit the opening except for `X = Y` and one more value of
  `Y - X` (`exchanged_keys`). A changed output changes `X` and `Y`, and
  the old `T = (r0, s)` passes only if the new `(Y - X) / k` is one of
  the four values `±s ± s0` (S5). Another
  first number passes for one pair of digests (S6), another type for one
  `(X', Y')` (S8).
* **[unmodified node, `check/script_model_check.py`]** The right-hand
  side of `gateScript_accepts_iff`, with parsing as consensus has it
  and code of its own for it, against Bitcoin Core 28.1 asked for block
  validity only: 3,000 witnesses of a gate with a limit of 68 bytes, 624
  accepted and 2,376 refused by the node, and the model agrees on every
  one. Accepted: the owner's spend with keys in the three encodings,
  and with a slot item of another form and the same truth value.
  Refused, each from 50 to 600 times: a `T` one or more bytes too long
  with all four checks valid, the other form of `T`, keys exchanged, a
  key replaced, a key that is no point, the type byte changed, the slot
  flipped, a padded encoding, another opening, either number of `T`
  replaced, an item more or less, an output changed. This tests the
  model's opcodes and its reading of the consensus rules for the cases
  tried. It is one gate with one opening, not a table.
* **[unmodified node and consensus library,
  `multisig/research/scripts/gate_rules_check.py`]** The same for the
  gate lock in its current form, with tables in four banks, limits of
  65 to 68 bytes and openings of type `ALL` and `SINGLE`:
  `gate-argument.md` §7b has the cases and the list of rules.
* **[counted, `check/banked_model_check.py`, part 1]** The script that
  `Emit.lean` writes out against the script of `gate_lock.py`:
  `check/EmitCheck.lean` runs the Lean definitions on a description of
  each lock and prints the bytes, the positions of the separators and
  the opcodes. For 186 locks, with 1 to 5 gates, 1, 2, 3, 4, 5, 6, 7, 8
  and 16 banks, 1 to 300 openings a bank, limits of 65 to 68 bytes,
  mixed limits, and with and without padding, the bytes and all
  positions are the same. Scripts of 85 to 8,690 bytes.
* **[unmodified node and consensus library,
  `check/banked_model_check.py`, part 2]** The model's verdict against
  Bitcoin Core 28.1, for eight of those locks: one gate with one bank of
  one opening; two gates with limits 68 and 67; three gates with four
  banks of 31 and padding; two gates with limits 66 and 68 and openings
  of type `SINGLE`; eight banks of 17; three banks of 127; two banks of
  200; one bank of 300. 1,566 witnesses, 424 accepted and 1,142 refused
  by the node, and the model, the node, the consensus library and the
  predicate of `gate_rules_check.py` agree on every one. The model is
  the opcodes that Lean printed, run by an interpreter written in Python
  from `stepOp`, `Bank.select` and `runGates`. That interpreter is not
  Lean: the comparison ties Bitcoin Core to a transcription of the
  model.
* **[enumeration, `check/review_counts.py`]** The two counts of the
  first review, on the curve of order 67. Signatures with two different
  first numbers other than `r0` pass for one pair of digests: with the
  second opening and second numbers of at most 1, 2 and 3, that holds
  for 88, 146 and 188 of 4,356 pairs. The review's figure of 52 is met
  by two readings, exactly two other first numbers with second numbers
  of at most 2, and two for one pair of keys with second numbers of at
  most 1. The review does not say which it used. The intended pairs for
  `L = 3` with an opening in range: 804, of which 780 have two keys
  that are points, by the formulas and by trying every pair of keys on
  the curve. Both are `4L n` and `4L (n - 2)`, as the review says.
* **Not done:** SHA-256 and the digest as a number; a run of the Lean
  preimage against Bitcoin Core; a proof that secp256k1 satisfies
  `FirstCoord`; a proof that `gate_lock.py` emits the bytes of
  `Emit.lean` for every lock; a reading of the new definitions by
  anyone but their author; a reading of any of it by a person; any test
  of A1.

## A second reading of the definitions

**[review, 27 November 2026]** A second session of the same model was
given the Lean definitions and asked to compare them with what Bitcoin
does, without the author's notes. It read libsecp256k1 (`ecdsa_impl.h`,
`secp256k1.c`, `group_impl.h`), Bitcoin Core 28.1 (`interpreter.cpp`,
`pubkey.cpp`, `validation.cpp`, `policy.h`) and BIPs 66, 143 and 146. It
found no definition that would make a theorem false about Bitcoin's
consensus rules. This is not a review by a person.

What it confirmed against the sources:

* **`Verify`.** Zero `r` or `s` is refused, and a value of `n` or more
  is refused and not reduced. The nonce point at infinity is refused.
  The comparison accepts `x(N) = r` or `x(N) = r + n`, which is
  `x(N) mod n = r`. The digest is reduced modulo `n`, and a digest of
  zero is allowed. Core replaces a high `s` by `n - s` before it
  verifies. That leaves the accepted set as it is because a point and
  its negative have the same first number: `verify_neg_s`, added after
  the reading. So `Verify` is Bitcoin's check only for such a first
  number.
* **`sigLen`.** It is the length `OP_SIZE` sees for a strictly encoded
  signature with its type byte, checked against an encoder of its own at
  every byte boundary and on 100,000 random values. The largest is 73
  bytes, Core's own cap.
* **Keys.** By consensus a P2WSH script takes compressed, uncompressed
  and hybrid keys. Only relay policy asks for compressed ones. They are
  encodings of the same points. No encoding gives the identity, so
  `PassesStrict` leaves nothing out.
* **Digests.** In SegWit v0 the digest takes in the script from the last
  `OP_CODESEPARATOR` that ran, the type byte and fields of the
  transaction. No signature and no witness item enters it. All 256 type
  bytes are accepted by consensus, each with its own digest.
* **One signature, one `(r, s)`.** With BIP 66 active the bytes of a
  signature and the triple `(r, s, type)` correspond one to one. Under
  the repository's `lax` rule they do not.

What it found, and what was done:

* **A spender can hold `(X', Y')` fixed.** A `T` of type
  `NONE|ANYONECANPAY` ignores the outputs. The count for all four
  digests together did not cover a spender who varies only `(X, Y)`.
  Now proved: `card_otherType_fixed_X'Y'_le`, above.
* **The script has two digests `X` and a table, the model one of each.**
  Now `gate_chance_two_digests` and `Lock.lean`.
* **The hash in front of an opening.** The model takes `H` as given. That
  only the committed `H` can be shown is A2, on a 160-bit hash with as
  many targets as the table has entries. Not modelled.
* **A limit of 69 bytes or more makes the theorems empty:** `L` is then
  above `n / 2` and no `s0` is in range. 65 to 68 are fine.
* **Not shown in Lean to hold together:** `FirstCoord`, the byte limit of
  the script and a first number of 30 bytes. `Model.lean` meets the
  hypotheses of `gate_count` with a toy first number. On secp256k1 they
  hold together in practice, since the script finds such an `r0`.
