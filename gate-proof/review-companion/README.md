# From a gate proof to a payout proof

27 November 2026 · Companion to the reviewed `gate-lock-review.zip`

## What is now established

**An arbitrary stack in the banked gate model.** `bankedLockSound` in `GatePayout.lean` begins with any stack of byte strings. Each gate starts at its first separator, executes a tree of bank selectors and hash pushes, then executes the shared table pick, length check and crossed signature checks. An arbitrary number of gates is followed by the final key check. For every successful run, Lean recovers a deterministic row of the witness trace for each gate. Each row gives the actual bank, opening, index, keys and signature from that stack. For each row, one of these holds:

1. The opening bytes equal the specified disclosed opening, and this gate's digest profile belongs to `txPass` with the gate's actual cap and that opening's signature type. This is the event bounded by the original `gate_chance` theorem under its setup and uniformity hypotheses.
2. The supplied opening bytes differ, their HASH160 matches an entry of the selected bank, and the gate checks succeed. Given a setup record of the genuine opening bytes for each entry, direct comparison distinguishes a genuine different entry from a different preimage for that commitment.

The proof assumes each bank in one gate has the same positive width, the specified disclosed opening parses as stated, and the length of a parsed valid signature equals its encoded length. It uses no uniqueness or hardness premise for HASH160. The result even covers VM runs that reach the end with a false final item. Actual acceptance, which requires a true final item, is a subset. It says nothing about an owner's success rate.

**Changing a payout with ALL openings.** Define a changed payout as a change in the serialized ordered output vector, including amounts and destination scripts. The `payoutChange` lemma proves a property of the BIP 143 byte layout. For two different serialized output vectors, either their outer ALL signing preimages differ or the two vectors collide under the inner output hash. The argument uses the fixed position of the 32-byte `hashOutputs` field immediately before the eight bytes of locktime and sighash type. It permits different prefixes and locktimes. The result concerns the preimages being fed to the outer hash. Hashing and reduction to a scalar remain separate steps. [BIP 143](https://bips.dev/143/)

**Byte-layout checks.** An independent reader parses the tight witnessScript bytes and extracts every bank and selector path, cap, separator position and final key. I compared it with the assembly block and table methods extracted unchanged from the supplied Python emitter. Thirty layouts agreed, covering one and four gates, one through five banks, and widths 1, 16 and 28. For four gates with four banks of 28 entries, the script was 9,663 bytes. The pairs of offsets immediately after the separators were (1, 2405), (2408, 4812), (4815, 7219) and (7222, 9626). Offsets count from zero in that script. The tests used fixture opening material and local standard push encoders because the repository's complete setup and encoding helpers are absent from the submission. They check script assembly and offsets, not node acceptance.

**Supported form.** This is the gate-only P2WSH layout with one X position, tight checks, no optional padding and a compressed final key in the byte reader. The Lean statement works for arbitrary branch trees of equal-width leaves within each gate. Script number decoding, signature parsing, curve verification and the digest oracle inherit the original VM's scope. `check_script.py` is a layout reader; its success alone certifies neither consensus validity nor the integrity of the openings. A script hash should also be compared with the funded output’s witness program when reviewing a real instance.

## What would settle the remaining claims

1. **Tie the exact Bitcoin bytes to the model.** Export the actual witnessScript hex, the funding output, the intended opening type and a valid test spend for a specific configuration. Compare the script SHA-256 to the witness program, then run the byte reader. Compare its gate traces and separator offsets with a Bitcoin Core interpreter on the same script, using consensus flags. The formal follow-up is a one-way refinement: every consensus-accepted witness for a recognized byte template produces a successful run of this banked VM at the extracted offsets and with the same signature checks. This includes real numeric decoding and verification that `scriptCode` is taken from the serialized bytes at those offsets. Differential tests can validate that implementation work. A finite test suite cannot establish a universal statement about all witnesses.

2. **Define what somebody had time to query.** Fix the spent outpoint, public setup information, the disclosed spend and which change counts as a redirected payout. Record SHA-256 inputs queried before and after disclosure. Equal signing inputs reuse the same answer. Different gates in a fixed script have different-length suffixes, and different signature types are encoded in the signing input. Across transactions, compare the actual serialized fields. The ALL lemma rules out equality with the shown payout’s ALL signing input, subject to the inner hash collision exception. It does not rule out a prior query for the alternative payout itself. Treat repeated inputs, reused partial profiles, inner/outer queries and other signature types consistently. For SINGLE openings, first define the protected indexed output and its existence. A whole-output-vector change can leave a SINGLE input unchanged. [BIP 143](https://bips.dev/143/)

3. **Prove a success bound for that experiment.** For classical search, if each of q candidate evaluations has conditional success probability at most p after accounting for the entire history, success in any evaluation has probability at most min(1, qp). The published gate product supplies p for the independent-profile case. Establish when the actual query experiment satisfies that condition, how partial queries are charged, and how to bound access to additional openings. A quantum claim needs its own oracle-query model and resource bound. Neither a passing test nor raw input inequality establishes that cost.

## Reproduce

Use the supplied companion archive with the original `gate-lock-review` directory. Set `review` to the absolute path of this companion's extracted directory. From the original `gate-proof/lean` project with its pinned Lean 4.24.0 toolchain:

```sh
lake exe cache get
lake build
lake env lean "$review/GatePayout.lean"
python3 "$review/check_emitter.py" ../../code/gate_lock.py
```

The new Lean file checked without warnings. Its axiom reports were `[propext, Classical.choice, Quot.sound]` for `bankedLockSound` and `[propext]` for `payoutChange`. To read a specific serialized witnessScript, provide just the script bytes in a hex text file:

```sh
python3 "$review/check_script.py" witness-script.hex
```
