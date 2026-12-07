# Status of this folder

These four files are a reviewer's companion to the proof, kept as they
were received on 27 November 2026. The reviewer is an AI model, not a
person. Nothing here is built in CI.

* `GatePayout.lean` was read in full and **not compiled here**. The
  reviewer reports that it checks against `GateProof.Tight` with Lean
  4.24.0 and that `bankedLockSound` rests on `propext`,
  `Classical.choice` and `Quot.sound`, and `payoutChange` on `propext`.
* `check_script.py` and `check_emitter.py` were read in full and **not
  run here**. `check_emitter.py` pins the SHA-256 of
  `multisig/research/scripts/gate_lock.py` as it was that day, so it
  stops when that file changes.
* One of the README's figures was confirmed with the repository's own
  code: a lock of four gates with four banks of 28 has 9,663 bytes, and
  its separators end at (1, 2405), (2408, 4812), (4815, 7219) and
  (7222, 9626).

What it means for the proof is in
[`../../multisig/research/gate-review-1.md`](../../multisig/research/gate-review-1.md)
§6. To make it part of the proof: move `GatePayout.lean` under
`lean/GateProof/`, add it to `GateProof.lean`, and build.
