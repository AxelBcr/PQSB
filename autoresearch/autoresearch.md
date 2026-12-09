# Autoresearch: machine-check the claims of the drafted reply to Josh (PQSB issue #7)

## Objective
Axel's drafted reply to Josh (EspressoSystems/PQSB issue #7, draft `drafts/issue-7/current/issue-7-reply-josh-2.body.md`
in the btc-pqsb-vault) makes 73 claims, extracted with their evidence into `claims.json` (from
`world-cafe/josh-answers/ledger.md`). Raise the number of claims backed by a machine check: a Lean theorem whose
`#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`, or an assertion in `josh_checks.py`.
Work happens on branch `autoresearch/josh-answers-2026-12-09` (from `pqsb-proofs` 0e007b9), worktree
`PQSB/ar-wt/josh-answers`. The ledger's `to_machine` field of each claim says what would make it MACHINE (S/M/L = size).

A claim counts as MACHINE when it has at least one check in `checks` and every check passes. A check is
`{"type": "lean", "name": "<fully qualified name>"}` or `{"type": "script", "id": "<assertion id>"}`.
`"scope": true` marks a scope statement or judgement no check can prove ("a QROM version is not planned"): it is
excluded from the denominator. Do not add `scope` to a claim just to remove it from the work: only a claim that no
theorem or computation could ever settle.

A mapped check must prove what the claim says. A theorem that merely exists next to the claim (the baseline maps a
few "hypotheses are visible" claims that way, e.g. A4.15, A4.10, A3.4) is the weakest kind: tighten those when a
real statement is available (for example a theorem at E = 113, or an `example` that instantiates the bound).

## Metrics
- **Primary**: `machine_checked` (claims, higher is better): non-scope claims whose checks all pass.
- **Secondary**: `checkable` (non-scope claims, the denominator; it only changes when `scope` flags change),
  `failing_checks` (mapped checks that fail: must stay 0 once the baseline is clean), `build_ok` (must be 1).

## How to Run
`bash autoresearch/autoresearch.sh` from Git Bash (any cwd). It prints the per-claim status table and
`METRIC machine_checked=N`, `METRIC checkable=N`, `METRIC failing_checks=N`, `METRIC build_ok=0|1`, and writes
`autoresearch/status.json`. Steps:
1. `ar_tool.py gen` writes `Paper/introspection-lean/JoshAudit.lean` (`import Introspection`, `import PQSB`, one
   `#print axioms` per Lean name in `claims.json`). The file is generated and committed; edit `claims.json`, not it.
2. If any `*.lean`, lakefile, toolchain or manifest under `Paper/introspection-lean` or `pqsb-lean` is newer than
   `autoresearch/.stamp` (git-ignored, touched after a successful build), run `ar_sync.sh build` (sync to WSL
   `~/pqsb-ar`, `lake build`, `lake build PQSB`; about 4 minutes when little changed; logs in `PQSB/ar-wt/logs/`).
   Otherwise `ar_sync.sh sync` only.
3. Run `JoshAudit.lean` in WSL and parse the axiom list of each name. A name with no output line (unknown name or Lean
   error) or with any axiom outside the three standard ones fails.
4. Run `josh_checks.py` (prints `PASS <id>` / `FAIL <id>: why`, always exits 0).
5. `ar_tool.py status` scores the claims and prints the metrics.

`bash autoresearch/autoresearch.checks.sh` (run after a passing benchmark; a failure means `checks_failed`, revert):
`build_ok` is 1 in `status.json`, `lake env lean Audit.lean` (repo audit) prints no `error` and no `sorryAx`, and
`scripts/script_bytes.py` still prints its 84 `ok` lines (run through a temporary copy that points at `~/pqsb-ar`
instead of `~/pqsb-build`; the copy is deleted afterwards).

Lean builds run only in WSL and never two at once (7 GB RAM): do not run two benchmarks in parallel.

## Files in Scope
- `autoresearch/claims.json`: add or change `checks`, `scope`. Keep every other field (a claim's text and evidence
  are not edited here). The harness never reads `status`/`status_ledger`, except to label unmapped claims in the table.
- `autoresearch/josh_checks.py`: register assertions with `@check("<id>")` below the marker line (Python arithmetic of
  the HAND claims: log2 values, AM-GM, the 80/2 = 40 rules, byte counts; checks against `pqv.c` at 09174b0 under
  `PQSB/favilla-key` or 991c95c under `PQSB/favilla-key-main`, read only; checks of the draft text).
- New Lean files under `Paper/introspection-lean/Introspection/` (imported from `Introspection.lean`) and under
  `pqsb-lean/PQSB/` (imported from `PQSB.lean`), and additions to `Paper/introspection-lean/Audit.lean` for new
  theorems. Namespaces: `Introspection.PQSB`, `Introspection.Script.Construction`, `Introspection.Malleable.*`, ...
  (the `PQSB` library of `pqsb-lean` has its own root namespace `PQSB`).
- `autoresearch/autoresearch.md` (What's Been Tried), `autoresearch/autoresearch.jsonl`.

## Off Limits
- Existing theorem statements: never weakened, renamed or deleted (add a new theorem instead).
- No `sorry`, no `admit`, no new `axiom`, no `native_decide` (it adds `Lean.ofReduceBool`, which the audit rejects).
- The main checkout `C:/Users/axelb/Desktop/Project/btc-pqsb` and every path outside the worktree; the favilla-key
  clones are read only.
- `ar_sync.sh`, `ar_tool.py`, `autoresearch.sh`, `autoresearch.checks.sh`: the measurement itself (change only to fix a
  harness bug, and say so in the log).
- No push. Commits: plain git with explicit paths, English message, no Co-authored-by trailer, no em-dash character
  in any file, no secrets.

## Constraints
- `autoresearch.checks.sh` passes before a result is kept.
- Every `lean` check is a fully qualified name that `#print axioms` accepts in `JoshAudit.lean` (it imports
  `Introspection` and `PQSB`).
- A script assertion must be deterministic and fast (seconds); it asserts the claim's own numbers, not a restated
  constant.
- Keep a result only when `machine_checked` rises (or stays equal with fewer lines of Lean/Python) and
  `failing_checks` is 0.

## What's Been Tried
Runs in `autoresearch.jsonl`. Organizer plus parallel workers, each on its own branch `ar/<name>` and worktree, with its own
`checks_<name>.py` and `mappings/<name>.json`; the organizer merges, maps (`PQSB/ar-wt/merge_mapping.py`) and runs the benchmark.
- Run 0, baseline: 18 of 59 (existing Lean names only).
- Run 1, `ar/scripts`: 28 script checks (numbers of answers 1, 2, 5, 6; pqv.c gates pinned by sha256; solve_tags
  property test; V1/V2 constants): 44 of 63. A3.6 refused as a check: "fixed" is the searcher's duty, the KEY checks a range.
- Run 2, `ar/keyharness`: C driver around unmodified pqv.c (991c95c) running pqv_spend; V2 lock byte-equal to the builder;
  conformance replay at 09174b0 and 991c95c: 49 of 65. `pqv_conformance.py` then fixed to compile against pqv.h after 09174b0.
- Run 3, `ar/key113` and `ar/leans`: the KEY at-rest theorems at 113 commitments (32- and 64-byte forms, against the lock with
  tags); ForgerBound.union, pair_cost_ge, 32-byte nonce instances, tagsAimOk_never, small-room vacuity, hash width 2^256,
  leaked-scalar term: 65 of 77. The UnionToy mapping for A6.1 refused (a toy without nonces).
- Claims revised to the reply's corrected wording (A1.4, A3.6, H.5, A4.14, A4.15); W.4, W.5 marked scope: 68 of 75.
- Run 4, `ar/round2`: tags builder conformance replay, Last32.lean (a SHA256 last link is not Shaped), BIP-39 word counts,
  bits per query from the Lean statements, PDFs at e79a383: 73 of 75.
- Run 5, `ar/pick`: first passing round <= alpha versus a pick among N passing answers <= N alpha for the real locks; a toy
  with signer-drawn nonces where the pick attains N alpha (A6.1); H.1 marked scope (checked by the posting gates): 76 of 76.
Not pursued (see `autoresearch.ideas.md`): Theorem 2 for a picking signer as a whole game, the KEY in flight against the lock
with tags at 113, a disjointness argument for 32-byte commitments, quantum queries.
