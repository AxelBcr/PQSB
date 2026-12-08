# Contributing to introspection-lean

These rules cover the files that the authors' main, as last merged (commit `3580b12`), does not
have (hash chains, redraw and rerun, real builders, lock scripts, KDF and Favilla KEY). The
authors' own files are not edited, except `Audit.lean`, `Introspection.lean` and `README.md`.

## Layout
- A family's published theorems are stated in one headline file
  (`Introspection/Malleable/CommitRevealChain*.lean`, `Introspection/PQSB/*.lean`); its steps live in
  `Introspection/Malleable/Chain/<Family>*.lean`.
- Scheme-free helpers go in `Introspection/Malleable/Chain/Lemmas.lean`.
- The derivation of secrets from a seed (KDF, Favilla KEY) is generic in
  `Introspection/Malleable/Chain/Derive*.lean`; a new key model is an instance, not a copy.
- `Introspection/Legacy/` keeps superseded results. They still build, and their names and
  statements do not change; `Legacy/README.md` says what supersedes each one. Nothing published is
  deleted.

## Adding a feature
- Generalize the existing definition and keep every published statement, proved as the trivial
  instance (for example the plain theorems are the alias theorems at `Alias.none`). Do not add a
  parallel copy of a definition or of a proof.
- A new published theorem gets one `#print axioms` line in `Audit.lean`, one README row (the
  names, a link, the bound, the hypotheses, what it does not cover) and a module docstring with the
  same caveats. If the paper cites it, the same name appears in `\lean{...}`.

## Helpers
- `private` only for a lemma whose statement mentions a definition local to its file.
- Before writing a helper, search `Chain/Lemmas.lean`, the family's `Basic.lean`, and the authors'
  `Script/Prob.lean`, `Retry/Probability.lean`, `Malleable/Uniform.lean`, `Malleable/Guess.lean`.
  Never copy a helper: make the original public.
- The W1 count of `scripts/check_contract.py` may not grow without a reason in the commit message.

## Files
- Step files of 80 to 400 lines, headline files up to 400; split above 600.
- Name a file after what it proves.

## Before a commit
- `python scripts/check_contract.py`: 0 errors. Exceptions go in `scripts/contract_allow.txt`
  with a reason in the commit message.
- `~/pqsb-build/check.sh <file>` for each edited file, and `check.sh <top module> --build`.
- Integrator: `bash ~/pqsb-build/integrate.sh <tag>` (full `lake build`, the `#check @` types of
  every Audit name diffed against the baseline, and the axioms: only `propext`,
  `Classical.choice`, `Quot.sound`).
- No `sorry`, `admit`, `set_option`, `maxHeartbeats`, `native_decide`; lines of at most 100
  characters; no em-dash.
