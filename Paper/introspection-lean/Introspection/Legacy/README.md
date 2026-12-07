# Legacy

Lean that a newer theorem supersedes. Axel's rule: superseded Lean is moved here, not deleted.
Every declaration keeps its full name and its statement, and every file still builds: only
`Introspection.lean` imports this folder, so that `lake build` checks it, and no other file
of the development uses it. The files stay for traceability: the published names, the README
rows and the history of the proofs still point at them.

| File | What it proves | Superseded by |
|---|---|---|
| `FavillaFirst/AtRest.lean` (headline), with `Basic.lean`, `Step.lean`, `Symm.lean`, `Blocks.lean` | `PQSB.favilla_at_rest` and `PQSB.favilla_at_rest_distinct`, the first Favilla model (the derivation as issue #7 of PQSB describes it; `Audit.lean` still prints both) | The KEY model matched to `pqv.c`: `PQSB.favilla_key_at_rest_joint` (the bound of `favilla_at_rest_distinct`, as `Pr[win ∧ made]`), `PQSB.favilla_key_at_rest` and `PQSB.favilla_key_made` in `PQSB/FavillaKey.lean`, `PQSB.favilla_key_lock_at_rest` and `favilla_key_lock_at_rest_joint` in `PQSB/FavillaKeyLock.lean` |
| `RerunAdditive.lean` | `Malleable.Chain.advantage_rerun_le` and `advantage_rerun_le_paper`, the additive bound for a builder that is run again | `Malleable.Chain.RerunMul.advantage_rerun_le_mul` and `advantage_rerun_le_mul_paper` (`Malleable/CommitRevealChainRerun.lean`), which `PQSB.segwit_at_rest` uses; the paper still cites the additive form |
| `KdfTable.lean` | `Kdf.kdfTable`, `kdfTable_kdfPt`, `kdfTable_of_ne`, `walk_kdfTable`, `pkOf_kdfTable`, `prEvent_overlay_kdf`, `prEvent_kdfTable`, `run_kdfScheme`, `wins_kdfScheme`, `wins_kdfTable` (the first proof of the KDF step) | `Chain/DeriveSwap.lean` (`Derive.swapTable`, `Derive.prEvent_swapTable`, `Derive.wins_swapTable`); `Kdf.swap_le` in `Chain/KdfDerive.lean` is an instance of `Derive.swap_le`; nothing else uses these |
| `RedrawPlain.lean` | `Malleable.Chain.Redraw.WinFull`, `WinSel`, `WinOne`, `winSel_of_winFull`, `advantage_deployed_eq`, `advantage_cap_le`: the steps of the first proofs of `Redraw.advantage_redraw_le`, `advantage_redraw_le_paper`, `advantage_redraw_cap_le_paper` | Those theorems are now the case `Alias.none` of `advantage_redrawA_le_hid`, `advantage_redrawA_le_paper_hid` and `advantage_capA_le` (`Malleable/CommitRevealChainRedraw.lean`, `Malleable/CommitRevealChainRedrawCap.lean`), with `WinFullA`, `WinSelA`, `WinOneA`, `winSelA_of_winFullA`, `advantage_deployedA_eq` |

What the KEY model reuses from the first one is not here: the oracle points, the blocks and
the numerics are in `Malleable/Chain/FavBasic.lean`, `Malleable/Chain/FavBlock.lean` and
`PQSB/FavillaKeyBasic.lean`.
