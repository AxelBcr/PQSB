# Introspection signatures in Lean 4

`Introspection.theorem_five` proves the following concrete bound for a bounded signer and a classical adversary that makes at most one signing request and at most $q$ puzzle queries.

$$
\Pr[\mathsf{Win}_{\rm real}]
\le \frac{q+1}{D^k}
+ k^2D\,\mathrm{Adv}^{1\text{-}\mathrm{suf}}_{\Sigma}(\mathcal B^*)
+ \frac{kD}{2^\ell}.
$$

The theorem constructs three base adversaries and takes the one with the greatest advantage. The one-query strong-unforgeability experiment runs each adversary against actual randomized key generation and signing. Claims 2, 3, and 4 bound events in the same reference experiment. All three bounds are discharged before the public theorem is stated.

## Build and inspect

The Lean toolchain is 4.36.0. The Lake manifest pins VCVio to commit `341b29d92a73002b3593a9ef34f0ad1cbd6126d1` and records all transitive revisions. From the extracted project, with Lean installed through elan, run

```sh
lake build
lake env lean Audit.lean
```

The first command fetches dependencies on a fresh checkout. The second prints the full type of the theorem and its axiom dependencies. The main theorem uses Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The source contains no proof placeholders. The public entry point is [TheoremFive.lean](Introspection/TheoremFive.lean).

## From the paper to the formal game

- **Base scheme.** `Collision.Scheme` has randomized key generation and signing, deterministic public verification and perfect correctness for every supported signing result. The base signer is stateless and receives no puzzle oracle. Each attempt signs a fresh uniform nonce, sampled with replacement from a space of size $2^\ell$.
- **Signing cap.** Each of the $k$ slots tries at most $B\ge1$ times. A slot that exhausts its budget aborts the entire signature. The client receives a public failure and retains its unused puzzle-query budget. Security averages over these runs, including clients that make no signing request. A minimum signing-success probability is unnecessary.
- **Random oracle.** A digit in $\mathrm{Fin}(D)$ passes when it equals zero. The input is the pair (message, base signature), shared across all keys. The real game uses a lazy implementation. The background table answers public reads. At signing time a cache preserves previously read values and reuses them at repeated inputs. A fresh signing input consumes a private uniform digit. Subsequent reads of that input use the cache, including verification.
- **Domains and clients.** The concrete theorem uses finite secret-key, message, nonce, and base-signature types. In particular it covers bitstrings up to any fixed maximum length. A client may randomize after receiving the public keys. Fixing its private coins gives a decision tree whose puzzle queries, signing message, final output, and stopping time can depend on previous answers. The budget quantifies over each supported tree and each possible signing reply.
- **Scope.** The theorem concerns the security probability in this operational model. The separate lazy-row lemma works even for infinite message labels. Extending the whole-game theorem to an unbounded bitstring domain, deriving the paper's optional real-signer completeness estimate, and proving equivalence to a separately specified eager-table signer are outside the checked statement.

## Proof map

| Paper step | Lean declaration | What Lean checks |
| --- | --- | --- |
| Claim 1 | `Protocol.real_eq_sim_on_good`, `Sampled.sampled_decomposition` | A coupling through adaptive pre-signing queries, the complete reply or timeout, post-signing queries, and fresh-message verification. |
| Claim 2 | `ClaimTwo.sampled_bound` | Only collisions touching a marked signature are charged. The retained prefix gives $k(D-1)$ within-key comparisons and $k(k-1)D$ across-key comparisons in the probability bound. |
| Claim 3 | `ClaimThree.sampled_bound` | A uniform challenge slot gives the factor $k$. An early matching query may win before any signature is issued. The sole released pair enters the register on a successful signing request. The reduction simulates the remaining slots using local keys. |
| Claim 4 | `ClaimFour.sampled_bound` | A winning output with no fresh final pair and no collision reuses the whole released vector, including on paths that had earlier puzzle-query hits. Its $k$ marked signatures are distinct. Reading the output row accounts for the additional $1$ in $(q+1)/D^k$. |
| Theorem 5 | `Introspection.theorem_five` | Combines these statements and simplifies the coefficients to the bound above. |

For Claim 3, [PublicSampling.lean](Introspection/PublicSampling.lean) proves that hidden signatures can be deferred. [Challenge.lean](Introspection/Challenge.lean) relates the public-key-only simulation to the selected slot. For Claim 4, [Table.lean](Introspection/Table.lean) proves the adaptive row bound on a complete random table, and [ClaimFour.lean](Introspection/ClaimFour.lean) averages it over the client's coins and the signer's tapes.

[Cost.lean](Introspection/Cost.lean) instruments the strong-forgery search. It proves the worst-case $qB+1$ verification bound for a projected transcript and the expected bound $qD+1$ for its cost envelope. [Tapes.lean](Introspection/Tapes.lean) proves the exact private-slot timeout probability $(1-1/D)^B$. The top-level theorem uses probabilities and gives no wall-clock cost bound.

## Retries (Corollary 1)

[Introspection/Retry](Introspection/Retry) extends the one-round theorem to the signer that retries with fresh nonces. The single-round message type becomes $M_0\times R$, a message and a nonce. The signer is capped at $T\ge1$ rounds and returns $\bot$ after $T$ failed rounds, and the client may continue after $\bot$. All rounds and the client share one lazily read puzzle table. `Retry.corollary_one` proves, for a client with one signing request and at most $q$ puzzle queries,

$$
\Pr[\mathsf{Win}_{\rm retry}]
\le \frac1\theta\Bigl(\frac{q+1}{D^k}
+ k^2D\,\mathrm{Adv}^{1\text{-}\mathrm{suf}}_{\Sigma}(\mathcal B^*)
+ \frac{kD}{2^\ell}\Bigr)
+ \frac{qT+T(T-1)/2}{|R|}.
$$

Here $\theta$ is any lower bound, over all key tuples that key generation can output, on `Retry.roundSuccess`: the probability that one real round succeeds on a row of the puzzle table of which nothing has been read. This is the paper's $\theta$.

| Step | Lean declaration | What Lean checks |
| --- | --- | --- |
| Games | `Retry.game`, `Retry.experiment`, `Retry.reduction` | The retry game on the lazy table, its sampler, and the explicit single-round adversary $\mathcal A'$, which answers the request with one round at a uniform nonce and passes a failure on as $\bot$. |
| Coupling | `Retry.game_le_round`, `Retry.Execution.win_cover` | Outside the nonce events, a win in the retry game is a win of $\mathcal A'$ in the single-round game of the round at which the signer stops, and all earlier rounds fail on a fresh message. |
| Conditioning | `Retry.round_term`, `Retry.main_term`, `Retry.win_le_single_add_bad` | Under fixed keys the rounds are independent, so $j$ failed rounds cost a factor $(1-\theta)^j$, and the geometric sum gives $1/\theta$. |
| Nonces | `Retry.hit_bound`, `Retry.coll_bound`, `Retry.bad_bound` | A queried nonce and a repeated nonce, by a union bound over the queries and the rounds. |
| Corollary 1 | `Retry.retry_bound`, `Retry.corollary_one` | The reduction to the single-round game, and its combination with `theorem_five`. |
| Expectation form | `Retry.retry_bound_expected`, `Retry.corollary_one_expected` | The nonce term $(q\,\mathbb E[T_\rho]+\mathbb E[T_\rho(T_\rho-1)]/2)/|R|$, with $T_\rho$ the number of rounds of the ideal execution of the capped signer (`Retry.idealStop`, `Retry.roundsMean`). |
| Remark after Corollary 1 | `Retry.roundsMean_id_le`, `Retry.roundsMean_sq_le`, `Retry.retry_bound_uniform`, `Retry.corollary_one_uniform` | $\mathbb E[T_\rho]\le1/\theta$ and $\mathbb E[T_\rho(T_\rho-1)]\le2/\theta^2$, so the nonce term is at most $(q/\theta+1/\theta^2)/|R|$ for every cap $T\ge1$. |
| $\theta$ | `Retry.virtual_success`, `Retry.roundSuccess_ge`, `Retry.corollary_one_simulated` | With independent coins a round succeeds with probability $(1-(1-1/D)^B)^k$. A real round on a fresh message succeeds with at least this probability minus the probability of a collision on its trace. |

The paper's signer has no cap. The Lean statements hold for every cap $T\ge1$, and `Retry.corollary_one_uniform` has a right side that does not depend on $T$. The limit $T\to\infty$ itself is not formalized. The reduction $\mathcal A'$ passes a failed round on as $\bot$ where the paper's gives up, which is what covers the capped signer's reply $\bot$ after $T$ failures. [Sanity.lean](Introspection/Retry/Sanity.lean) evaluates the retry game on a tiny instance.

## Malleable multi-time signatures, commit-and-reveal signatures and the Script theorem

These files follow Section 4 of the paper.

| Paper | Lean declaration | What Lean checks |
| --- | --- | --- |
| Definition 4 (malleable multi-time signature, game `mUF`) | `Malleable.Scheme`, `Malleable.run`, `Malleable.wins`, `Malleable.advantage` in [Malleable/Basic.lean](Introspection/Malleable/Basic.lean) | The scheme may read a random oracle. The adversary requests components adaptively, at most once each, and wins with a valid pair outside `Mall(pk, τ)` for the set `τ` of its answered requests. |
| Proposition 1 (commit-and-reveal signatures) | `Malleable.CommitReveal.advantage_le_of_injective`, `advantage_le_add_collision`, `advantage_le`, `advantage_le_paper` | For plain commitments `C e = H (x e)` and secrets with guessing probability `ε` given the others: advantage at most `(Q+1)·E·(1/|V| + ε)` when the secrets are always distinct, and the same plus the probability of a coincidence in general. |
| Proposition 1 for hash chains | `Malleable.Chain.advantage_le_typed`, `Malleable.Chain.advantage_distinct_le`, `Malleable.Chain.advantage_distinct_le_paper` in [Malleable/CommitRevealChain.lean](Introspection/Malleable/CommitRevealChain.lean) | Link `k` of entry `e` takes `b` to `dec e k (H (enc e k b))` for one oracle `H : D → Y`; the secrets lie in their own type `B`. For PQSB, `enc` tags the input with the name of the hash function and `dec` reads SHA256 answers as they are and RIPEMD160 or SHA1 answers through 160 bits (`Chain/Basic.lean`). `M = |Y|`; inner links read the answer injectively, every link with fibres of at most `F` answers; `E` chains, `E'` links, `E'' = ∑ (len e - 1)`, at most `L` per chain; a variant uses only openings that follow along the same chain; `Q` counts the adversary's queries only. Advantage at most `Q·W/M + (Q+L)·L·F/M + (Q+1)·(E·ε + E''/M) + W·(E+E')/M` plus the probability of equal secrets, with `W = ∑ (len e - 1 + F·min (len e) 1)`. For a win with a key whose commitments are distinct, when every chain has a link and no last link gives the value of an inner link or of a secret: the last term becomes `E''·E'/M`, and with distinct secrets, `L ≤ E` and `L² ≤ E`, the bound is `(Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M`, that is `(Q+1)·E·(2^-159 + 2^-χ)` plus a term below `2^-237·(Q+1)` for the PQSB layouts. The rows below cover the keys that the builders discard, seed-derived keys, and the concrete PQSB instance. |
| Paper Lemma `lem:redraw`, PQSB-segwit run again | `Malleable.advantage_withRetry_le` in [Malleable/Retry.lean](Introspection/Malleable/Retry.lean); `Malleable.Chain.advantage_rerun_le`, `advantage_rerun_le_paper` in [Malleable/Chain/Rerun.lean](Introspection/Malleable/Chain/Rerun.lean); `Malleable.Chain.RerunMul.advantage_rerun_le_mul`, `advantage_rerun_le_mul_paper` in [Malleable/CommitRevealChainRerun.lean](Introspection/Malleable/CommitRevealChainRerun.lean), steps in `Chain/RerunMul*.lean` | Key generation run again, under the same oracle, while the commitments are not distinct, at most `N + 1` times, the last key kept. Additive form: `advantageDistinct + Pr[two commitments equal]`. Multiplicative form, for every `N ≥ T`: `(1 - ρ)⁻¹·advantageDistinct + ((T+1)·E)²·ε + ((T+1)·E'')·((T+1)·E')/M + ρ^(T+1) + (Q + t·L)·(T+1)·E·L·(ε + 1/M)` with `ρ = (E·(E-1)/2)·F/M`. |
| Paper Lemma `lem:redraw`, PQSB-legacy secrets drawn again | `Malleable.Chain.Redraw.advantage_redraw_le`, `advantage_redraw_le_paper` in [Malleable/CommitRevealChainRedraw.lean](Introspection/Malleable/CommitRevealChainRedraw.lean), definitions in `Chain/RedrawBasic.lean`, steps in `Chain/Redraw*.lean`; `Malleable.Chain.Redraw.advantage_redraw_cap_le_paper` in [Malleable/CommitRevealChainRedrawCap.lean](Introspection/Malleable/CommitRevealChainRedrawCap.lean) | Each secret, in order, drawn again under the same oracle while its commitment lies in a set `Dset` or repeats an earlier selected one, at most `T + 1` draws, the last kept; `ρ_i = (|Dset| + i)·F/M`, `c0` the probability that a secret takes a given value. Advantage at most `(∏ i, (1 - ρ_i))⁻¹·advantageDistinct + (E·(T+1))²·c0 + ((T+1)·E'')·((T+1)·E')/M + ∑ i, ρ_i^(T+1) + (Q + t·L)·E·(T+1)·L·(c0 + 1/M)`. For every cap `N ≥ T` the same plus the probability that some secret is refused `T + 1` times; a limit as `N` grows (on paper) passes to the builder without a cap. |
| Secrets derived from a seed (random-oracle KDF), with a leak | `Malleable.Chain.Kdf.advantageLeak_kdf_le`, `advantageLeakDistinct_kdf_le_paper`, `advantageLeakDistinct_kdf_split_le_paper` in [Malleable/CommitRevealChainKdf.lean](Introspection/Malleable/CommitRevealChainKdf.lean), steps in `Chain/Kdf*.lean` | Secret `i` is `derive i (H (kdfPt s i))` for a seed `s` with `Pr[s = s0] ≤ κ`; the adversary also receives a leak of the secrets. Advantage at most `Q·κ` plus the bound of Proposition 1 for chains with the guessing probability of the secrets given the leak; with the top `b0` bits of 32-byte secrets leaked, `ε = 2^-(256 - b0)`. |
| About 150 bits at rest, the PQSB builders | `PQSB.legacy_at_rest`, `PQSB.segwit_at_rest` in [PQSB/AtRest.lean](Introspection/PQSB/AtRest.lean); instance in `PQSB/Bytes.lean`, `PQSB/Der.lean`, `PQSB/Layout.lean`, `PQSB/Sampling.lean` | Classical queries, random-oracle model, per key. Byte strings of at most 520 bytes, tagged SHA256, RIPEMD160 and SHA1 points, 32-byte answers; openings `DER(r, s)` plus the sighash byte with the fixed `r` of `predicate.py` (a constant, not recomputed from the curve); `Dset` the 20-byte strings passing BIP 66's strict DER check (at most `256^17`); scalars uniform in the free part of their cell (at least `2^200` values), list secrets 32 random bytes. PQSB-legacy with at most 400 commitments, any cap `N ≥ 7` on the redraws: advantage at most `(Q+1)·2^-150`. PQSB-segwit with at most 110 commitments, at least two runs allowed: at most `(Q+1)·2^-152`. The deployed levels have 345 to 356 (legacy) and 79 to 90 (segwit) commitments. Not in Lean: the step to the builders without a cap (a limit), and the selection argument that a valid spend must open commitments. |
| Seed-derived keys: the Favilla KEY (issue #7) | `PQSB.favilla_at_rest`, `PQSB.favilla_at_rest_distinct` in [PQSB/Favilla.lean](Introspection/PQSB/Favilla.lean), steps in `Chain/Fav*.lean` | PQSB-segwit keys derived as described in issue #7: recovery words with `Pr[m = m0] ≤ κ`, then a seed, a root and per-item values as random-oracle points with their own tags; each scalar by rejection sampling into its cell, any cap on the counter; the adversary also gets `s >> 204` of every scalar. For at most 110 commitments: advantage at most `Q·(κ + 2^-255) + (Q+1)·2^-152 + 2^-147` (without the last term for keys with distinct commitments). Random-oracle model for HMAC-SHA512 and PBKDF2, not the PRF argument; built from the description, not from the KEY's source. |
| Proposition 1 for hash chains, one oracle | `Malleable.Chain.advantage_le`, `Malleable.Chain.advantage_le_paper`, `Malleable.Chain.iterScheme_eq` | `Chain.iterScheme`, stated with iterates `H^[k]` of one oracle `H : X → X` for every link, the secrets in `X` (so `ε ≥ 1/M`); `iterScheme_eq` shows it is the instance `B = D = Y = X`, `enc`, `dec` the identity. Advantage at most `Q·E'/M + (Q+L)·L/M + (Q+1)·(E·ε + E''/M) + E'·(E+E')/M` plus the probability of equal secrets. With distinct secrets, every chain having a link, `L ≤ E` and `L² ≤ E+E'`: the printed `(Q+1)·E'·(2/M + ε)` plus the coincidence term `E'·(E+E')/M`, which comes from honest chains that merge. |
| Theorem 2 (one-time unforgeability in Script) | `Script.Construction.unforgeable`, with `step1`, `step2`, `step3` | For a signer that searches at a random-oracle challenge and retries up to `T` times: `Adv ≤ Γ·Adv_base(B₁) + Adv_base(B₂) + (Qc·T + T(T-1)/2)/|R| + (Qc+1)·α`. `B₁` answers with the search simulator, `B₂` answers ⊥. |
| Definition 5 (simulatable search) | `Script.Construction.Simulatable` | The simulator requests exactly the base signature that it outputs, and a successful real round is dominated by `Γ` times the simulator. |

How these statements differ from the paper's:

- **A cap on rounds.** The signer of Theorem 2 stops after `T` rounds. This gives the nonce term its form and adds the term `Adv_base(B₂)` for the case that all rounds fail.
- **No hidden inputs.** Theorem 2 is proved for predicates whose oracle inputs do not depend on unopened secrets (`ε_hid = 0` in the paper). This covers QSB and both PQSB constructions, and not PQB.
- **Whole-label queries.** One query to the challenge oracle returns the whole challenge of a label, which makes the adversary stronger.
- **Not composed.** Theorem 2 is not yet instantiated with Proposition 1 and with the counting results of `pqsb-lean` in one statement.

`Script/Toy.lean` and `Malleable/CommitRevealExample.lean` give instances in which the hypotheses hold.
