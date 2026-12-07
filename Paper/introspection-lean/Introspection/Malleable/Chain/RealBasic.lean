import Introspection.Malleable.CommitRevealChainRedrawCap
import Introspection.Malleable.Retry

/-! The real builders, which draw again until they accept: definitions.

    The PQSB-legacy builder (`legacy_four.Lock.generate`) draws each secret in a
    `while True` loop until its commitment is neither a strict DER string nor among the
    commitments kept so far; the PQSB-segwit builder (`p2wsh.Lock.generate`) is run again
    by its user until `check_setup` accepts the key. Neither loop has a cap. The capped
    models are `Redraw.deployed (T := N)` (all `N + 1` candidates of each entry drawn up
    front, the last kept when all are refused) and `Scheme.withRetry acc N`.

    Semantics. A probabilistic program that loops until acceptance has as its law the
    least fixed point of its loop (Kozen 1981): the supremum over the fuel `N` of the law
    of the program that runs at most `N + 1` draws of each loop and returns no result
    (`none`) when they are all refused. A run that never stops has no result, so it
    contributes no win. `advantageReal sch kg adv` is that supremum of the win
    probability: `advantageOpt sch (kg N) adv` is the probability that the fuel-`N`
    builder `kg N` returns a key and the adversary wins against it, and a run that
    returns `none` counts as a loss. PQSB-legacy has one loop per entry, and all get the
    same fuel `N`: this loses nothing, since the supremum over the vectors of fuels, one per
    loop, is the supremum over the common fuel (`advantageReal_redrawFuel_eq_iSup`,
    `RealFuel.lean`). The supremum is also the limit, as the win probability increases with
    `N` (`tendsto_advantageReal`). VCVio's `PFunctor.Resumption.returnedMeasure` takes the
    same supremum, with the fuel counted in queries; VCVio has no law for it on a bind (the
    adversary runs after the builder), so it is not used here.

    On paper, not in Lean:
    * the semantics itself: Lean defines the law of a loop as the supremum over the fuel
      (`advantageReal`); it has no unbounded loop to derive it from;
    * the list loop `while len(xs) < K` of `legacy_four.py`, whose fuel is a total budget of
      draws for the `K` list secrets, against one loop per list secret here: the suprema
      agree (the remark in `RealFuel.lean`);
    * the cell shuffles, all drawn before the secrets here and those of each vector just
      before its scalars in `legacy_four.py` (`PQSB/AtRestReal.lean`).

    Definitions.
    * `untilOk draw ok n`: draw with `draw` until `ok` accepts, at most `n + 1` times.
    * `rerunFuel sch acc N`: PQSB-segwit's builder, `sch.keygen` run again under the same
      oracle until `acc` accepts the public key, with fuel `N`.
    * `drawUpTo f H a N k hk`: PQSB-legacy's builder for the entries before `k`, drawn in
      the order of the entries as the Python loop does, each secret with `untilOk` and the
      acceptance test `fresh` (`not is_strict_der(h) and h not in seen`), `seen` being the
      commitments of the secrets kept before (`seenOf`). `redrawFuel` draws the auxiliary
      choices first, then all the entries, and returns the key.
    * `scanUpTo H x k hk`: the same selection read from a table of candidates `x`, candidate
      `j` of entry `i` at `Redraw.idx i j`, as in `Redraw.deployed`.

    Proof plan.
    * `RealLoop`: `untilOk_uniform` (a loop of uniform draws is the first accepted entry of
      a uniform row), `untilOk_retry` (a win after `untilOk` is a win with an accepted key
      after `retry`), `untilOk_mono` (more fuel, more wins).
    * `RealScan`: `scanUpTo` over all entries is `none` exactly when some entry is
      `Redraw.Exhausted`, and otherwise the key `Redraw.pick x (Redraw.sel ...)` of
      `Redraw.deployedKey`.
    * `RealLazy`: drawing the secrets lazily is reading them from a uniform table drawn up
      front (`prEvent_drawUpTo`), and `drawUpTo_mono`.
    * `CommitRevealChainReal`: the fuel-`N` win probability is that of a win without
      exhaustion in the capped game, so at most the capped advantage; it increases in `N`;
      so the supremum is at most any bound that holds for every cap `N ≥ T`.
    * `RealFuel`: one fuel per loop of PQSB-legacy's builder (`redrawFuelV`) gives the same
      supremum (`advantageReal_redrawFuel_eq_iSup`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Unbounded

/-! ## Loops with fuel -/

section loop
variable {α : Type}

/-- Draw with `draw` until `ok` accepts, at most `n + 1` times: the first accepted draw,
    or `none` when all `n + 1` draws are refused. -/
def untilOk (draw : ProbComp α) (ok : α → Bool) : ℕ → ProbComp (Option α)
  | 0 => do
    let x ← draw
    return if ok x then some x else none
  | n + 1 => do
    let x ← draw
    if ok x then return some x else untilOk draw ok n

/-- The first of `xs 0, …, xs (n - 1)` that `ok` accepts, if any. -/
def firstOk {n : ℕ} (ok : α → Bool) (xs : Fin n → α) : Option α :=
  ((List.finRange n).find? fun j => ok (xs j)).map xs

end loop

/-! ## The game against a builder that may fail -/

section game
variable {X V K P Nm S : Type} {t : ℕ}

/-- PQSB-segwit's builder: the key generation of `sch` run again, under the same oracle `H`,
    until `acc` accepts the public key; with fuel `N`, `none` after `N + 1` refused runs. -/
def rerunFuel (sch : Scheme X V K P Nm S t) (acc : P → Bool) (N : ℕ) (H : X → V) :
    ProbComp (Option K) :=
  untilOk (sch.keygen H) (fun k => acc (sch.pk k)) N

variable [Fintype X] [DecidableEq X] [SampleableType V]

/-- The probability that the adversary wins against a key of `kg`, a builder that may
    return no key: a run that returns `none` gives no win. Signing, verification and the
    variants are those of `sch`; its key generation is not used. -/
noncomputable def advantageOpt (sch : Scheme X V K P Nm S t)
    (kg : (X → V) → ProbComp (Option K)) (adv : Adversary X V P Nm S t) : ℝ≥0∞ :=
  prEvent ($ᵗ (X → V) >>= fun H => kg H >>= fun o =>
    o.elim (pure False) fun k => (fun a => wins sch H k a) <$> adv (sch.pk k))

/-- The advantage against the builder that loops until it accepts: the law of a loop is
    the supremum over the fuel `N` of the law of its fuel-`N` program `kg N` (least fixed
    point), so the advantage is the supremum of the fuel-`N` advantages, and a run that
    never stops contributes no win. -/
noncomputable def advantageReal (sch : Scheme X V K P Nm S t)
    (kg : ℕ → (X → V) → ProbComp (Option K)) (adv : Adversary X V P Nm S t) : ℝ≥0∞ :=
  ⨆ N, advantageOpt sch (kg N) adv

end game

/-! ## The PQSB-legacy builder -/

section redraw
variable {A R B D Y : Type} {E : ℕ} [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)

/-- The builder accepts the commitment `c` when it is not in `Dset` (strict DER) and not
    among the commitments `seen` kept for the earlier entries: `legacy_four.py`,
    `not is_strict_der(h) and h not in seen`. -/
def fresh (seen : List B) (c : B) : Bool :=
  !decide (c ∈ Dset) && !decide (c ∈ seen)

/-- The commitments under `H` of the secrets `xs` kept for the entries before `k`. -/
def seenOf (H : D → Y) {k : ℕ} (hk : k ≤ E) (xs : Fin k → B) : List B :=
  List.ofFn fun j : Fin k => walk enc dec H (Fin.castLE hk j) 0 (len (Fin.castLE hk j)) (xs j)

/-- PQSB-legacy's builder with fuel `N`, for the entries before `k`, under the oracle `H`
    and the auxiliary choices `a`: the entries in order, each secret `f a i r` drawn with a
    uniform seed `r` until `fresh` accepts its commitment, at most `N + 1` times; `none`
    when some secret is refused `N + 1` times. -/
noncomputable def drawUpTo (f : A → Fin E → R → B) (H : D → Y) (a : A) (N : ℕ) :
    (k : ℕ) → k ≤ E → ProbComp (Option (Fin k → B))
  | 0, _ => return some Fin.elim0
  | k + 1, hk => do
    let o ← drawUpTo f H a N k (Nat.le_of_succ_le hk)
    match o with
    | none => return none
    | some xs => do
      let ox ← untilOk (f a ⟨k, hk⟩ <$> ($ᵗ R))
        (fun x => fresh Dset (seenOf len enc dec H (Nat.le_of_succ_le hk) xs)
          (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) x)) N
      return ox.map (Fin.snoc (α := fun _ => B) xs)

/-- PQSB-legacy's builder with fuel `N` under the oracle `H`: the auxiliary choices, then
    the secrets of all entries (`drawUpTo`); the key is the secrets and their commitments. -/
noncomputable def redrawFuel (aux : ProbComp A) (f : A → Fin E → R → B) (N : ℕ) (H : D → Y) :
    ProbComp (Option ((Fin E → B) × (Fin E → B))) := do
  let a ← aux
  let o ← drawUpTo len enc dec Dset f H a N E le_rfl
  return o.map fun x => (x, pkOf len enc dec H x)

/-- The selection of `drawUpTo` read from a table of candidates: the `j`-th draw of entry
    `i` is `x (Redraw.idx i j)`. The secrets kept for the entries before `k`, or `none` when
    some entry has its `N + 1` candidates refused. -/
def scanUpTo (H : D → Y) {N : ℕ} (x : Fin (E * (N + 1)) → B) :
    (k : ℕ) → k ≤ E → Option (Fin k → B)
  | 0, _ => some Fin.elim0
  | k + 1, hk => (scanUpTo H x k (Nat.le_of_succ_le hk)).bind fun xs =>
      (firstOk (fun y => fresh Dset (seenOf len enc dec H (Nat.le_of_succ_le hk) xs)
          (walk enc dec H ⟨k, hk⟩ 0 (len ⟨k, hk⟩) y))
        fun j => x (Redraw.idx ⟨k, hk⟩ j)).map (Fin.snoc (α := fun _ => B) xs)

end redraw

end Unbounded

end Introspection.Malleable.Chain
