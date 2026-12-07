import Introspection.Malleable.CommitRevealChain
import Introspection.Malleable.CommitRevealExample
import Introspection.Malleable.Chain.Lemmas

/-! Secrets derived from a seed through a key derivation function, with a leak of the
    secrets given to the adversary: definitions.

    Leak game. `experimentLeak sch leak adv` is the game `mUF` of `Malleable.Basic` in
    which the adversary receives the public key and `leak k` of the key `k`;
    `advantageLeak` is its win probability and `Chain.advantageLeakDistinct` the
    probability of a win with pairwise distinct commitments.

    Model of the derivation. The key derivation function is the oracle `H : D → Y` at the
    points `kdfPt s i` (seed `s`, entry `i`), which are pairwise distinct and never a chain
    point `enc e k b`; in PQSB they carry a tag of their own. A seed `s ← seed` is drawn,
    and secret `i` is `derive i (H (kdfPt s i))` (`kdfScheme`). Signing, verification and
    the variants are those of `Chain.scheme`.

    The KDF step replaces the derived secrets by `derive i (u i)` for independent uniform
    answers `u` (`uSecrets`). The two games differ only when the adversary queries a KDF point
    of the drawn seed (`KdfHit`, in `kdfGame`). This is seed derivation (`Chain/Derive*.lean`)
    for the key type `(Fin E → B) × (Fin E → B)` and the items `Fin E`; the step is an instance
    of `Derive.swap_le` and `Derive.hit_le` (`Chain/KdfDerive.lean`). The oracle table of the
    first proof of the step (`kdfTable`, `prEvent_kdfTable`, `walk_kdfTable`, ...) is in
    `Legacy/KdfTable.lean`.

    Leak step. The secrets after the KDF step are written as a mixture: a leak value
    `l ← Lam`, then secrets `x ← G l` with `lam x = l`. `splitSecrets join l` is the
    instance in which secret `i` is `join i (l i) (r i)` for an independent uniform
    remainder `r i`.

    Facts shared by the proof files: `wins_scheme_secrets` (wins do not depend on the
    distribution of the secrets), `mem_support_splitSecrets`.

    Proof plan of the main theorems (`CommitRevealChainKdf.lean`).
    * `KdfDerive`: the game against `kdfScheme` is at most the leak game against
      `Chain.scheme` with the secrets `uSecrets derive`, plus `Pr[KdfHit]` in `kdfGame`
      (`Kdf.swap_le`), and `Pr[KdfHit] ≤ Q·κ`, since each query fixes at most one seed
      (`Kdf.kdfHit_le`).
    * `KdfLeak`: a bound that holds for the secrets `G l` against the adversary
      `fun p => adv (p, l)`, for every leak value `l`, holds for the leak game.
    * `KdfSplit`: uniform answers split by an equivalence `Y ≃ A × R` are the mixture of
      `splitSecrets` over a uniform leak. -/
namespace Introspection.Malleable
open OracleComp OracleSpec
open scoped ENNReal

section leak
variable {X V K P N S Λ : Type} {t : ℕ} [Fintype X] [DecidableEq X] [SampleableType V]

/-- The game `mUF` with a leak: sample the oracle and the key, then run the adversary on
    the public key and the leak `leak k` of the key. -/
noncomputable def experimentLeak (sch : Scheme X V K P N S t) (leak : K → Λ)
    (adv : Adversary X V (P × Λ) N S t) : ProbComp ((X → V) × K × Tree X V N S t) := do
  let H ← $ᵗ (X → V)
  let k ← sch.keygen H
  let a ← adv (sch.pk k, leak k)
  return (H, k, a)

/-- The win probability of the game with a leak. -/
noncomputable def advantageLeak (sch : Scheme X V K P N S t) (leak : K → Λ)
    (adv : Adversary X V (P × Λ) N S t) : ℝ≥0∞ :=
  Pr{let w ← experimentLeak sch leak adv}[wins sch w.1 w.2.1 w.2.2]

end leak

namespace Chain

/-- The win probability of the game with a leak, on keys with pairwise distinct
    commitments. -/
noncomputable def advantageLeakDistinct {B D Y K Λ : Type} {E t : ℕ} [Fintype D]
    [DecidableEq D] [SampleableType Y] (sch : Scheme D Y K (Fin E → B) (Sel E) B t)
    (leak : K → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) : ℝ≥0∞ :=
  Pr{let w ← experimentLeak sch leak adv}[
    wins sch w.1 w.2.1 w.2.2 ∧ Function.Injective (sch.pk w.2.1)]

namespace Kdf

variable {S Λ A R B D Y : Type} {E t : ℕ}

/-! ## Secrets -/

/-- The secrets read from the answers `u`: secret `i` is `derive i (u i)`. -/
def secretsOf (derive : Fin E → Y → B) (u : Fin E → Y) : Fin E → B := fun i => derive i (u i)

/-- The secrets after the KDF step: independent uniform answers read through `derive`. -/
noncomputable def uSecrets [SampleableType Y] (derive : Fin E → Y → B) :
    ProbComp (Fin E → B) :=
  secretsOf derive <$> ($ᵗ (Fin E → Y))

/-- Secret `i` is `join i (l i) (r i)`, for the leaked parts `l` and independent uniform
    remainders `r i`. -/
noncomputable def splitSecrets [Fintype R] [SampleableType R] (join : Fin E → A → R → B)
    (l : Fin E → A) : ProbComp (Fin E → B) :=
  CommitReveal.uniformSecrets fun i => join i (l i)

/-- The secrets of `splitSecrets join l` have the leaked parts `l`. -/
theorem mem_support_splitSecrets [Fintype R] [SampleableType R] {join : Fin E → A → R → B}
    {l : Fin E → A} {x : Fin E → B} (hx : x ∈ support (splitSecrets join l)) :
    ∃ r : Fin E → R, x = fun i => join i (l i) (r i) := by
  simp only [splitSecrets, CommitReveal.uniformSecrets, support_map, Set.mem_image] at hx
  obtain ⟨r, _, rfl⟩ := hx
  exact ⟨r, rfl⟩

/-! ## The scheme -/

section scheme
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  [DecidableEq B] [SampleableType Y]
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The chain scheme with secrets derived from a seed: key generation draws `s ← seed`,
    and secret `i` is `derive i (H (kdfPt s i))`. Signing, verification and the variants
    are those of `Chain.scheme`. -/
noncomputable def kdfScheme : Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t :=
  { Chain.scheme len enc dec (uSecrets derive) allowed adm ht with
    keygen := fun H => do
      let s ← seed
      let x := secretsOf derive fun i => H (kdfPt s i)
      return (x, pkOf len enc dec H x) }

omit [SampleableType Y] in
/-- The chain scheme runs in the same way for any distribution of the secrets. -/
theorem run_scheme_secrets (secrets secrets' : ProbComp (Fin E → B)) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) :
    run (Chain.scheme len enc dec secrets allowed adm ht) H k a τ =
      run (Chain.scheme len enc dec secrets' allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

omit [SampleableType Y] in
/-- Wins against the chain scheme do not depend on the distribution of the secrets. -/
theorem wins_scheme_secrets (secrets secrets' : ProbComp (Fin E → B)) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    wins (Chain.scheme len enc dec secrets allowed adm ht) H k a ↔
      wins (Chain.scheme len enc dec secrets' allowed adm ht) H k a := by
  unfold wins
  rw [run_scheme_secrets len enc dec allowed adm ht secrets secrets']
  rfl

end scheme

/-! ## The game after the KDF step -/

section game
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)

/-- The game after the KDF step: the seed, the oracle, independent uniform answers `u` for
    the KDF points, and the tree that the adversary draws from the commitments and the leak
    of the secrets `derive i (u i)`. Only `KdfHit` reads the seed. -/
noncomputable def kdfGame [Fintype D] [DecidableEq D] [SampleableType Y]
    (lam : (Fin E → B) → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) :
    ProbComp (S × (D → Y) × (Fin E → Y) × Tree D Y (Sel E) B t) := do
  let s ← seed
  let H ← $ᵗ (D → Y)
  let u ← $ᵗ (Fin E → Y)
  let a ← adv (pkOf len enc dec H (secretsOf derive u), lam (secretsOf derive u))
  return (s, H, u, a)

/-- The adversary queries the KDF point of some entry under the seed `s`, in the run
    against the oracle `H` and the secrets `derive i (u i)`. -/
def KdfHit [DecidableEq B] [SampleableType Y]
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (s : S) (H : D → Y) (u : Fin E → Y)
    (a : Tree D Y (Sel E) B t) : Prop :=
  ∃ i, kdfPt s i ∈ queries (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) H
    (secretsOf derive u, pkOf len enc dec H (secretsOf derive u)) a Requests.empty

end game

end Kdf

end Chain

end Introspection.Malleable
