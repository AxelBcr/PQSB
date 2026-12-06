import Introspection.Malleable.CommitRevealChain
import Introspection.Malleable.CommitRevealExample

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
    answers `u` (`uSecrets`): `kdfTable s u H` is the oracle `H` with `u i` written at the
    point `kdfPt s i`, a uniform table when `u` and `H` are (`prEvent_kdfTable`), and it
    agrees with `H` on every chain point (`walk_kdfTable`). The two games differ only when
    the adversary queries a KDF point of the drawn seed (`KdfHit`, in `kdfGame`).

    Leak step. The secrets after the KDF step are written as a mixture: a leak value
    `l ← Lam`, then secrets `x ← G l` with `lam x = l`. `splitSecrets join l` is the
    instance in which secret `i` is `join i (l i) (r i)` for an independent uniform
    remainder `r i`.

    Facts shared by the proof files: `wins_kdfScheme` and `wins_scheme_secrets` (wins do
    not depend on key generation), `kdfTable_kdfPt`, `kdfTable_of_ne`, `walk_kdfTable`,
    `pkOf_kdfTable`, `prEvent_kdfTable`, `mem_support_splitSecrets`.

    Proof plan of the main theorems (`CommitRevealChainKdf.lean`).
    * `KdfSwap`: the game against `kdfScheme` is at most the leak game against
      `Chain.scheme` with the secrets `uSecrets derive`, plus `Pr[KdfHit]` in `kdfGame`.
    * `KdfHit`: `Pr[KdfHit] ≤ Q·κ`, since each query fixes at most one seed.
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

/-- The scheme with derived secrets runs as the chain scheme. -/
theorem run_kdfScheme (secrets : ProbComp (Fin E → B)) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) :
    run (kdfScheme len enc dec kdfPt seed derive allowed adm ht) H k a τ =
      run (Chain.scheme len enc dec secrets allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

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

/-- A win against the scheme with derived secrets is a win against the chain scheme. -/
theorem wins_kdfScheme (secrets : ProbComp (Fin E → B)) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    wins (kdfScheme len enc dec kdfPt seed derive allowed adm ht) H k a ↔
      wins (Chain.scheme len enc dec secrets allowed adm ht) H k a := by
  unfold wins
  rw [run_kdfScheme len enc dec kdfPt seed derive allowed adm ht secrets]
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

/-! ## The oracle with the KDF answers written in -/

section table
variable [DecidableEq D] (kdfPt : S → Fin E → D)

/-- The oracle `H` with the answer `u i` written at the KDF point `kdfPt s i` of each
    entry `i`. -/
def kdfTable (s : S) (u : Fin E → Y) (H : D → Y) : D → Y :=
  Program.overlay ((List.finRange E).map fun i => (kdfPt s i, u i)) H

/-- At a KDF point of the seed, `kdfTable` answers with its value. -/
theorem kdfTable_kdfPt {s : S} (hs : Function.Injective (kdfPt s)) (u : Fin E → Y)
    (H : D → Y) (i : Fin E) : kdfTable kdfPt s u H (kdfPt s i) = u i := by
  have hl : ((List.finRange E).map fun j => (kdfPt s j, u j)).lookup (kdfPt s i) = some (u i) := by
    refine lookup_eq_some_of_unique (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) ?_
    intro q hq hq1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    obtain rfl := hs hq1
    rfl
  simp [kdfTable, Program.overlay, hl]

/-- Off the KDF points of the seed, `kdfTable` is the oracle. -/
theorem kdfTable_of_ne {s : S} (u : Fin E → Y) (H : D → Y) {y : D}
    (hy : ∀ i, kdfPt s i ≠ y) : kdfTable kdfPt s u H y = H y := by
  have hl : ((List.finRange E).map fun i => (kdfPt s i, u i)).lookup y = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp only [bne_iff_ne, ne_eq]
    exact fun h => hy i h.symm
  simp [kdfTable, Program.overlay, hl]

variable {enc : Fin E → ℕ → B → D} (dec : Fin E → ℕ → Y → B)

/-- A walk never reads a KDF point, so it is the same under `kdfTable`. -/
theorem walk_kdfTable (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (s : S) (u : Fin E → Y)
    (H : D → Y) (e : Fin E) (d j : ℕ) (b : B) :
    walk enc dec (kdfTable kdfPt s u H) e d j b = walk enc dec H e d j b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ, walk_succ, ih, kdfTable_of_ne kdfPt u H fun i => hsep s i _ _ _]

/-- The commitments are the same under `kdfTable`. -/
theorem pkOf_kdfTable (len : Fin E → ℕ) (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (s : S)
    (u : Fin E → Y) (H : D → Y) (x : Fin E → B) :
    pkOf len enc dec (kdfTable kdfPt s u H) x = pkOf len enc dec H x :=
  funext fun e => walk_kdfTable kdfPt dec hsep s u H e 0 (len e) (x e)

omit [DecidableEq D] in
/-- Redrawing `u i` for an entry `i ∉ es` does not change the pairs of `es`. -/
theorem map_update_of_not_mem {s : S} {i : Fin E} {es : List (Fin E)} (hi : i ∉ es)
    (g : Fin E → Y) (v : Y) :
    es.map (fun j => (kdfPt s j, Function.update g i v j)) = es.map fun j => (kdfPt s j, g j) :=
  List.map_congr_left fun j hj => by
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)]

variable [Fintype D] [SampleableType Y]

/-- A uniform table is a uniform table with independent uniform answers written at the
    KDF points of the entries of `es` (no repeats). -/
theorem prEvent_overlay_kdf (s : S) :
    ∀ es : List (Fin E), es.Nodup → ∀ f : (D → Y) → ProbComp Prop,
      prEvent ($ᵗ (D → Y) >>= f) =
        prEvent ($ᵗ (Fin E → Y) >>= fun u => $ᵗ (D → Y) >>= fun H =>
          f (Program.overlay (es.map fun i => (kdfPt s i, u i)) H))
  | [], _, f => by
    simp only [List.map_nil, Program.overlay_nil]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | i :: es, hnd, f => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Program.overlay_cons]
    rw [Program.resample_fin i]
    simp only [Function.update_self, map_update_of_not_mem kdfPt hnd.1]
    rw [CommitReveal.prEvent_resample (kdfPt s i) f]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun v =>
      prEvent_overlay_kdf s es hnd.2 fun G => f (Function.update G (kdfPt s i) v)

/-- A uniform oracle is `kdfTable s u H` for independent uniform `u` and `H`. -/
theorem prEvent_kdfTable (s : S) (f : (D → Y) → ProbComp Prop) :
    prEvent ($ᵗ (D → Y) >>= f) =
      prEvent ($ᵗ (Fin E → Y) >>= fun u => $ᵗ (D → Y) >>= fun H => f (kdfTable kdfPt s u H)) :=
  prEvent_overlay_kdf kdfPt s (List.finRange E) (List.nodup_finRange E) f

end table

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
