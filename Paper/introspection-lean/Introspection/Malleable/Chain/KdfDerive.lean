import Introspection.Malleable.Chain.DeriveSwap
import Introspection.Malleable.Chain.DeriveHit

/-! Secrets derived from a seed: the KDF step and the seed hit, as instances of seed
    derivation (`Chain/DeriveBasic.lean`).

    The KDF is seed derivation for the key type `(Fin E → B) × (Fin E → B)` (the secrets and
    their commitments), the items `Fin E`, the point map `kdfPt` and the derivation `keyOf`:
    from the answers `u`, secret `i` is `derive i (u i)`, and the commitments are those of the
    secrets under the oracle. Then `kdfScheme` is `Derive.coreScheme` with `core = id` and the
    key generation `Derive.realGen seed kdfPt (keyOf ..)` (`kdfScheme_eq_core`, by `rfl`);
    the chain scheme with the secrets `uSecrets derive` is the scheme of the ideal key
    generation `Derive.idealGen (keyOf ..)`, and `kdfGame` is `Derive.swapGame`, for the leak
    `fun k => lam k.1`. These two are equal only up to the sampler of the answers: `uSecrets`
    and `kdfGame` draw `$ᵗ (Fin E → Y)` with `instSampleableTypeFinFunc`, while
    `Derive.idealGen` and `Derive.swapGame` draw `$ᵗ (J → Y)` with
    `instSampleableTypePiFintype`, so the probabilities are related by
    `prEvent_uniformSample_bind_congr` (`prEvent_chainScheme`, `prEvent_kdfGame`), not by
    `rfl`. `KdfHit` is `Derive.SwapHit`, by unfolding.

    * `swap_le`: a win with a key in `P` in the leak game against `kdfScheme` has at most
      the probability of a win with a key in `P` in the leak game against `Chain.scheme`
      with the secrets `uSecrets derive`, plus the probability of `KdfHit` in `kdfGame`. This
      is `Derive.swap_le` (`Chain/DeriveSwap.lean`).
    * `kdfHit_le`: in `kdfGame`, the adversary queries a KDF point of the seed with
      probability at most `Q·κ`, when the seed takes each value with probability at most
      `κ`. This is `Derive.hit_le` (`Chain/DeriveHit.lean`).

    The proofs of these two used to be in the files `KdfSwap` and `KdfHit` of this folder;
    they are those of `Derive.swap_le` and `Derive.hit_le`, and the oracle table that the
    first one used, which nothing else uses, is in `Legacy/KdfTable.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

section key
variable {S B D Y : Type} {E : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (kdfPt : S → Fin E → D) (derive : Fin E → Y → B)

/-- The key of the answers `u`: the secrets `derive i (u i)` and their commitments under `H`. -/
def keyOf (u : Fin E → Y) (H : D → Y) : (Fin E → B) × (Fin E → B) :=
  (secretsOf derive u, pkOf len enc dec H (secretsOf derive u))

/-- `keyOf` reads the oracle only off the KDF points, which are never chain points. -/
theorem readsOff_keyOf (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (u : Fin E → Y) :
    Fav.ReadsOff kdfPt (keyOf len enc dec derive u) :=
  fun _ _ h => Prod.ext rfl
    (Fav.pkOf_congr len dec (fun e k b => h _ fun s i => hsep s i e k b) _)

end key

section bridge
variable {S Λ B D Y : Type} {E t : ℕ}
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The scheme with derived secrets is the scheme of keys of `Derive.realGen`. -/
theorem kdfScheme_eq_core [DecidableEq B] [SampleableType Y] :
    kdfScheme len enc dec kdfPt seed derive allowed adm ht =
      Derive.coreScheme len enc dec (uSecrets derive) allowed adm ht id
        (Derive.realGen seed kdfPt (keyOf len enc dec derive)) := rfl

/-- An event of `kdfGame` has the probability that it has in `Derive.swapGame`. -/
theorem prEvent_kdfGame [Fintype D] [DecidableEq D] [SampleableType Y] (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (Q : S × (D → Y) × (Fin E → Y) × Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← kdfGame len enc dec seed derive lam adv}[Q w] =
      Pr{let w ← Derive.swapGame seed (keyOf len enc dec derive) id (fun k => lam k.1) adv}[
        Q w] := by
  simp only [kdfGame, Derive.swapGame, Fav.draw, keyOf, id, prEvent_norm]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun s => ?_
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  exact prEvent_uniformSample_bind_congr _ _ _

/-- The leak game against the chain scheme with the secrets `uSecrets derive` has the
    probabilities of the leak game against the scheme of keys of `Derive.idealGen`. -/
theorem prEvent_chainScheme [Fintype D] [SampleableType Y] [DecidableEq B]
    (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) :
    Pr{let w ← experimentLeak (Chain.scheme len enc dec (uSecrets derive) allowed adm ht)
        (fun k => lam k.1) adv}[
      wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) w.1 w.2.1 w.2.2 ∧
        P w.2.1] =
      Pr{let w ← experimentLeak (Derive.coreScheme len enc dec (uSecrets derive) allowed adm ht id
          (Derive.idealGen (keyOf len enc dec derive))) (fun k => lam k.1) adv}[
        wins (Derive.coreScheme len enc dec (uSecrets derive) allowed adm ht id
          (Derive.idealGen (keyOf len enc dec derive))) w.1 w.2.1 w.2.2 ∧ P w.2.1] := by
  have hk : ∀ H : D → Y, (Chain.scheme len enc dec (uSecrets derive) allowed adm ht).keygen H =
      (do let x ← uSecrets derive; return (x, pkOf len enc dec H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (Chain.scheme len enc dec (uSecrets derive) allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [experimentLeak, hk, hpk, Derive.coreScheme_keygen, Derive.coreScheme_pk,
    Derive.wins_coreScheme len enc dec (uSecrets derive) allowed adm ht id
      (Derive.idealGen (keyOf len enc dec derive)) (uSecrets derive), prEvent_norm]
  simp only [Derive.idealGen, Fav.draw, uSecrets, keyOf, id, prEvent_norm]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  exact prEvent_uniformSample_bind_congr _ _ _

end bridge

section step
variable {S Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The KDF step: the game against derived secrets is the game against independent uniform
    answers read through `derive`, unless the adversary queries a KDF point of the seed. -/
theorem swap_le (hkdf : Function.Injective (Function.uncurry kdfPt))
    (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) :
    Pr{let w ← experimentLeak (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
        (fun k => lam k.1) adv}[
      wins (kdfScheme len enc dec kdfPt seed derive allowed adm ht) w.1 w.2.1 w.2.2 ∧
        P w.2.1] ≤
      Pr{let w ← experimentLeak (Chain.scheme len enc dec (uSecrets derive) allowed adm ht)
          (fun k => lam k.1) adv}[
        wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) w.1 w.2.1 w.2.2 ∧
          P w.2.1] +
      Pr{let w ← kdfGame len enc dec seed derive lam adv}[
        KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have h := Derive.swap_le len enc dec (uSecrets derive) seed kdfPt allowed adm ht
    (fun s i j h => congrArg Prod.snd (@hkdf (s, i) (s, j) h)) hsep (keyOf len enc dec derive)
    (readsOff_keyOf len enc dec kdfPt derive hsep) id (fun k => lam k.1) adv P
  rw [kdfScheme_eq_core len enc dec kdfPt seed derive allowed adm ht,
    prEvent_chainScheme len enc dec derive allowed adm ht lam adv P,
    prEvent_kdfGame len enc dec seed derive lam adv
      (fun w => KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)]
  exact h

/-- Each adversary query is a KDF point of at most one seed: the adversary queries a KDF
    point of the drawn seed with probability at most `Q·κ`. -/
theorem kdfHit_le (hkdf : Function.Injective (Function.uncurry kdfPt)) (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← kdfGame len enc dec seed derive lam adv}[
      KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  rw [prEvent_kdfGame len enc dec seed derive lam adv
    (fun w => KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)]
  exact Derive.hit_le len enc dec (uSecrets derive) seed kdfPt allowed adm ht hkdf κ hκ
    (keyOf len enc dec derive) id (fun k => lam k.1) adv Q hQ

end step

end Kdf

end Introspection.Malleable.Chain
