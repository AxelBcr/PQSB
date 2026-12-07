import Introspection.Malleable.Chain.KdfDerive
import Introspection.Malleable.Chain.KdfLeak
import Introspection.Malleable.Chain.KdfSplit

/-! Proposition 1 for hash chains with secrets derived from a seed, and a leak of the
    secrets given to the adversary (issue #7 of PQSB: a hardware key derives the scalars
    from its recovery words, and a phone holds the top bits of each scalar).

    Model (`Chain/KdfBasic.lean`). The scheme is `Chain.scheme` with key generation
    replaced: a seed `s ← seed` is drawn, with `Pr[s = s₀] ≤ κ` for every `s₀`, and secret
    `i` is `derive i (H (kdfPt s i))` for the oracle `H : D → Y` at the KDF points
    `kdfPt s i`, which are pairwise distinct (`hkdf`) and never a chain point (`hsep`)
    (`kdfScheme`). The adversary receives the commitments and the leak `lam x` of the
    secrets `x` (`advantageLeak`, `advantageLeakDistinct`). After the KDF step the secrets
    are `derive i (u i)` for independent uniform `u` (`uSecrets`); their law is given as a
    mixture: a leak value `l ← Lam`, then secrets `x ← G l` with `lam x = l` (`hmix`,
    `hlam`), each `G l` with guessing probability at most `ε` given the other secrets.
    `Q` counts the adversary's queries only; write `M = |Y|`.

    * `advantageLeak_kdf_le`: the bound of `advantage_le_typed` with this `ε`, the
      probability of two equal secrets replaced by `(E choose 2)·ε`, plus `Q·κ`.
    * `advantageLeakDistinct_kdf_le`: the same for `advantage_distinct_le`, on keys with
      pairwise distinct commitments.
    * `advantageLeakDistinct_kdf_le_paper`: with every chain having a link, `L ≤ E` and
      `L² ≤ E`,

        `advantageLeakDistinct ≤ Q·κ + (Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M
                                  + (E choose 2)·ε`.

    * `advantageLeakDistinct_kdf_split_le_paper`: the instance in which `σ : Y ≃ A × R`
      splits each answer into a leaked part in `A` and a remainder in `R`, secret `i` is
      `join i a r`, and the leak is the parts in `A`: `ε = 1/|R|`.

    PQSB. With 256-bit answers read as 32-byte secrets and a leak of the top `b₀` bits
    of each, `|R| = 2^(256 - b₀)`, so `ε = 2^-(256 - b₀)` (`2^-205` for `b₀ = 51`); a seed
    of `k` bits gives `κ = 2^-k`, and the term `Q·2^-k` caps the security of coins at
    rest at `k` bits (128 for 12 recovery words, 256 for 24).

    Proof. The KDF step (`Kdf.swap_le`, an instance of `Derive.swap_le`): under a uniform
    oracle, the answers at the KDF points of the seed are uniform and independent of the rest
    of the oracle (`Derive.prEvent_swapTable`). Signing, verification and the commitments never
    read a KDF point, so the game is the game with the secrets `uSecrets derive` unless the
    adversary queries a KDF point of the seed (`KdfHit`). Each query is a KDF point of at most
    one seed, and the seed is independent of the rest of that game: `Pr[KdfHit] ≤ Q·κ`
    (`Kdf.kdfHit_le`, an instance of `Derive.hit_le`). The leak step (`Kdf.leak_le`): given the
    leak value `l`, the adversary is `fun p => adv (p, l)` against the secrets `G l`, and the
    bound of `advantage_le_typed` (or `advantage_distinct_le`) for `G l` does not depend on `l`
    once `Pr[two secrets of G l coincide] ≤ (E choose 2)·ε`
    (`CommitReveal.not_injective_le`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

variable {S Λ B D Y : Type} {E t L : ℕ}
  [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains with secrets derived from a seed of guessing probability
    `κ` through the oracle, with a leak of the secrets given to the adversary: the bound of
    `advantage_le_typed` with the guessing probability `ε` of the secrets given the leak,
    plus `Q·κ`. -/
theorem advantageLeak_kdf_le (hL : ∀ e, len e ≤ L)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hkdf : Function.Injective (Function.uncurry kdfPt))
    (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b)
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ)
    (lam : (Fin E → B) → Λ) (Lam : ProbComp Λ) (G : Λ → ProbComp (Fin E → B))
    (hmix : uSecrets derive =ᵈ (Lam >>= G))
    (hlam : ∀ l ∈ support Lam, ∀ x ∈ support (G l), lam x = l)
    (ε : ℝ≥0∞) (hε : ∀ l ∈ support Lam, CommitReveal.GuessBound (G l) ε)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageLeak (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
        (fun k => lam k.1) adv ≤
      (Q : ℝ≥0∞) * κ +
      ((Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + 1 : ℕ) : ℝ≥0∞) *
          ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        (((E.choose 2 : ℕ) : ℝ≥0∞) * ε +
          ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) *
            ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y)) := by
  have hc : ∀ l ∈ support Lam,
      Pr{let w ← experiment (Chain.scheme len enc dec (G l) allowed adm ht)
          (fun p => adv (p, l))}[
        wins (Chain.scheme len enc dec (G l) allowed adm ht) w.1 w.2.1 w.2.2 ∧ True] ≤
      (Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + 1 : ℕ) : ℝ≥0∞) *
          ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        (((E.choose 2 : ℕ) : ℝ≥0∞) * ε +
          ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) *
            ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
    intro l hl
    simp only [and_true]
    exact (advantage_le_typed len enc dec (G l) allowed adm ht hL hcoh F hinj hfib ε (hε l hl)
      (fun p => adv (p, l)) Q fun p a ha => hQ (p, l) a ha).trans
      (add_le_add le_rfl (add_le_add (CommitReveal.not_injective_le (G l) ε (hε l hl)) le_rfl))
  have h1 := swap_le len enc dec kdfPt seed derive allowed adm ht hkdf hsep lam adv
    fun _ => True
  have h2 := kdfHit_le len enc dec kdfPt seed derive allowed adm ht hkdf κ hκ lam adv Q hQ
  have h3 := leak_le len enc dec allowed adm ht (uSecrets derive) Lam G hmix lam hlam adv
    (fun _ => True) _ hc
  have h0 : advantageLeak (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
      (fun k => lam k.1) adv =
      Pr{let w ← experimentLeak (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
          (fun k => lam k.1) adv}[
        wins (kdfScheme len enc dec kdfPt seed derive allowed adm ht) w.1 w.2.1 w.2.2 ∧
          True] := by
    simp only [and_true]
    rfl
  rw [h0, add_comm ((Q : ℝ≥0∞) * κ)]
  exact h1.trans (add_le_add h3 h2)

/-- `advantageLeak_kdf_le` on keys with pairwise distinct commitments, when a last link
    never gives the value of an inner link or of a secret: the bound of
    `advantage_distinct_le`, plus `Q·κ`. -/
theorem advantageLeakDistinct_kdf_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hkdf : Function.Injective (Function.uncurry kdfPt))
    (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b)
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ)
    (lam : (Fin E → B) → Λ) (Lam : ProbComp Λ) (G : Λ → ProbComp (Fin E → B))
    (hmix : uSecrets derive =ᵈ (Lam >>= G))
    (hlam : ∀ l ∈ support Lam, ∀ x ∈ support (G l), lam x = l)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ l ∈ support Lam, ∀ x ∈ support (G l), ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : ∀ l ∈ support Lam, CommitReveal.GuessBound (G l) ε)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageLeakDistinct (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
        (fun k => lam k.1) adv ≤
      (Q : ℝ≥0∞) * κ +
      ((Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + 1 : ℕ) : ℝ≥0∞) *
          ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        (((E.choose 2 : ℕ) : ℝ≥0∞) * ε +
          ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y)) := by
  have hc : ∀ l ∈ support Lam,
      Pr{let w ← experiment (Chain.scheme len enc dec (G l) allowed adm ht)
          (fun p => adv (p, l))}[
        wins (Chain.scheme len enc dec (G l) allowed adm ht) w.1 w.2.1 w.2.2 ∧
          Function.Injective w.2.1.2] ≤
      (Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
        ((Q + 1 : ℕ) : ℝ≥0∞) *
          ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        (((E.choose 2 : ℕ) : ℝ≥0∞) * ε +
          ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) :=
    fun l hl =>
      (advantage_distinct_le len enc dec (G l) allowed adm ht hL hlen hcoh F hinj hfib
        ⟨hdisj.1, hdisj.2 l hl⟩ ε (hε l hl) (fun p => adv (p, l)) Q
        fun p a ha => hQ (p, l) a ha).trans
      (add_le_add le_rfl (add_le_add (CommitReveal.not_injective_le (G l) ε (hε l hl)) le_rfl))
  have h1 := swap_le len enc dec kdfPt seed derive allowed adm ht hkdf hsep lam adv
    fun k => Function.Injective k.2
  have h2 := kdfHit_le len enc dec kdfPt seed derive allowed adm ht hkdf κ hκ lam adv Q hQ
  have h3 := leak_le len enc dec allowed adm ht (uSecrets derive) Lam G hmix lam hlam adv
    (fun k => Function.Injective k.2) _ hc
  rw [add_comm ((Q : ℝ≥0∞) * κ)]
  exact h1.trans (add_le_add h3 h2)

/-- `advantageLeakDistinct_kdf_le` in the form printed in the paper, for chains with at
    least one link, `L ≤ E` and `L² ≤ E`:
    `Q·κ + (Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M + (E choose 2)·ε`. -/
theorem advantageLeakDistinct_kdf_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hkdf : Function.Injective (Function.uncurry kdfPt))
    (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b)
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ)
    (lam : (Fin E → B) → Λ) (Lam : ProbComp Λ) (G : Λ → ProbComp (Fin E → B))
    (hmix : uSecrets derive =ᵈ (Lam >>= G))
    (hlam : ∀ l ∈ support Lam, ∀ x ∈ support (G l), lam x = l)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ l ∈ support Lam, ∀ x ∈ support (G l), ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : ∀ l ∈ support Lam, CommitReveal.GuessBound (G l) ε)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageLeakDistinct (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
        (fun k => lam k.1) adv ≤
      (Q : ℝ≥0∞) * κ +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + ε) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * ε := by
  refine (advantageLeakDistinct_kdf_le len enc dec kdfPt seed derive allowed adm ht hL hlen
    hcoh F hinj hfib hkdf hsep κ hκ lam Lam G hmix hlam hdisj ε hε adv Q hQ).trans ?_
  obtain ⟨E', hE'⟩ : ∃ E', E' = ∑ e, len e := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ e, (len e - 1) := ⟨_, rfl⟩
  have hW : (∑ e, (len e - 1 + F * min (len e) 1)) = A + F * E := by
    rw [hA, Finset.sum_congr rfl fun e _ => show len e - 1 + F * min (len e) 1 = len e - 1 + F by
      rw [Nat.min_eq_right (hlen e), Nat.mul_one], Finset.sum_add_distrib]
    simp [mul_comm]
  rw [hW, ← hE', ← hA]
  have hN : Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' ≤
      2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) := by
    have hF1 : F * (Q * L) ≤ F * (Q * E) := Nat.mul_le_mul_left F (Nat.mul_le_mul_left Q hLE)
    have hF2 : F * (L * L) ≤ F * E := Nat.mul_le_mul_left F hL2
    nlinarith [hF1, hF2, Nat.zero_le (Q * A * E')]
  have hNc : ((Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' : ℕ) : ℝ≥0∞) ≤
      ((2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hN
  calc _ = (Q : ℝ≥0∞) * κ +
        ((Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' : ℕ) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * ε := by
        simp only [div_eq_mul_inv]; push_cast; ring
    _ ≤ (Q : ℝ≥0∞) * κ +
        ((2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) : ℕ) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * ε := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; push_cast; ring

/-- `advantageLeakDistinct_kdf_le_paper` for answers split by `σ : Y ≃ A × R` into a
    leaked part and a uniform remainder: secret `i` is `join i a r` for `(a, r) = σ y`,
    and the leak is the parts in `A`. Then `ε = 1/|R|`; for 32-byte secrets with the top
    `b₀` bits leaked, `|R| = 2^(256 - b₀)`. -/
theorem advantageLeakDistinct_kdf_split_le_paper {A R : Type} [Fintype A] [SampleableType A]
    [Fintype R] [SampleableType R] (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hkdf : Function.Injective (Function.uncurry kdfPt))
    (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b)
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ)
    (σ : Y ≃ A × R) (join : Fin E → A → R → B) (hjoin : ∀ i a, Function.Injective (join i a))
    (hder : ∀ i y, derive i y = join i (σ y).1 (σ y).2)
    (lam : (Fin E → B) → Fin E → A)
    (hlam : ∀ (l : Fin E → A) (r : Fin E → R), lam (fun i => join i (l i) (r i)) = l)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ e i y a r, dec e (len e - 1) y ≠ join i a r)
    (adv : Adversary D Y ((Fin E → B) × (Fin E → A)) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageLeakDistinct (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
        (fun k => lam k.1) adv ≤
      (Q : ℝ≥0∞) * κ +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) *
          (2 * (F : ℝ≥0∞) / Fintype.card Y + (Fintype.card R : ℝ≥0∞)⁻¹) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ :=
  advantageLeakDistinct_kdf_le_paper len enc dec kdfPt seed derive allowed adm ht hL hlen hLE
    hL2 hcoh F hinj hfib hkdf hsep κ hκ lam ($ᵗ (Fin E → A)) (splitSecrets join)
    (uSecrets_eq_split σ join derive hder)
    (fun l _ x hx => by
      obtain ⟨r, rfl⟩ := mem_support_splitSecrets hx
      exact hlam l r)
    ⟨hdisj.1, fun l _ x hx e e' y => by
      obtain ⟨r, rfl⟩ := mem_support_splitSecrets hx
      exact hdisj.2 e e' y (l e') (r e')⟩
    (Fintype.card R : ℝ≥0∞)⁻¹
    (fun l _ => CommitReveal.uniformSecrets_guessBound _ fun i => hjoin i (l i)) adv Q hQ

end Kdf

end Introspection.Malleable.Chain
