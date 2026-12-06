import Introspection.Malleable.Chain.Fresh
import Introspection.Malleable.Chain.Guess
import Introspection.Malleable.Chain.Coincide

/-! Proposition 1 of the paper (`prop:hash`) for hash chains.

    The scheme is `Chain.scheme`: one random oracle `H : X → X`, entry `e` has a
    chain of length `len e ≤ L` and commits to `H^[len e] (x e)`, an opening at
    depth `d` is `H^[d] (x e)`, and a variant may only use openings that follow
    from the replies by hashing forward along the same chain. Write
    `E' = ∑ e, len e` for the number of links and `M = |X|`. For every adversary
    with at most `Q` oracle queries in the game of Definition 4,

      `advantage ≤ Q·E'/M + (Q+L)·L/M + (Q+1)·(E·ε + E''/M)
                    + Pr[two secrets coincide] + E'·(E+E')/M`     (`advantage_le`)

    where `ε` bounds the guessing probability of a secret given the others and
    `E'' = ∑ e, (len e - 1)` (`= E' - E` when every chain has a link). `Q`
    counts the adversary's queries only: the evaluations made by key
    generation, signing and verification are not counted, and verification is
    paid by the term `(Q+L)·L/M`. If every chain has a link, `L ≤ E` and
    `L² ≤ E + E'`, and the secrets are distinct, this is the bound printed in the
    paper plus the last term:

      `advantage ≤ (Q+1)·E'·(2/M + ε) + E'·(E+E')/M`              (`advantage_le_paper`)

    The PQSB layouts satisfy these numerical conditions (`L ≤ 3`, `E ≥ 79`,
    every chain has a link). Their links are different hash functions and their
    secrets are wider than the hash values, which this model does not capture
    (see `Chain/Basic.lean`); in particular `ε ≥ 1/M` here.

    Proof. `Chain.advantage_eq_ideal` replaces the oracle by uniform links
    programmed into a uniform background table. If the chain values are
    distinct, a win falls in one of three cases (`wins_imp`). Let `s` be the
    first opening of the output that does not follow from the replies, for the
    selection `(e, d)`, and follow its verification `s, H s, ...` up to the first
    point that is the chain value of `e` at the matching depth.
    * That point is `s` itself: `s` is an undisclosed chain value
      (`Chain.guessHit_le`).
    * Otherwise the step before it is not a chain point and the background table
      maps it onto a link. The adversary queried it (`Chain.advHit_le`), or only
      verification did (`Chain.verHit_le`).
    The chain values coincide with probability at most the last two terms
    (`Chain.not_distinct_le`). Coincidences are real wins in this game: when two
    chains merge, a value derived from one entry's reply or commitment can open
    another entry, and it is not a variant. Such a win still needs the forger to
    pick a coinciding pair; we know no attack that wins this way with a
    probability beyond the other terms, and we do not prove that the last term
    is necessary. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {X : Type} {E t L : ℕ} (len : Fin E → ℕ)

section imp
variable [DecidableEq X] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- With distinct chain values, a win of the ideal game is one of the three events. -/
theorem wins_imp {x : Fin E → X} {ℓ : Fin E → Fin L → X} {g : X → X}
    {a : Tree X X (Sel E) X t} (hD : Distinct len x ℓ)
    (hw : wins (scheme len secrets allowed adm ht) (table len x ℓ g)
      (x, pkOf len (table len x ℓ g) x) a) :
    AdvHit len secrets allowed adm ht x ℓ g a ∨ VerHit len secrets allowed adm ht x ℓ g a ∨
      GuessHit len secrets allowed adm ht x ℓ g a := by
  classical
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  have hV : Valid len (table len x ℓ g) (pkOf len (table len x ℓ g) x) n s := by
    have h := hver
    simp only [scheme, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hnf : ∃ i, ¬ Follows (table len x ℓ g) τ (n i) (s i) := by
    by_contra hall
    push Not at hall
    exact hmall ⟨hver, hall⟩
  obtain ⟨i₀, hdec⟩ : ∃ i₀, decisive (table len x ℓ g) n s τ = some i₀ := by
    obtain ⟨i, hi⟩ := hnf
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i, List.mem_finRange i, ?_⟩)
    simpa using hi
  have hsel : decSel len secrets allowed adm ht x ℓ g a = some (n i₀, s i₀) := by
    unfold decSel outcome
    rw [hrun]
    simp [hdec]
  rcases hn : n i₀ with ⟨e, d⟩
  have hVi := hV i₀
  rw [hn] at hVi hsel
  obtain ⟨hd, hver₀⟩ := hVi
  have htop : (table len x ℓ g)^[len e - d] (s i₀) = chainVal x ℓ e (d + (len e - d)) := by
    rw [hver₀, Nat.add_sub_cancel' hd.le]
    exact iterate_table len hD g le_rfl
  have hex : ∃ k, k ≤ len e - d ∧
      (table len x ℓ g)^[k] (s i₀) = chainVal x ℓ e (d + k) := ⟨_, le_rfl, htop⟩
  obtain ⟨hk, hkv⟩ := Nat.find_spec hex
  rcases hk0 : Nat.find hex with _ | j
  · right; right
    refine ⟨e, d, hd, ?_⟩
    rw [hk0] at hkv
    have hs : s i₀ = chainVal x ℓ e d := by simpa using hkv
    rw [hsel, hs]
  · rw [hk0] at hk hkv
    have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
    have hne : (table len x ℓ g)^[j] (s i₀) ≠ chainVal x ℓ e (d + j) :=
      fun h => hmin ⟨by omega, h⟩
    have hstep : table len x ℓ g ((table len x ℓ g)^[j] (s i₀)) = chainVal x ℓ e (d + j + 1) := by
      rw [← Function.iterate_succ_apply' (table len x ℓ g) j (s i₀)]
      exact hkv
    have hnp : ¬ Programmed len x ℓ ((table len x ℓ g)^[j] (s i₀)) := by
      rintro ⟨e', k', hk', hy⟩
      have h1 := table_chainVal len hD g hk'
      rw [hy, hstep] at h1
      obtain ⟨rfl, hkk⟩ := hD e' (k' + 1) e (d + j + 1) hk' (by omega) h1.symm
      exact hne (by rw [← hy]; congr 1; omega)
    have hg : g ((table len x ℓ g)^[j] (s i₀)) = chainVal x ℓ e (d + j + 1) := by
      rw [← table_of_not_programmed len x ℓ g hnp]
      exact hstep
    by_cases hq : (table len x ℓ g)^[j] (s i₀) ∈ advQueries len secrets allowed adm ht x ℓ g a
    · exact Or.inl ⟨_, hq, hnp, e, d + j + 1, by omega, by omega, hg.symm⟩
    · exact Or.inr (Or.inl ⟨e, d, s i₀, j, hsel, by omega, hq, hnp, hg⟩)

end imp

variable [Fintype X] [DecidableEq X] [SampleableType X] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains, in the random-oracle model, for an arbitrary
    distribution of the secrets in which each secret has guessing probability at
    most `ε` given the others. -/
theorem advantage_le (hL : ∀ e, len e ≤ L) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme len secrets allowed adm ht) adv ≤
      (Q : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X +
      ((Q + L : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) / Fintype.card X +
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card X) +
      (Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, len e : ℕ) : ℝ≥0∞) * ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X) := by
  classical
  rw [advantage_eq_ideal len secrets allowed adm ht hL adv]
  have hsplit : Pr{let w ← idealGame (L := L) len secrets adv}[
      wins (scheme len secrets allowed adm ht) (table len w.1 w.2.1 w.2.2.1)
        (w.1, pkOf len (table len w.1 w.2.1 w.2.2.1) w.1) w.2.2.2] ≤
      Pr{let w ← idealGame (L := L) len secrets adv}[¬ Distinct len w.1 w.2.1 ∨
        ((Distinct len w.1 w.2.1 ∧ AdvHit len secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        ((Distinct len w.1 w.2.1 ∧ VerHit len secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        (Distinct len w.1 w.2.1 ∧
          GuessHit len secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)))] := by
    refine prEvent_mono _ _ _ fun w hw => ?_
    by_cases hD : Distinct len w.1 w.2.1
    · rcases wins_imp len secrets allowed adm ht hD hw with h | h | h
      · exact Or.inr (Or.inl ⟨hD, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hD, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hD, h⟩))
    · exact Or.inl hD
  have hND : Pr{let w ← idealGame (L := L) len secrets adv}[¬ Distinct len w.1 w.2.1] ≤
      Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → X)}[¬ Distinct len x ℓ] := by
    simp only [idealGame, prEvent_norm]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
    conv_rhs => rw [← bind_pure_comp]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
    by_cases h : Distinct len x ℓ
    · simp [h]
    · exact le_of_le_of_eq (prEvent_le_one _) (by simp [h])
  calc _ ≤ _ := hsplit
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
        (add_le_add le_rfl (prEvent_or_le _ _ _))))
    _ ≤ (Pr{let x ← secrets}[¬ Function.Injective x] +
          ((∑ e, len e : ℕ) : ℝ≥0∞) * ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X) +
        ((Q : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X +
          (((Q + L : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) / Fintype.card X +
          ((Q + 1 : ℕ) : ℝ≥0∞) *
            ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card X))) :=
        add_le_add (hND.trans (not_distinct_le len secrets hL))
          (add_le_add (advHit_le (L := L) len secrets allowed adm ht adv Q hQ)
            (add_le_add (verHit_le len secrets allowed adm ht hL adv Q hQ)
              (guessHit_le len secrets allowed adm ht hL ε hε adv Q hQ)))
    _ = _ := by ring

/-- Proposition 1 for hash chains with the constants printed in the paper,
    `(Q+1)·E'·(2/M + ε)`, plus the coincidence term `E'·(E+E')/M`, for distinct
    secrets, chains with at least one link, `L ≤ E` and `L² ≤ E + E'`. -/
theorem advantage_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (hLE : L ≤ E)
    (hL2 : L * L ≤ E + ∑ e, len e) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinj : ∀ x ∈ support secrets, Function.Injective x)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme len secrets allowed adm ht) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) *
          (2 * (Fintype.card X : ℝ≥0∞)⁻¹ + ε) +
        ((∑ e, len e : ℕ) : ℝ≥0∞) * ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X := by
  classical
  have h := advantage_le len secrets allowed adm ht hL ε hε adv Q hQ
  have hz : Pr{let x ← secrets}[¬ Function.Injective x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinj x hx))
  rw [hz, zero_add] at h
  refine h.trans ?_
  obtain ⟨E', hE'⟩ : ∃ E', E' = ∑ e, len e := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ e, (len e - 1) := ⟨_, rfl⟩
  rw [← hE'] at hL2 ⊢
  rw [← hA]
  have hAE : A + E = E' := by
    have h1 : (∑ e : Fin E, (len e - 1)) + ∑ _e : Fin E, 1 = ∑ e, len e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hlen e)
    simpa [hA, hE'] using h1
  have hN : Q * E' + (Q + L) * L + (Q + 1) * A ≤ 2 * (Q + 1) * E' := by
    have hQL : Q * L ≤ Q * E := Nat.mul_le_mul_left Q hLE
    subst hAE
    nlinarith [hQL, hL2]
  have hNc : ((Q * E' + (Q + L) * L + (Q + 1) * A : ℕ) : ℝ≥0∞) ≤ ((2 * (Q + 1) * E' : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hN
  have hEE : (E : ℝ≥0∞) ≤ (E' : ℝ≥0∞) := Nat.cast_le.mpr (by omega)
  calc _ = ((Q * E' + (Q + L) * L + (Q + 1) * A : ℕ) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε +
        (E' : ℝ≥0∞) * ((E + E' : ℕ) : ℝ≥0∞) / Fintype.card X := by
        simp only [div_eq_mul_inv]; push_cast; ring
    _ ≤ ((2 * (Q + 1) * E' : ℕ) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (E' : ℝ≥0∞) * ε +
        (E' : ℝ≥0∞) * ((E + E' : ℕ) : ℝ≥0∞) / Fintype.card X := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; push_cast; ring

end Introspection.Malleable.Chain
