import Introspection.Malleable.Chain.Program
import Introspection.Malleable.Chain.Fresh
import Introspection.Malleable.Chain.Guess
import Introspection.Malleable.Chain.Coincide

/-! Proposition 1 of the paper (`prop:hash`) for hash chains.

    The scheme is `Chain.scheme`: link `k` of entry `e` takes a value `b` to
    `dec e k (H (enc e k b))` for one random oracle `H : D → Y`; entry `e` has a
    chain of length `len e ≤ L` and commits to its last value; a variant may only
    use openings that follow from the replies by walking forward along the same
    chain. Write `M = |Y|`, `E' = ∑ e, len e` for the links and
    `E'' = ∑ e, (len e - 1)` for the inner links, all links but the last of each
    chain. Inner links read the answer injectively (`hinj`); every link reads it
    with fibres of at most `F` answers (`hfib`), so a uniform answer is read as a
    given value with probability at most `F/M`. `ε` bounds the guessing
    probability of a secret given the others. `Q` counts the adversary's queries
    only: key generation, signing and verification are not counted, and
    verification is paid by the term `(Q+L)·L·F/M`.

    * `advantage_le_typed`: for every adversary with at most `Q` queries,

        `advantage ≤ Q·W/M + (Q+L)·L·F/M + (Q+1)·(E·ε + E''/M)
                      + Pr[two secrets coincide] + W·(E+E')/M`

      with `W = ∑ e, (len e - 1 + F·min (len e) 1)` (`= E'' + F·E` when every
      chain has a link).
    * `advantage_distinct_le`: if every chain has a link and a last link never
      gives the value of an inner link or of a secret (`hdisj`), the probability
      of a win with a key whose commitments are pairwise distinct
      (`advantageDistinct`) has `Pr[two secrets coincide] + E''·E'/M` as its last
      terms.
    * `advantage_distinct_le_paper`: with distinct secrets, every chain having a
      link, `L ≤ E` and `L² ≤ E`,

        `advantageDistinct ≤ (Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M`.

    * `advantage_le`, `advantage_le_paper`: one oracle `H : X → X` applied
      repeatedly (`iterScheme`, stated with iterates `H^[k]`; `iterScheme_eq`
      shows it is the instance `B = D = Y = X`, `enc` and `dec` the identity),
      `F = 1`.

    PQSB. `Y` is the 256-bit strings and `F/M = 2^-160` (`Chain/Basic.lean`).
    The inner links are SHA256 read as 32 bytes and the last links RIPEMD160 or
    SHA1 read as 20 bytes, so `hdisj` holds when no secret is a 20-byte string:
    the fixed `r` (`x`-coordinate of `G/2`) takes 21 bytes, so every opening
    `Σ = (r, s)` has at least 29, and `x_e` has 32. `advantage_distinct_le_paper`
    is then the bound printed in the paper, with the `E` entries in place of the
    `E'` links and with no limit on `χ` from the hash width, plus
    `(Q+1)·E''·(E'+2)·2^-256`, below `2^-237·(Q+1)` at the deployed counts
    (`E''·(E'+2) ≤ 371220 < 2^19` for PQSB-legacy, `≤ 24420` for PQSB-segwit).

    Deployed keys. The PQSB-legacy builder draws a secret again, under the same
    hash functions, when its commitment repeats an earlier one or parses as a
    strict DER signature; the PQSB-segwit builder refuses a key with two equal
    commitments, and the user may run it again.
    `Chain.RerunMul.advantage_rerun_le_mul_paper` (`CommitRevealChainRerun.lean`)
    covers PQSB-segwit for every cap `N ≥ T` on the runs, with a factor `(1 - ρ)⁻¹`,
    `ρ = (E·(E-1)/2)·F/M`. `Chain.Redraw.advantage_redraw_cap_le_paper`
    (`CommitRevealChainRedrawCap.lean`) covers PQSB-legacy for every cap `N ≥ T` on the
    draws (`T = 7` in `PQSB.legacy_at_rest`, `T = 1` in `PQSB.segwit_at_rest`).
    `PQSB.legacy_at_rest` and `PQSB.segwit_at_rest` (`PQSB/AtRest.lean`)
    instantiate both with the builders' byte strings and samplers, per key and for
    classical queries: `(Q+1)·2^-150` for at most 400 commitments and `(Q+1)·2^-152` for
    at most 110. `PQSB.legacy_at_rest_real` and `PQSB.segwit_at_rest_real`
    (`PQSB/AtRestReal.lean`) pass both to the builders without a cap, with the law of a
    loop taken as the supremum over its fuel.

    Proof. `Chain.experiment_eq_ideal` replaces the oracle by uniform links
    programmed into a uniform background table. If the chain values are
    distinct, a win falls in one of three cases (`wins_imp`). Let `s` be the
    first opening of the output that does not follow from the replies, for the
    selection `(e, d)`, and follow its verification up to the first value that
    is the chain value of `e` at the matching depth.
    * That value is `s` itself: `s` is an undisclosed chain value
      (`Chain.guessHit_le`).
    * Otherwise the point hashed just before is not a chain point (`hcoh`: a
      point fixes its input and how its answer is read), and its link reads the
      background answer as the next chain value. The adversary queried that point
      (`Chain.advHit_le`), or only verification did (`Chain.verHit_le`).
    The chain values coincide with the probability of `Chain.not_distinct_le`.
    On keys with distinct commitments, under `hdisj`, only the values below the
    commitments can coincide (`Chain.not_distinctLow_le`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

section imp
variable [DecidableEq B] [DecidableEq D] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- With distinct chain values, a win of the ideal game is one of the three events. -/
theorem wins_imp (hL : ∀ e, len e ≤ L)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {g : D → Y} {a : Tree D Y (Sel E) B t}
    (hD : Distinct len dec x ℓ)
    (hw : wins (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a) :
    AdvHit len enc dec secrets allowed adm ht x ℓ g a ∨
      VerHit len enc dec secrets allowed adm ht x ℓ g a ∨
      GuessHit len enc dec secrets allowed adm ht x ℓ g a := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have hlow := hD.low
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := hw
  have hV : Valid len enc dec (table len enc dec x ℓ g)
      (pkOf len enc dec (table len enc dec x ℓ g) x) n s := by
    have h := hver
    simp only [scheme, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hnf : ∃ i, ¬ Follows enc dec (table len enc dec x ℓ g) τ (n i) (s i) := by
    by_contra hall
    push Not at hall
    exact hmall ⟨hver, hall⟩
  obtain ⟨i₀, hdec⟩ : ∃ i₀, decisive enc dec (table len enc dec x ℓ g) n s τ = some i₀ := by
    obtain ⟨i, hi⟩ := hnf
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i, List.mem_finRange i, ?_⟩)
    simpa using hi
  have hsel : decSel len enc dec secrets allowed adm ht x ℓ g a = some (n i₀, s i₀) := by
    unfold decSel outcome
    rw [hrun]
    simp [hdec]
  rcases hn : n i₀ with ⟨e, d⟩
  have hVi := hV i₀
  rw [hn] at hVi hsel
  obtain ⟨hd, hver₀⟩ := hVi
  have htop : walk enc dec (table len enc dec x ℓ g) e d (len e - d) (s i₀) =
      chainVal dec x ℓ e (d + (len e - d)) := by
    rw [hver₀, Nat.add_sub_cancel' hd.le, pkOf_table len dec henc hlow hL g]
  have hex : ∃ k, k ≤ len e - d ∧
      walk enc dec (table len enc dec x ℓ g) e d k (s i₀) = chainVal dec x ℓ e (d + k) :=
    ⟨_, le_rfl, htop⟩
  obtain ⟨hk, hkv⟩ := Nat.find_spec hex
  rcases hk0 : Nat.find hex with _ | j
  · right; right
    refine ⟨e, d, hd, ?_⟩
    rw [hk0] at hkv
    have hs : s i₀ = chainVal dec x ℓ e d := by simpa using hkv
    rw [hsel, hs]
  · rw [hk0] at hk hkv
    have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
    have hne : walk enc dec (table len enc dec x ℓ g) e d j (s i₀) ≠ chainVal dec x ℓ e (d + j) :=
      fun h => hmin ⟨by omega, h⟩
    have hstep : dec e (d + j) (table len enc dec x ℓ g
        (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀)))) =
        chainVal dec x ℓ e (d + j + 1) := by
      have h := hkv
      rw [walk_succ] at h
      exact h
    have hnp : ¬ Programmed len enc dec x ℓ
        (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀))) := by
      rintro ⟨e', k', hk', hkL', hy⟩
      obtain ⟨hb, hdd⟩ := hcoh _ _ _ _ _ _ hy
      have h1 := dec_table_chainVal len dec henc hlow g hk' hkL'
      rw [hy, hdd, hstep] at h1
      obtain ⟨rfl, hkk⟩ := hD e' (k' + 1) e (d + j + 1) hk' (by omega) h1.symm
      exact hne (by rw [← hb]; congr 1; omega)
    have hg : dec e (d + j)
        (g (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀)))) =
        chainVal dec x ℓ e (d + j + 1) := by
      rw [← table_of_not_programmed len enc dec x ℓ g hnp]
      exact hstep
    by_cases hq : enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j (s i₀)) ∈
        advQueries len enc dec secrets allowed adm ht x ℓ g a
    · exact Or.inl ⟨_, hq, hnp, e, d + j, by omega, hg⟩
    · exact Or.inr (Or.inl ⟨e, d, s i₀, j, hsel, by omega, hq, hnp, hg⟩)

end imp

/-- With every chain having a link, a last link never gives the value of an
    inner link or of a secret: a commitment differs from every value below the
    commitments. -/
theorem top_ne_low (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hdisj : ∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y')
    {x : Fin E → B} (hx : ∀ e e' y, dec e (len e - 1) y ≠ x e') {ℓ : Fin E → Fin L → Y}
    {e e' : Fin E} {k' : ℕ} (hk' : k' < len e') :
    chainVal dec x ℓ e (len e) ≠ chainVal dec x ℓ e' k' := by
  obtain ⟨m, hm⟩ : ∃ m, len e = m + 1 := ⟨len e - 1, by have := hlen e; omega⟩
  have hmL : m < L := by have := hL e; omega
  have hsub : len e - 1 = m := by omega
  rw [hm]
  rcases k' with _ | j
  · simp only [chainVal, hmL, ↓reduceDIte]
    have := hx e e' (ℓ e ⟨m, hmL⟩)
    rwa [hsub] at this
  · have hjL : j < L := by have := hL e'; omega
    simp only [chainVal, hmL, hjL, ↓reduceDIte]
    have := hdisj e e' j (ℓ e ⟨m, hmL⟩) (ℓ e' ⟨j, hjL⟩) hk'
    rwa [hsub] at this

/-- Under `hdisj`, distinct values below the commitments and distinct commitments
    make all the chain values distinct. -/
theorem distinct_of_low (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hdisj : ∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y')
    {x : Fin E → B} (hx : ∀ e e' y, dec e (len e - 1) y ≠ x e') {ℓ : Fin E → Fin L → Y}
    (hlow : DistinctLow len dec x ℓ)
    (htop : Function.Injective fun e => chainVal dec x ℓ e (len e)) :
    Distinct len dec x ℓ := by
  intro e k e' k' hk hk' heq
  rcases Nat.lt_or_eq_of_le hk with hk | rfl <;> rcases Nat.lt_or_eq_of_le hk' with hk' | rfl
  · exact hlow e k e' k' hk hk' heq
  · exact absurd heq.symm (top_ne_low len dec hL hlen hdisj hx hk)
  · exact absurd heq (top_ne_low len dec hL hlen hdisj hx hk')
  · obtain rfl := htop heq
    exact ⟨rfl, rfl⟩

/-- An event of the secrets and the links has in the ideal game at most its
    probability over the secrets and the links. -/
theorem ideal_le_marginal [Fintype D] [DecidableEq D] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (P : (Fin E → B) → (Fin E → Fin L → Y) → Prop) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[P w.1 w.2.1] ≤
      Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[P x ℓ] := by
  classical
  simp only [idealGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  conv_rhs => rw [← bind_pure_comp]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
  by_cases h : P x ℓ
  · exact le_of_le_of_eq (prEvent_le_one _) (by simp [h])
  · simp [h]

/-- The advantage on keys with pairwise distinct commitments. -/
noncomputable def advantageDistinct [Fintype D] [DecidableEq D] [SampleableType Y] {K : Type}
    (sch : Scheme D Y K (Fin E → B) (Sel E) B t)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) : ℝ≥0∞ :=
  Pr{let w ← experiment sch adv}[wins sch w.1 w.2.1 w.2.2 ∧ Function.Injective (sch.pk w.2.1)]

section bounds
variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains read through public maps, in the random-oracle
    model, for an arbitrary distribution of the secrets in which each secret has
    guessing probability at most `ε` given the others. -/
theorem advantage_le_typed (hL : ∀ e, len e ≤ L)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme len enc dec secrets allowed adm ht) adv ≤
      (Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
      ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
      (Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) *
          ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have heq : advantage (scheme len enc dec secrets allowed adm ht) adv =
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        wins (scheme len enc dec secrets allowed adm ht) (table len enc dec w.1 w.2.1 w.2.2.1)
          (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2] :=
    experiment_eq_ideal len enc dec secrets allowed adm ht hL adv
      fun H k a => wins (scheme len enc dec secrets allowed adm ht) H k a
  rw [heq]
  have hsplit : Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
      wins (scheme len enc dec secrets allowed adm ht) (table len enc dec w.1 w.2.1 w.2.2.1)
        (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2] ≤
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[¬ Distinct len dec w.1 w.2.1 ∨
        ((Distinct len dec w.1 w.2.1 ∧
          AdvHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        ((Distinct len dec w.1 w.2.1 ∧
          VerHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        (Distinct len dec w.1 w.2.1 ∧
          GuessHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)))] := by
    refine prEvent_mono _ _ _ fun w hw => ?_
    by_cases hD : Distinct len dec w.1 w.2.1
    · rcases wins_imp len enc dec secrets allowed adm ht hL hcoh hD hw with h | h | h
      · exact Or.inr (Or.inl ⟨hD, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hD, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hD, h⟩))
    · exact Or.inl hD
  calc _ ≤ _ := hsplit
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
        (add_le_add le_rfl (prEvent_or_le _ _ _))))
    _ ≤ (Pr{let x ← secrets}[¬ Function.Injective x] +
          ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) *
            ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        ((Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
          (((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
          ((Q + 1 : ℕ) : ℝ≥0∞) *
            ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y))) :=
        add_le_add
          ((ideal_le_marginal len enc dec secrets adv fun x ℓ => ¬ Distinct len dec x ℓ).trans
            (not_distinct_le len dec secrets hL F hinj hfib))
          (add_le_add (advHit_le len enc dec secrets allowed adm ht hL henc F hinj hfib adv Q hQ)
            (add_le_add (verHit_le len enc dec secrets allowed adm ht hL henc F hfib adv Q hQ)
              (guessHit_le len enc dec secrets allowed adm ht hL henc hinj ε hε adv Q hQ)))
    _ = _ := by ring

/-- Proposition 1 for hash chains on keys with pairwise distinct commitments,
    when a last link never gives the value of an inner link or of a secret. -/
theorem advantage_distinct_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageDistinct (scheme len enc dec secrets allowed adm ht) adv ≤
      (Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
      ((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) +
      (Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  classical
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have heq : advantageDistinct (scheme len enc dec secrets allowed adm ht) adv =
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        wins (scheme len enc dec secrets allowed adm ht) (table len enc dec w.1 w.2.1 w.2.2.1)
          (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2 ∧
        Function.Injective (pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1)] :=
    experiment_eq_ideal len enc dec secrets allowed adm ht hL adv
      fun H k a => wins (scheme len enc dec secrets allowed adm ht) H k a ∧ Function.Injective k.2
  rw [heq]
  have hsplit : Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
      wins (scheme len enc dec secrets allowed adm ht) (table len enc dec w.1 w.2.1 w.2.2.1)
        (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2 ∧
      Function.Injective (pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1)] ≤
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        (¬ DistinctLow len dec w.1 w.2.1 ∨ (DistinctLow len dec w.1 w.2.1 ∧
          ¬ Distinct len dec w.1 w.2.1 ∧
          Function.Injective fun e => chainVal dec w.1 w.2.1 e (len e))) ∨
        ((Distinct len dec w.1 w.2.1 ∧
          AdvHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        ((Distinct len dec w.1 w.2.1 ∧
          VerHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
        (Distinct len dec w.1 w.2.1 ∧
          GuessHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)))] := by
    refine prEvent_mono _ _ _ fun w ⟨hw, hpk⟩ => ?_
    by_cases hD : Distinct len dec w.1 w.2.1
    · rcases wins_imp len enc dec secrets allowed adm ht hL hcoh hD hw with h | h | h
      · exact Or.inr (Or.inl ⟨hD, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hD, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hD, h⟩))
    · left
      by_cases hlow : DistinctLow len dec w.1 w.2.1
      · rw [pkOf_table len dec henc hlow hL] at hpk
        exact Or.inr ⟨hlow, hD, hpk⟩
      · exact Or.inl hlow
  have hlowP : Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
      ¬ DistinctLow len dec w.1 w.2.1 ∨ (DistinctLow len dec w.1 w.2.1 ∧
        ¬ Distinct len dec w.1 w.2.1 ∧
        Function.Injective fun e => chainVal dec w.1 w.2.1 e (len e))] ≤
      Pr{let x ← secrets; let ℓ ← $ᵗ (Fin E → Fin L → Y)}[¬ DistinctLow len dec x ℓ] := by
    refine (ideal_le_marginal len enc dec secrets adv fun x ℓ => ¬ DistinctLow len dec x ℓ ∨
      (DistinctLow len dec x ℓ ∧ ¬ Distinct len dec x ℓ ∧
        Function.Injective fun e => chainVal dec x ℓ e (len e))).trans ?_
    refine CommitReveal.prEvent_bind_mono _ _ _ fun x hx => ?_
    refine prEvent_mono _ _ _ fun ℓ h => ?_
    rcases h with h | ⟨hlow, hD, htop⟩
    · exact h
    · exact absurd (distinct_of_low len dec hL hlen hdisj.1 (hdisj.2 x hx) hlow htop) hD
  calc _ ≤ _ := hsplit
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
        (add_le_add le_rfl (prEvent_or_le _ _ _))))
    _ ≤ (Pr{let x ← secrets}[¬ Function.Injective x] +
          ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card Y) +
        ((Q : ℝ≥0∞) * ((∑ e, (len e - 1 + F * min (len e) 1) : ℕ) : ℝ≥0∞) / Fintype.card Y +
          (((Q + L : ℕ) : ℝ≥0∞) * ((L * F : ℕ) : ℝ≥0∞) / Fintype.card Y +
          ((Q + 1 : ℕ) : ℝ≥0∞) *
            ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y))) :=
        add_le_add (hlowP.trans (not_distinctLow_le len dec secrets hL hinj))
          (add_le_add (advHit_le len enc dec secrets allowed adm ht hL henc F hinj hfib adv Q hQ)
            (add_le_add (verHit_le len enc dec secrets allowed adm ht hL henc F hfib adv Q hQ)
              (guessHit_le len enc dec secrets allowed adm ht hL henc hinj ε hε adv Q hQ)))
    _ = _ := by ring

/-- `advantage_distinct_le` in the form printed in the paper, for distinct
    secrets, chains with at least one link, `L ≤ E` and `L² ≤ E`:
    `(Q+1)·E·(2F/M + ε) + (Q+1)·E''·(E'+2)/M`. -/
theorem advantage_distinct_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinjx : ∀ x ∈ support secrets, Function.Injective x)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageDistinct (scheme len enc dec secrets allowed adm ht) adv ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + ε) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
          Fintype.card Y := by
  classical
  have h := advantage_distinct_le len enc dec secrets allowed adm ht hL hlen hcoh F hinj hfib
    hdisj ε hε adv Q hQ
  have hz : Pr{let x ← secrets}[¬ Function.Injective x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinjx x hx))
  rw [hz, zero_add] at h
  refine h.trans ?_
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
  calc _ = ((Q * (A + F * E) + (Q + L) * (L * F) + (Q + 1) * A + A * E' : ℕ) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε := by
        simp only [div_eq_mul_inv]; push_cast; ring
    _ ≤ ((2 * (Q + 1) * E * F + (Q + 1) * (A * (E' + 2)) : ℕ) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * ε := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; push_cast; ring

end bounds

/-! ## One oracle applied repeatedly -/

section iterate
variable {X : Type}

/-- With the identity maps a walk is an iterate. -/
theorem walk_id (H : X → X) (e : Fin E) (d j : ℕ) (b : X) :
    walk (fun _ _ => (id : X → X)) (fun _ _ => (id : X → X)) H e d j b = H^[j] b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk_succ, ih, Function.iterate_succ_apply']; rfl

/-- `Follows` for one oracle `H : X → X`: some request opened the same entry at
    a depth `d' ≤ n.2` with the value `r`, and `H^[n.2 - d'] r = y`. -/
def iterFollows (H : X → X) (τ : Requests (Sel E) X t) (n : Sel E) (y : X) : Prop :=
  ∃ i d' r, τ i = some ((n.1, d'), r) ∧ d' ≤ n.2 ∧ H^[n.2 - d'] r = y

/-- `Valid` for one oracle `H : X → X`: every opening is at a depth below its
    chain length and hashes forward to the commitment of its entry. -/
def iterValid (H : X → X) (p : Fin E → X) (n : Fin t → Sel E) (s : Fin t → X) : Prop :=
  ∀ i, (n i).2 < len (n i).1 ∧ H^[len (n i).1 - (n i).2] (s i) = p (n i).1

instance [DecidableEq X] (H : X → X) (p : Fin E → X) (n : Fin t → Sel E) (s : Fin t → X) :
    Decidable (iterValid len H p n s) := by
  unfold iterValid; infer_instance

/-- One oracle `H : X → X` applied repeatedly, stated with iterates: the key is
    the secrets and the commitments `H^[len e] (x e)`, and the component for
    `(e, d)` is `H^[d] (x e)`, capped at the commitment. `iterScheme_eq` shows it
    is `scheme` with `B = D = Y = X` and `enc`, `dec` the identity. -/
def iterScheme [DecidableEq X] (secrets : ProbComp (Fin E → X))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme X X ((Fin E → X) × (Fin E → X)) (Fin E → X) (Sel E) X t where
  keygen H := do
    let x ← secrets
    return (x, fun e => H^[len e] (x e))
  pk k := k.2
  sign H k _ n := H^[min n.2 (len n.1)] (k.1 n.1)
  allowed := allowed
  verify H p n s := adm n && decide (iterValid len H p n s)
  mall H p τ := {z | (adm z.1 && decide (iterValid len H p z.1 z.2)) = true ∧
    ∀ i, iterFollows H τ (z.1 i) (z.2 i)}
  mall_mono := by
    intro H p τ τ' h z hz
    refine ⟨hz.1, fun i => ?_⟩
    obtain ⟨j, d', r, hj, hd, hr⟩ := hz.2 i
    exact ⟨j, d', r, h j _ hj, hd, hr⟩
  mall_empty := by
    intro H p
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hall
    obtain ⟨j, d', r, hj, _, _⟩ := hall ⟨0, ht⟩
    simp [Requests.empty] at hj
  mall_self := by
    intro H k n hv
    exact ⟨hv, fun i => ⟨i, (n i).2, _, rfl, le_rfl, by simp⟩⟩

/-- The scheme with iterates is the scheme with walks and the identity maps. -/
theorem iterScheme_eq [DecidableEq X] (secrets : ProbComp (Fin E → X))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    iterScheme len secrets allowed adm ht =
      scheme len (fun _ _ => (id : X → X)) (fun _ _ => (id : X → X)) secrets allowed adm ht := by
  have hV : ∀ H p (n : Fin t → Sel E) s, iterValid len H p n s ↔
      Valid len (fun _ _ => (id : X → X)) (fun _ _ => (id : X → X)) H p n s := by
    intro H p n s
    simp only [iterValid, Valid, walk_id]
  have hF : ∀ H (τ : Requests (Sel E) X t) n y, iterFollows H τ n y ↔
      Follows (fun _ _ => (id : X → X)) (fun _ _ => (id : X → X)) H τ n y := by
    intro H τ n y
    simp only [iterFollows, Follows, walk_id]
  simp only [iterScheme, scheme, walk_id, hV, hF]

variable [Fintype X] [DecidableEq X] [SampleableType X] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains with one oracle `H : X → X`, for an arbitrary
    distribution of the secrets in which each secret has guessing probability at
    most `ε` given the others. -/
theorem advantage_le (hL : ∀ e, len e ≤ L) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (iterScheme len secrets allowed adm ht) adv ≤
      (Q : ℝ≥0∞) * ((∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X +
      ((Q + L : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) / Fintype.card X +
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card X) +
      (Pr{let x ← secrets}[¬ Function.Injective x] +
        ((∑ e, len e : ℕ) : ℝ≥0∞) * ((E + ∑ e, len e : ℕ) : ℝ≥0∞) / Fintype.card X) := by
  classical
  rw [iterScheme_eq]
  have h := advantage_le_typed len (fun _ _ => (id : X → X)) (fun _ _ => (id : X → X)) secrets
    allowed adm ht hL (fun _ _ _ _ _ _ h => ⟨h, rfl⟩) 1 (fun _ _ _ => Function.injective_id)
    (fun _ _ c _ => by simp [Finset.filter_eq']) ε hε adv Q hQ
  have hW : (∑ e, (len e - 1 + 1 * min (len e) 1)) = ∑ e, len e :=
    Finset.sum_congr rfl fun e _ => by omega
  rw [hW, Nat.mul_one] at h
  exact h

/-- Proposition 1 for hash chains with one oracle `H : X → X`, with the
    constants printed in the paper, `(Q+1)·E'·(2/M + ε)`, plus the coincidence
    term `E'·(E+E')/M`, for distinct secrets, chains with at least one link,
    `L ≤ E` and `L² ≤ E + E'`. -/
theorem advantage_le_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e) (hLE : L ≤ E)
    (hL2 : L * L ≤ E + ∑ e, len e) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinj : ∀ x ∈ support secrets, Function.Injective x)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (iterScheme len secrets allowed adm ht) adv ≤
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

end iterate

end Introspection.Malleable.Chain
