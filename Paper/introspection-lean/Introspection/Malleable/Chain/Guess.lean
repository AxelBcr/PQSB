import Introspection.Malleable.Chain.GuessCoord

/-! Proposition 1 for hash chains: naming a chain value that was not disclosed.

    `guessHit_le`: in the ideal game with distinct chain values, the decisive
    opening is the chain value of its own selection `(e, d)`, `d < len e`, with
    probability at most `(Q+1)·(E·ε + E''/|Y|)`, where `ε` bounds the guessing
    probability of each secret given the others and `E'' = ∑ e, (len e - 1)`
    counts the links below the commitments, which are uniform and read through
    the injective maps `dec e k`, `k + 1 < len e`.

    Proof. With distinct chain values the oracle follows the chains: the point
    `enc e k (chainVal e k)` of a chain value below the commitment is answered
    with the link `ℓ e k`, which `dec e k` reads as the next chain value. So every
    reply is a chain value and no request for entry `e` at a depth `≤ d` was
    answered (the decisive opening would follow). Say that the run names depth `k`
    of chain `e` when it queries the point `enc e k (chainVal e k)`, or, for `k = d`,
    when it outputs the decisive opening, which verification hashes first at that
    point. Let `d₀ ≤ d` be the least depth of chain `e` that the run names (`d`
    itself qualifies). The run never queries the point of depth `d₀ - 1`.

    The simulator `simProbes e d₀` replays the run. It answers a query with
    `simTable`, the oracle without the two programmed pairs that mention
    `chainVal e d₀` (the pair of depth `d₀`, whose point holds `chainVal e d₀`, and
    the pair of depth `d₀ - 1`, whose answer `ℓ e (d₀ - 1)` is read as `chainVal e d₀`),
    answers a request with the chain value, stops at a request for `(e, d₀)`, and
    ends with the first output component of valid depth that does not follow from
    the answered requests. It lists its queries and the first point of that
    component. Until the point of `chainVal e d₀` is named the simulator and the
    run agree (`lockstep`), so that point is among its at most `Q + 1` points
    (`cover`), and the simulator does not depend on the coordinate that holds
    `chainVal e d₀` (`simProbes_congr`). The coordinate is the secret `x e` if
    `d₀ = 0`, which the guessing lemma bounds by `(Q+1)·ε` (`coord_zero_le`, with
    at most one candidate `b` per listed point, as `enc e 0` is injective), and the
    uniform link `ℓ e (d₀ - 1)` otherwise, which a redraw bounds by `(Q+1)/|Y|`
    (`coord_succ_le`, with at most one candidate per listed point, as
    `w ↦ enc e d₀ (dec e (d₀ - 1) w)` is injective). A union bound over the
    coordinates `(e, d₀)`, `d₀ < len e`, gives the claim.

    The steps are in `GuessSim.lean`, `GuessLock.lean`, `GuessCoord.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- In the ideal game with distinct chain values, the decisive opening is the
    undisclosed chain value of its own selection with probability at most
    `(Q+1)·(E·ε + E''/|Y|)`, `E'' = ∑ e, (len e - 1)`. -/
theorem guessHit_le (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k)) (ε : ℝ≥0∞)
    (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      GuessHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  classical
  have hcoord : ∀ e, ∀ d₀ ∈ Finset.range (len e),
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
        enc e d₀ (chainVal dec w.1 w.2.1 e d₀) ∈ Guess.simProbes len enc dec allowed
          (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e d₀ w.2.2.2 Requests.empty] ≤
      if d₀ = 0 then ((Q + 1 : ℕ) : ℝ≥0∞) * ε else ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
    intro e d₀ hd₀
    have hd₀' := Finset.mem_range.mp hd₀
    rcases d₀ with _ | j
    · simpa using Guess.coord0_le len enc dec secrets allowed henc hL ε hε adv Q hQ e hd₀'
    · simpa using Guess.coordS_le len enc dec secrets allowed henc hinj hL adv Q hQ e hd₀'
  calc _ ≤ Pr{let w ← idealGame (L := L) len enc dec secrets adv}[∃ e, ∃ d₀ ∈ Finset.range (len e),
          Distinct len dec w.1 w.2.1 ∧ enc e d₀ (chainVal dec w.1 w.2.1 e d₀) ∈
            Guess.simProbes len enc dec allowed (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e d₀
              w.2.2.2 Requests.empty] := by
        refine prEvent_mono _ _ _ fun w ⟨hD, hG⟩ => ?_
        obtain ⟨e, d₀, hd₀, h⟩ := Guess.cover len enc dec secrets allowed adm ht henc hD hL _ _ hG
        exact ⟨e, d₀, hd₀, hD, h⟩
    _ ≤ ∑ e, ∑ d₀ ∈ Finset.range (len e),
          Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
            enc e d₀ (chainVal dec w.1 w.2.1 e d₀) ∈ Guess.simProbes len enc dec allowed
              (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e d₀ w.2.2.2 Requests.empty] :=
        (prEvent_exists_le _ _).trans
          (Finset.sum_le_sum fun e _ => prEvent_exists_finset_le _ _ _)
    _ ≤ ∑ e, ∑ d₀ ∈ Finset.range (len e), (if d₀ = 0 then ((Q + 1 : ℕ) : ℝ≥0∞) * ε else
          ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d₀ hd₀ => hcoord e d₀ hd₀
    _ ≤ ∑ e, (((Q + 1 : ℕ) : ℝ≥0∞) * ε + ((len e - 1 : ℕ) : ℝ≥0∞) *
          (((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y)) :=
        Finset.sum_le_sum fun e _ => Guess.sum_range_ite_le _ _ _
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum, div_eq_mul_inv]
        ring

end Introspection.Malleable.Chain
