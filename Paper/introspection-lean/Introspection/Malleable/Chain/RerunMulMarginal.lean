import Introspection.Malleable.Chain.RerunMulBasic

/-! A whole key built again: one round has the law of a key drawn once.

    * `allGame_pick_eq`: fix a round `k`. In the ideal game of all rounds in which the
      adversary sees the commitments of round `k` under `tableJ` (`inpSel` of the
      constant selection `k`), an event of round `k`, its links, the table and the
      tree has its probability in the ideal game of a key drawn once (`idealGame`
      with the secrets `secrets`).

    Proof. As `Redraw.bigGame_pick_eq` (`Chain/RedrawMarginal.lean`). `inpSel` of
    `fun _ => k` at `x`, `ℓ`, `g` is the input of `idealGame` at
    `pick x (fun _ => k)`, `pick ℓ (fun _ => k)` by definition. The secrets:
    `allSecrets` is `flat <$> rounds secrets (T + 1)` and
    `pick (flat xs) (fun _ => k) = xs k` (`pick_flat`), so `rounds_apply` gives
    `secrets`. The links: `i ↦ idx i k` is injective (`idx_inj`), so
    `Redraw.prEvent_uniform_comp` makes `pick ℓ (fun _ => k)` a uniform
    `Fin E → Fin L → Y`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))

omit [DecidableEq B] in
/-- A fixed round is a key drawn once, with uniform links. -/
theorem allGame_pick_eq (adv : Adversary D Y (Fin E → B) (Sel E) B t) (k : Fin (T + 1))
    (P : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← allGame (T := T) (L := L) secrets adv (inpSel len enc dec fun _ => k)}[
      P (pick w.1 fun _ => k) (pick w.2.1 fun _ => k) w.2.2.1 w.2.2.2] =
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[P w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hι : Function.Injective fun i : Fin E => idx i k := fun i i' h => (idx_inj.mp h).1
  simp only [allGame, allSecrets, idealGame, prEvent_norm, bind_map_left]
  rw [← rounds_apply secrets k]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun xs => ?_
  rw [← prEvent_uniform_comp (V := Fin L → Y) hι]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun ℓ => ?_
  simp only [inpSel, tableJ, pick_flat]
  rfl

end RerunMul

end Introspection.Malleable.Chain
