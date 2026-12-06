import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: the deployed game is the ideal game of all candidates.

    * `advantage_deployed_eq`: the advantage against `deployed` is the
      probability of `WinFull` in `bigGame` with the adversary's input `inpDep`.

    Proof. The deployed experiment draws `H`, then `x ← bigSecrets aux f`, then the
    tree from `(deployedKey ... H x).2`, and its event is
    `wins deployed H (deployedKey ... H x) a`: both are functions of `H` and `x`.
    Swap the draws of `H` and `x` (`prEvent_bind_bind_swap`) and, for fixed `x`,
    apply `Program.key` to the chains of all candidates (`lenB len`, `encB enc`,
    `decB dec`, `List.finRange (E * (T + 1))`, `∀ k, lenB len k ≤ L` from `hL`), with
    the continuation `fun H => (fun a => wins ... H (deployedKey ... H x) a) <$>
    adv (deployedKey ... H x).2`, as in the proof of `experiment_eq_ideal`. The oracle
    becomes `overlay (pairs ...) g`, which is `tableB len enc dec x ℓ g` by definition,
    and the result is `bigGame aux f adv (inpDep ...)` with the event `WinFull`.
    `experiment_eq_ideal` itself does not apply: its adversary would output trees for
    the selections `Sel (E * (T + 1))` of the key of all candidates. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The game of Definition 4 against the deployed builder is the ideal game of all
    candidates. -/
theorem advantage_deployed_eq (hL : ∀ e, len e ≤ L)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv =
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        WinFull len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hk : ∀ H : D → Y, (deployed (T := T) len enc dec Dset aux f allowed adm ht).keygen H =
      (do let x ← bigSecrets (T := T) aux f; return deployedKey len enc dec Dset H x) :=
    fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (deployed (T := T) len enc dec Dset aux f allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [advantage, experiment, bigGame, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  exact Program.key (lenB len) (encB enc) (decB dec) (fun k => hL (ent k)) x
    (List.finRange _) (List.nodup_finRange _) (fun H =>
      (fun a => wins (deployed (T := T) len enc dec Dset aux f allowed adm ht) H
        (deployedKey len enc dec Dset H x) a) <$> adv (deployedKey len enc dec Dset H x).2)

end Redraw

end Introspection.Malleable.Chain
