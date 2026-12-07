import Introspection.Malleable.Chain.RerunMulBasic

/-! A whole key built again: the game with `T + 1` runs is the ideal game of all
    rounds.

    * `experiment_withRetry_eq`: an event of the oracle, the key and the tree in the
      game against the builder with at most `T + 1` runs has the probability, in
      `allGame` with the adversary's input `inpRun`, of the same event of
      `tableB`, `rerunKey (tableB ...) x` and the tree.

    Proof. The experiment draws `H`, then the key `retry T (keygen H) acc`, then the
    tree from its commitments. The keygen of `Chain.scheme` is
    `secrets >>= fun x => pure (κ x)`, `κ x = (x, pkOf len enc dec H x)`, by `rfl`.
    `prEvent_retry_rounds` replaces the loop by `xs ← rounds secrets (T + 1)` and the
    key `rerunKey len enc dec H (flat xs)` (`rerunKey_flat`, read backwards). Swap
    the draws of `H` and `xs` (`prEvent_bind_bind_swap`); for fixed `xs` apply
    `Program.key (lenB len) (encB enc) (decB dec) (fun k => hL (ent k)) (flat xs)
    (List.finRange _) (List.nodup_finRange _)` as in `Redraw.advantage_deployed_eq`
    (`Legacy/RedrawPlain.lean`): the oracle becomes `tableB len enc dec (flat xs) ℓ g`
    by definition. Finally `allSecrets` is `flat <$> rounds secrets (T + 1)`
    (`map_eq_bind_pure_comp`, `bind_assoc`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The game against the builder run at most `T + 1` times is the ideal game of all
    rounds. -/
theorem experiment_withRetry_eq (hL : ∀ e, len e ≤ L)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (φ : (D → Y) → ((Fin E → B) × (Fin E → B)) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← experiment ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) T) adv}[φ w.1 w.2.1 w.2.2] =
      Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRun len enc dec)}[
        φ (tableB len enc dec w.1 w.2.1 w.2.2.1)
          (rerunKey len enc dec (tableB len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2] := by
  have hk : ∀ H : D → Y, ((scheme len enc dec secrets allowed adm ht).withRetry
      (fun p => decide (Function.Injective p)) T).keygen H =
      retry T (secrets >>= fun x => pure (x, pkOf len enc dec H x))
        (fun k => decide (Function.Injective k.2)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B), ((scheme len enc dec secrets allowed adm
      ht).withRetry (fun p => decide (Function.Injective p)) T).pk k = k.2 := fun _ => rfl
  calc _ = prEvent ($ᵗ (D → Y) >>= fun H =>
        retry T (secrets >>= fun x => pure (x, pkOf len enc dec H x))
          (fun k => decide (Function.Injective k.2)) >>= fun k =>
        (fun a => φ H k a) <$> adv k.2) := by
        simp only [experiment, hk, hpk, prEvent_norm]
    _ = prEvent ($ᵗ (D → Y) >>= fun H => rounds secrets (T + 1) >>= fun xs =>
        (fun a => φ H (rerunKey len enc dec H (flat xs)) a) <$>
          adv (rerunKey len enc dec H (flat xs)).2) := by
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
        simp only [rerunKey_flat]
        exact prEvent_retry_rounds secrets (fun x => (x, pkOf len enc dec H x))
          (fun k => decide (Function.Injective k.2)) (fun k => (fun a => φ H k a) <$> adv k.2) T
    _ = prEvent (rounds secrets (T + 1) >>= fun xs => $ᵗ (D → Y) >>= fun H =>
        (fun a => φ H (rerunKey len enc dec H (flat xs)) a) <$>
          adv (rerunKey len enc dec H (flat xs)).2) := prEvent_bind_bind_swap _ _ _
    _ = _ := by
        simp only [allGame, allSecrets, prEvent_norm, bind_map_left]
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun xs => ?_
        exact Program.key (lenB len) (encB enc) (decB dec) (fun k => hL (ent k)) (flat xs)
          (List.finRange _) (List.nodup_finRange _) (fun H =>
            (fun a => φ H (rerunKey len enc dec H (flat xs)) a) <$>
              adv (rerunKey len enc dec H (flat xs)).2)

end RerunMul

end Introspection.Malleable.Chain
