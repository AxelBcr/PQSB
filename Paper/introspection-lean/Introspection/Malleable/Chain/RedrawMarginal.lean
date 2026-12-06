import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: the selected candidates have the law of a key drawn once.

    * `bigGame_pick_eq`: fix a selection `jv`. In the ideal game of all candidates
      in which the adversary sees the commitments of the candidates `jv` under
      `tableJ jv` (`inpSel jv`), an event of the selected candidates, their links,
      the table and the tree has its probability in the ideal game of the key drawn
      once (`idealGame` with the secrets `oneShot aux f`).

    Proof. `inpSel jv x ℓ g` is `pkOf len enc dec (table len enc dec (pick x jv)
    (pick ℓ jv) g) (pick x jv)` by definition, the input of `idealGame` at
    `pick x jv`, `pick ℓ jv`. `i ↦ idx i (jv i)` is injective, so reading a uniform
    table `Fin (E * (T + 1)) → V` at these candidates gives a uniform table
    `Fin E → V` (`prEvent_uniform_comp`): a uniform table is a uniform table `g` with
    an independent uniform `w : Fin E → V` written over it at the points `ι i`
    (`prEvent_spread`, one cell at a time with `Program.resample_fin`), and reading
    that table through `ι` gives `w`. Apply this to the seeds `r`, inside
    `bigSecrets` after the auxiliary choices (giving `oneShot aux f`), and to the
    links `ℓ`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

section uniform
variable {E : ℕ} {V : Type} {n : ℕ}

/-- The table `g` with `w i` written at the point `ι i` for each `i` of `L`, the first
    one on top. -/
def spread (ι : Fin E → Fin n) (w : Fin E → V) (g : Fin n → V) : List (Fin E) → Fin n → V
  | [] => g
  | i :: L => Function.update (spread ι w g L) (ι i) (w i)

/-- `spread` reads `w` only at the points of `L`. -/
theorem spread_update (ι : Fin E → Fin n) {i : Fin E} (u : V) (g : Fin n → V) :
    ∀ (L : List (Fin E)), i ∉ L → ∀ w : Fin E → V,
      spread ι (Function.update w i u) g L = spread ι w g L
  | [], _, _ => rfl
  | j :: L, hi, w => by
    rw [List.mem_cons, not_or] at hi
    simp only [spread, spread_update ι u g L hi.2 w, Function.update_of_ne (Ne.symm hi.1)]

/-- Through an injective `ι`, `spread` answers `w i` at `ι i` for `i ∈ L`. -/
theorem spread_apply {ι : Fin E → Fin n} (hι : Function.Injective ι) (w : Fin E → V)
    (g : Fin n → V) {i : Fin E} : ∀ L : List (Fin E), i ∈ L → spread ι w g L (ι i) = w i
  | [], h => absurd h List.not_mem_nil
  | j :: L, h => by
    by_cases hij : i = j
    · subst hij
      simp [spread]
    · simp only [spread, Function.update_of_ne (hι.ne hij)]
      exact spread_apply hι w g L ((List.mem_cons.mp h).resolve_left hij)

variable [SampleableType V]

/-- A uniform table is a uniform table `g` with an independent uniform `w` spread over it
    along `L` (no repeats). -/
theorem prEvent_spread (ι : Fin E → Fin n) :
    ∀ L : List (Fin E), L.Nodup → ∀ F : (Fin n → V) → ProbComp Prop,
      prEvent ($ᵗ (Fin n → V) >>= F) =
        prEvent ($ᵗ (Fin E → V) >>= fun w => $ᵗ (Fin n → V) >>= fun g => F (spread ι w g L))
  | [], _, F => by
    simp only [spread]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | i :: L, hL, F => by
    rw [List.nodup_cons] at hL
    simp only [spread]
    rw [Program.resample_fin i]
    simp only [Function.update_self, spread_update ι _ _ L hL.1]
    rw [Program.resample_fin (ι i) F]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun u =>
      prEvent_spread ι L hL.2 fun G => F (Function.update G (ι i) u)

/-- A uniform table read through an injective `ι` is a uniform table. -/
theorem prEvent_uniform_comp {ι : Fin E → Fin n} (hι : Function.Injective ι)
    (h : (Fin E → V) → ProbComp Prop) :
    prEvent ($ᵗ (Fin n → V) >>= fun r => h (r ∘ ι)) = prEvent ($ᵗ (Fin E → V) >>= h) := by
  rw [prEvent_spread ι (List.finRange E) (List.nodup_finRange E)]
  have hc : ∀ (w : Fin E → V) (g : Fin n → V), spread ι w g (List.finRange E) ∘ ι = w :=
    fun w g => funext fun i => spread_apply hι w g _ (List.mem_finRange i)
  simp only [hc]
  exact CommitReveal.prEvent_bind_congr' _ _ _ fun w => OracleComp.prEvent_bind_const _ _

end uniform

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (aux : ProbComp A) (f : A → Fin E → R → B)

omit [DecidableEq B] in
/-- The selected candidates of a fixed selection are a key drawn once, with uniform links. -/
theorem bigGame_pick_eq (adv : Adversary D Y (Fin E → B) (Sel E) B t) (jv : Fin E → Fin (T + 1))
    (P : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← bigGame aux f adv (inpSel len enc dec jv)}[
      P (pick w.1 jv) (pick w.2.1 jv) w.2.2.1 w.2.2.2] =
      Pr{let w ← idealGame (L := L) len enc dec (oneShot aux f) adv}[
        P w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hι : Function.Injective fun i => idx i (jv i) := fun i i' h => (idx_inj.mp h).1
  simp only [bigGame, bigSecrets, idealGame, oneShot, prEvent_norm, bind_assoc]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun a => ?_
  rw [← prEvent_uniform_comp (V := R) hι]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
  rw [← prEvent_uniform_comp (V := Fin L → Y) hι]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun ℓ => ?_
  have hx : pick (fun k => f a (ent k) (r k)) jv = fun i => f a i (r (idx i (jv i))) :=
    funext fun i => by simp [pick]
  simp only [inpSel, tableJ, hx]
  rfl

end Redraw

end Introspection.Malleable.Chain
