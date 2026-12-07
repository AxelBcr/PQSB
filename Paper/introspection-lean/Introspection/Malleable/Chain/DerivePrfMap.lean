import Introspection.Malleable.Chain.DerivePrf
import Introspection.Malleable.Chain.DeriveSwap

/-! A keyed function read through an injective encoding of its inputs and a truncation of its
    outputs is a PRF when the keyed function is one, with the same advantage
    (`Chain/DerivePrf.lean` for the PRF game).

    Setting. `F' : S → X' → Y'` (for HMAC-SHA512 keyed by a root: byte strings to 64-byte
    outputs), an injective `enc : X → X'` (the encoding of the inputs), and an equivalence
    `e : Y' ≃ Y × Z` whose first component is the truncation (the first 32 of 64 bytes). The
    keyed function `outFn F' enc e s x = (e (F' s (enc x))).1`.

    * `OTree.translate`, `mapDist`: from a distinguisher `D` of `outFn F' enc e`, the
      distinguisher of `F'` that asks `enc x` for each query `x` of `D` and reads the answer
      through the truncation; it has the coins and the number of queries of `D`
      (`mapDist_within`).
    * `prEvent_draw_out`: a uniform function `X' → Y'` read at `enc x` and truncated is a uniform
      function `X → Y` (the values at the points `enc x` are independent and uniform,
      `Derive.prEvent_swapTable`; a uniform `Y'` is a uniform pair `Y × Z`).
    * `prfAdvantage_map`: `prfAdvantage (outFn F' enc e) D = prfAdvantage F' (mapDist enc _ D)`:
      the real worlds are equal (the same key and the same answers), and so are the ideal worlds
      (`prEvent_draw_out`).
    * `prfAdvantage_key_equiv`: a keyed function read through an equivalence of its keys has the
      advantage of the keyed function (a uniform key is carried to a uniform key). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive
open Fav

section map
variable {S X Y X' Y' Z α : Type}

/-- The algorithm `T` for a function `X → Y` run against a function `X' → Y'`: the query `x`
    becomes the query `enc x`, and its answer is read through `out`. -/
def OTree.translate (enc : X → X') (out : Y' → Y) : OTree X Y α → OTree X' Y' α
  | .done a => .done a
  | .query x next => .query (enc x) fun y' => (next (out y')).translate enc out

theorem OTree.run_translate (enc : X → X') (out : Y' → Y) (g : X' → Y') (T : OTree X Y α) :
    (T.translate enc out).run g = T.run fun x => out (g (enc x)) := by
  induction T with
  | done a => rfl
  | query x next ih => exact ih _

theorem OTree.Within.translate (enc : X → X') (out : Y' → Y) {T : OTree X Y α} {q : ℕ}
    (h : T.Within q) : (T.translate enc out).Within q := by
  induction h with
  | done a q => exact .done _ _
  | query x next q _ ih => exact .query _ _ _ fun y' => ih (out y')

/-- The distinguisher of `F'` made from a distinguisher `D` of `out ∘ F' ∘ enc`: the coins of
    `D`, each query `x` asked at `enc x` and its answer read through `out`. -/
noncomputable def mapDist (enc : X → X') (out : Y' → Y) (D : PrfDist X Y) :
    ProbComp (OTree X' Y' (ProbComp Prop)) :=
  OTree.translate enc out <$> D

/-- `mapDist` makes as many queries as `D`. -/
theorem mapDist_within (enc : X → X') (out : Y' → Y) (D : ProbComp (OTree X Y (ProbComp Prop)))
    {q : ℕ} (h : ∀ T ∈ support D, T.Within q) : ∀ T ∈ support (mapDist enc out D), T.Within q := by
  intro T hT
  simp only [mapDist, support_map, Set.mem_image] at hT
  obtain ⟨T₀, h₀, rfl⟩ := hT
  exact (h T₀ h₀).translate enc out

/-- The keyed function `F'` read at `enc x` through the first component of `e`. -/
def outFn (F' : S → X' → Y') (enc : X → X') (e : Y' ≃ Y × Z) (s : S) (x : X) : Y :=
  (e (F' s (enc x))).1

variable [Fintype X] [Fintype X'] [DecidableEq X'] [Fintype Y] [Fintype Z] [Fintype Y']
  [SampleableType Y] [SampleableType Z] [SampleableType Y']

omit [Fintype Y] [Fintype Z] [Fintype Y'] [SampleableType Y] [SampleableType Z] in
/-- A uniform function read at the points `enc x` of an injective `enc` is a uniform
    function. -/
theorem prEvent_draw_comp {enc : X → X'} (henc : Function.Injective enc)
    (φ : (X → Y') → ProbComp Prop) :
    prEvent (draw X' Y' >>= fun g => φ fun x => g (enc x)) = prEvent (draw X Y' >>= φ) := by
  have h := prEvent_swapTable enc fun g : X' → Y' => φ fun x => g (enc x)
  simp only [swapTable_pt enc henc] at h
  rw [draw, h]
  exact CommitReveal.prEvent_bind_congr' _ _ _ fun u => OracleComp.prEvent_bind_const _ _

omit [Fintype X'] [DecidableEq X'] in
/-- A uniform function to `Y'` read through the first component of `e : Y' ≃ Y × Z` is a
    uniform function to `Y`. -/
theorem prEvent_draw_fst (e : Y' ≃ Y × Z) (φ : (X → Y) → ProbComp Prop) :
    prEvent (draw X Y' >>= fun u => φ fun x => (e (u x)).1) = prEvent (draw X Y >>= φ) := by
  let ψ : (X → Y') ≃ (X → Y) × (X → Z) :=
    (Equiv.arrowCongr (Equiv.refl X) e).trans
      (Equiv.arrowProdEquivProdArrow X (fun _ => Y) fun _ => Z)
  have hl : (draw X Y' >>= fun u => φ fun x => (e (u x)).1) =
      ($ᵗ (X → Y') >>= fun u => (fun p : (X → Y) × (X → Z) => φ p.1) (ψ u)) := rfl
  have hr : prEvent (draw X Y >>= φ) =
      prEvent ($ᵗ ((X → Y) × (X → Z)) >>= fun p => φ p.1) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [draw, bind_assoc, pure_bind]
    refine (CommitReveal.prEvent_bind_congr' _ _ _ fun a => ?_).trans
      (prEvent_uniformSample_bind_congr _ _ fun a => $ᵗ (X → Z) >>= fun _ => φ a)
    exact (OracleComp.prEvent_bind_const _ _).symm
  rw [hl, hr, prEvent_def, prEvent_def]
  let : MeasurableSpace (X → Y') := ⊤
  let : MeasurableSpace ((X → Y) × (X → Z)) := ⊤
  rw [evalDist_bind_bijective_uniform_cross ($ᵗ (X → Y')) ($ᵗ ((X → Y) × (X → Z)))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample ψ ψ.bijective
    fun p => φ p.1]

/-- A uniform function `X' → Y'` read at `enc x` and through the first component of `e` is a
    uniform function `X → Y`. -/
theorem prEvent_draw_out {enc : X → X'} (henc : Function.Injective enc) (e : Y' ≃ Y × Z)
    (φ : (X → Y) → ProbComp Prop) :
    prEvent (draw X' Y' >>= fun g => φ fun x => (e (g (enc x))).1) =
      prEvent (draw X Y >>= φ) :=
  (prEvent_draw_comp henc fun u => φ fun x => (e (u x)).1).trans (prEvent_draw_fst e φ)

/-- `F = outFn F' enc e` is a PRF when `F'` is one: the distinguisher `mapDist` of `F'` has the
    advantage of `D`. -/
theorem prfAdvantage_map [SampleableType S] (F' : S → X' → Y') {enc : X → X'}
    (henc : Function.Injective enc) (e : Y' ≃ Y × Z) (D : PrfDist X Y) :
    prfAdvantage (outFn F' enc e) D = prfAdvantage F' (mapDist enc (fun y' => (e y').1) D) := by
  have hr : prEvent (prfReal (outFn F' enc e) D) =
      prEvent (prfReal F' (mapDist enc (fun y' => (e y').1) D)) := by
    simp only [prfReal, mapDist, bind_map_left, OTree.run_translate]
    rfl
  have hi : prEvent (prfIdeal D) = prEvent (prfIdeal (mapDist enc (fun y' => (e y').1) D)) := by
    simp only [prfIdeal, mapDist, bind_map_left, OTree.run_translate]
    exact (prEvent_draw_out henc e fun f => D >>= fun T => T.run f).symm
  unfold prfAdvantage
  rw [hr, hi]

omit [Fintype Y] in
/-- A keyed function read through an equivalence `e` of its keys has the PRF advantage of the
    keyed function: `e` carries a uniform key to a uniform key. -/
theorem prfAdvantage_key_equiv {S' : Type} [SampleableType S] [SampleableType S']
    (F : S' → X → Y) (e : S ≃ S') (D : PrfDist X Y) :
    prfAdvantage (fun s => F (e s)) D = prfAdvantage F D := by
  have h : prEvent (prfReal (fun s => F (e s)) D) = prEvent (prfReal F D) := by
    have h' := ((SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left
      fun s => D >>= fun T => T.run (F s)).prEvent_eq id
    simpa [prfReal, bind_map_left] using h'
  unfold prfAdvantage
  rw [h]

end map

end Derive

end Introspection.Malleable.Chain
