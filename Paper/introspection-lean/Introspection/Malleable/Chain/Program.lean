import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: the ideal game.

    * The facts about `table` (off the programmed points it is `g`; on them it
      does not depend on `g`; when the chain values below the commitments are
      distinct it follows the chains) are in `Chain.Basic`.
    * `experiment_eq_ideal`: sampling the oracle uniformly is the same as
      sampling uniform links `ℓ` and a uniform background table `g` and
      programming the chains into `g` (`table`), for any event of the oracle,
      the key and the adversary's tree. The identity is exact: it needs no
      distinctness of the chain values.

    Proof of the identity. `table` writes the list of pairs over `g`, the
    first pair on top (`Program.overlay`). The chain of the entry `e` from the
    value `b` at depth `j`, through the links `u = ℓ e`, is therefore the
    nested update
    `G[enc e j b := u j][enc e (j + 1) (dec e j (u j)) := u (j + 1)]...`, the
    first link applied last (`Program.chainUpd`). A uniform table with one
    chain written over it is a uniform table (`Program.chain_resample`), by
    induction on the length of the chain: redraw the cell at the first point
    with a fresh uniform `v` (`CommitReveal.prEvent_resample`), then take `v`
    to be the first link, by redrawing that link among the uniform links,
    which the rest of the chain does not read; the rest of the chain, started
    at the value `dec e j v`, is the induction hypothesis, stated for every
    starting value. The same step, entry by entry with the row `ℓ e` redrawn,
    handles all the chains (`Program.key`). The hypothesis `len e ≤ L` is what
    makes `pairs` keep every depth `k < len e` (`Program.overlay_entry`); `enc`
    and `dec` are arbitrary. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

namespace Program

/-! ## The pairs of `table` -/

/-- The programmed pairs of one entry, by increasing depth. -/
def entry (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (e : Fin E) : List (D × Y) :=
  (List.range (len e)).filterMap fun k =>
    if h : k < L then some (enc e k (chainVal dec x ℓ e k), ℓ e ⟨k, h⟩) else none

/-- The links of another entry do not change the chain values of this one. -/
theorem chainVal_update {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {e e' : Fin E} (hne : e' ≠ e)
    (us : Fin L → Y) : chainVal dec x (Function.update ℓ e us) e' = chainVal dec x ℓ e' := by
  funext k
  cases k <;> simp [chainVal, Function.update_of_ne hne]

/-- Replacing the links of an entry `e ∉ es` does not change the pairs of `es`. -/
theorem flatMap_entry_update {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {e : Fin E}
    (us : Fin L → Y) {es : List (Fin E)} (he : e ∉ es) :
    es.flatMap (entry len enc dec x (Function.update ℓ e us)) =
      es.flatMap (entry len enc dec x ℓ) := by
  refine List.flatMap_congr fun e' he' => ?_
  have hne : e' ≠ e := fun h => he (h ▸ he')
  simp [entry, chainVal_update dec hne, Function.update_of_ne hne]

/-! ## Overlaying a list of pairs -/

section overlay
variable [DecidableEq D]

/-- The table `g` with the pairs of `l` written over it, the first pair on top. -/
def overlay (l : List (D × Y)) (g : D → Y) : D → Y := fun y => (l.lookup y).getD (g y)

theorem overlay_nil (g : D → Y) : overlay [] g = g := by
  funext y
  simp [overlay]

/-- The first pair of the list is the outermost update. -/
theorem overlay_cons (p : D × Y) (l : List (D × Y)) (g : D → Y) :
    overlay (p :: l) g = Function.update (overlay l g) p.1 p.2 := by
  funext y
  obtain ⟨a, b⟩ := p
  by_cases h : y = a
  · subst h
    simp [overlay]
  · have hb : (y == a) = false := beq_eq_false_iff_ne.mpr h
    simp [overlay, List.lookup_cons, hb, Function.update_of_ne h]

/-- The pairs of the first list shadow those of the second. -/
theorem overlay_append (l₁ l₂ : List (D × Y)) (g : D → Y) :
    overlay (l₁ ++ l₂) g = overlay l₁ (overlay l₂ g) := by
  induction l₁ with
  | nil => simp [overlay_nil]
  | cons p l ih => rw [List.cons_append, overlay_cons, overlay_cons, ih]

end overlay

/-! ## One chain -/

section chain
variable [DecidableEq D]

/-- The table `G` with a chain of `n` links of the entry `e` programmed into it, from the
    value `b` at depth `j`: the link `us j` at the point `enc e j b`, the link `us (j + 1)`
    at the point `enc e (j + 1) (dec e j (us j))`, and so on, the first link on top. -/
def chainUpd (e : Fin E) (us : Fin L → Y) : ℕ → ℕ → B → (D → Y) → (D → Y)
  | 0, _, _, G => G
  | n + 1, j, b, G =>
    if h : j < L then
      Function.update (chainUpd e us n (j + 1) (dec e j (us ⟨j, h⟩)) G) (enc e j b) (us ⟨j, h⟩)
    else G

theorem chainUpd_succ (e : Fin E) (us : Fin L → Y) (n j : ℕ) (b : B) (G : D → Y) (h : j < L) :
    chainUpd enc dec e us (n + 1) j b G =
      Function.update (chainUpd enc dec e us n (j + 1) (dec e j (us ⟨j, h⟩)) G) (enc e j b)
        (us ⟨j, h⟩) := by
  simp [chainUpd, h]

/-- The chain from the depth `j` ignores the links before it. -/
theorem chainUpd_update (e : Fin E) (us : Fin L → Y) {i : Fin L} (v : Y) :
    ∀ (n j : ℕ) (b : B) (G : D → Y), i.val < j →
      chainUpd enc dec e (Function.update us i v) n j b G = chainUpd enc dec e us n j b G
  | 0, _, _, _, _ => rfl
  | n + 1, j, b, G, hij => by
    by_cases h : j < L
    · have hne : (⟨j, h⟩ : Fin L) ≠ i := fun hji => by simp [← hji] at hij
      rw [chainUpd_succ enc dec e _ n j b G h, chainUpd_succ enc dec e us n j b G h,
        Function.update_of_ne hne, chainUpd_update e us v n (j + 1) _ G (by omega)]
    · simp [chainUpd, h]

/-- `prEvent_resample` for `Fin n → α` with the default sampler. -/
theorem resample_fin {α : Type} [SampleableType α] {n : ℕ} (i : Fin n)
    (f : (Fin n → α) → ProbComp Prop) :
    prEvent ($ᵗ (Fin n → α) >>= f) =
      prEvent ($ᵗ α >>= fun u => $ᵗ (Fin n → α) >>= fun g => f (Function.update g i u)) := by
  rw [prEvent_uniformSample_bind_congr instSampleableTypeFinFunc instSampleableTypePiFintype]
  rw [CommitReveal.prEvent_resample i f]
  exact CommitReveal.prEvent_bind_congr' _ _ _ fun u => prEvent_uniformSample_bind_congr _ _ _

/-- The pairs from depth `j` to depth `j + n` of a chain written over `G` are `chainUpd`,
    as long as the links stay below `L`. -/
theorem overlay_range' (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (e : Fin E) (G : D → Y) :
    ∀ n j : ℕ, j + n ≤ L →
      overlay ((List.range' j n).filterMap fun k =>
          if h : k < L then some (enc e k (chainVal dec x ℓ e k), ℓ e ⟨k, h⟩) else none) G =
        chainUpd enc dec e (ℓ e) n j (chainVal dec x ℓ e j) G
  | 0, j, _ => by simp [overlay_nil, chainUpd]
  | n + 1, j, hj => by
    have h : j < L := by omega
    have hv : chainVal dec x ℓ e (j + 1) = dec e j (ℓ e ⟨j, h⟩) := by simp [chainVal, h]
    simp only [List.range'_succ, List.filterMap_cons, h, ↓reduceDIte]
    rw [overlay_cons, chainUpd_succ enc dec e _ n j _ _ h,
      overlay_range' x ℓ e G n (j + 1) (by omega)]
    simp only [hv]

/-- The pairs of an entry written over `G` are its chain `chainUpd`. -/
theorem overlay_entry (hL : ∀ e, len e ≤ L) (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (e : Fin E)
    (G : D → Y) :
    overlay (entry len enc dec x ℓ e) G = chainUpd enc dec e (ℓ e) (len e) 0 (x e) G := by
  have := overlay_range' enc dec x ℓ e G (len e) 0 (by have := hL e; omega)
  rw [entry, List.range_eq_range']
  exact this

variable [Fintype D] [SampleableType Y]

/-- A uniform table with a chain written over it is a uniform table, when the links
    are uniform and drawn independently of it: `n` links of the entry `e` from the value `b`
    at depth `j`, `j + n ≤ L`. -/
theorem chain_resample (e : Fin E) (n : ℕ) :
    ∀ (j : ℕ) (b : B) (f : (D → Y) → ProbComp Prop), j + n ≤ L →
      prEvent ($ᵗ (D → Y) >>= f) =
        prEvent ($ᵗ (Fin L → Y) >>= fun us => $ᵗ (D → Y) >>= fun G =>
          f (chainUpd enc dec e us n j b G)) := by
  induction n with
  | zero =>
    intro j b f _
    simp only [chainUpd]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | succ n ih =>
    intro j b f hj
    have h : j < L := by omega
    calc prEvent ($ᵗ (D → Y) >>= f)
        = prEvent ($ᵗ Y >>= fun u => $ᵗ (D → Y) >>= fun T =>
            f (Function.update T (enc e j b) u)) :=
          CommitReveal.prEvent_resample (enc e j b) f
      _ = prEvent ($ᵗ Y >>= fun u => $ᵗ (Fin L → Y) >>= fun us => $ᵗ (D → Y) >>= fun G =>
            f (Function.update (chainUpd enc dec e us n (j + 1) (dec e j u) G) (enc e j b) u)) :=
          CommitReveal.prEvent_bind_congr' _ _ _ fun u =>
            ih (j + 1) (dec e j u) (fun T => f (Function.update T (enc e j b) u)) (by omega)
      _ = prEvent ($ᵗ (Fin L → Y) >>= fun us => $ᵗ (D → Y) >>= fun G =>
            f (Function.update (chainUpd enc dec e us n (j + 1) (dec e j (us ⟨j, h⟩)) G)
              (enc e j b) (us ⟨j, h⟩))) := by
          symm
          rw [resample_fin ⟨j, h⟩]
          simp only [Function.update_self,
            chainUpd_update (i := ⟨j, h⟩) enc dec e _ _ n (j + 1) _ _ (Nat.lt_succ_self j)]
      _ = _ := by simp only [chainUpd_succ enc dec e _ n j b _ h]

/-! ## All chains -/

/-- A uniform table with the chains of the entries of `es` (distinct) written over it,
    the first entry on top, is a uniform table. -/
theorem key (hL : ∀ e, len e ≤ L) (x : Fin E → B) :
    ∀ (es : List (Fin E)), es.Nodup → ∀ f : (D → Y) → ProbComp Prop,
      prEvent ($ᵗ (D → Y) >>= f) =
        prEvent ($ᵗ (Fin E → Fin L → Y) >>= fun ℓ => $ᵗ (D → Y) >>= fun g =>
          f (overlay (es.flatMap (entry len enc dec x ℓ)) g))
  | [], _, f => by
    simp only [List.flatMap_nil, overlay_nil]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | e :: es, hnd, f => by
    obtain ⟨he, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons, overlay_append, overlay_entry len enc dec hL]
    symm
    rw [resample_fin e]
    simp only [Function.update_self, flatMap_entry_update len enc dec _ he]
    calc _ = prEvent ($ᵗ (Fin L → Y) >>= fun us => $ᵗ (D → Y) >>= fun G =>
            f (chainUpd enc dec e us (len e) 0 (x e) G)) :=
          CommitReveal.prEvent_bind_congr' _ _ _ fun us =>
            (key hL x es hnd' (fun G => f (chainUpd enc dec e us (len e) 0 (x e) G))).symm
      _ = _ := (chain_resample enc dec e (len e) 0 (x e) f (by have := hL e; omega)).symm

end chain

end Program

/-- The game of Definition 4 for the chain scheme is the ideal game. -/
theorem experiment_eq_ideal [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
    (secrets : ProbComp (Fin E → B))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (hL : ∀ e, len e ≤ L)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (φ : (D → Y) → ((Fin E → B) × (Fin E → B)) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← experiment (scheme len enc dec secrets allowed adm ht) adv}[φ w.1 w.2.1 w.2.2] =
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        φ (table len enc dec w.1 w.2.1 w.2.2.1)
          (w.1, pkOf len enc dec (table len enc dec w.1 w.2.1 w.2.2.1) w.1) w.2.2.2] := by
  have hk : ∀ H : D → Y, (scheme len enc dec secrets allowed adm ht).keygen H =
      (do let x ← secrets; return (x, pkOf len enc dec H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (scheme len enc dec secrets allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [experiment, idealGame, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  exact Program.key len enc dec hL x (List.finRange E) (List.nodup_finRange E)
    (fun H => (fun a => φ H (x, pkOf len enc dec H x) a) <$> adv (pkOf len enc dec H x))

end Introspection.Malleable.Chain
