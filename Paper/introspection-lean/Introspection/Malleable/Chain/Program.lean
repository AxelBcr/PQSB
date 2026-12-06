import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: the ideal game.

    * Facts about `table`: off the programmed points it is `g`
      (`table_of_not_programmed`); on them it does not depend on `g`
      (`table_programmed_eq`); when the chain values are distinct it follows
      the chains (`table_chainVal`, `iterate_table`).
    * `advantage_eq_ideal`: sampling the oracle uniformly is the same as
      sampling uniform links `ℓ` and a uniform background table `g` and
      programming the chains into `g` (`table`). The identity is exact: it
      needs no distinctness of the chain values.

    Proof of the identity. `table` writes the list of pairs over `g`, the
    first pair on top (`Program.overlay`). A chain from `s` through the links
    `u₁, u₂, ...` is therefore the nested update `G[s := u₁][u₁ := u₂]...`, the
    first link applied last (`Program.chainUpd`). A uniform table with one
    chain written over it is a uniform table (`Program.chain_resample`), by
    induction on the length of the chain: redraw the cell at `s` with a fresh
    uniform `u` (`CommitReveal.prEvent_resample`), then take `u` to be the
    first link, by redrawing that link among the uniform links, which the rest
    of the chain does not read; the rest of the chain, started at `u`, is the
    induction hypothesis. The same step, entry by entry with the row `ℓ e`
    redrawn, handles all the chains (`Program.key`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {X : Type} {E t L : ℕ} (len : Fin E → ℕ)

namespace Program

/-! ## The pairs of `table` -/

/-- The programmed pairs of one entry, by increasing depth. -/
def entry (x : Fin E → X) (ℓ : Fin E → Fin L → X) (e : Fin E) : List (X × X) :=
  (List.range (len e)).map fun k => (chainVal x ℓ e k, chainVal x ℓ e (k + 1))

/-- The pairs of `table` are the steps `(chainVal e k, chainVal e (k + 1))`, `k < len e`. -/
theorem mem_pairs {x : Fin E → X} {ℓ : Fin E → Fin L → X} {p : X × X} :
    p ∈ pairs len x ℓ ↔
      ∃ e k, k < len e ∧ (chainVal x ℓ e k, chainVal x ℓ e (k + 1)) = p := by
  simp [pairs, List.mem_flatMap, List.mem_map, List.mem_range]

/-- The links of another entry do not change the chain values of this one. -/
theorem chainVal_update {x : Fin E → X} {ℓ : Fin E → Fin L → X} {e e' : Fin E} (hne : e' ≠ e)
    (us : Fin L → X) : chainVal x (Function.update ℓ e us) e' = chainVal x ℓ e' := by
  funext k
  cases k <;> simp [chainVal, Function.update_of_ne hne]

/-- Replacing the links of an entry `e ∉ es` does not change the pairs of `es`. -/
theorem flatMap_entry_update {x : Fin E → X} {ℓ : Fin E → Fin L → X} {e : Fin E}
    (us : Fin L → X) {es : List (Fin E)} (he : e ∉ es) :
    es.flatMap (entry len x (Function.update ℓ e us)) = es.flatMap (entry len x ℓ) := by
  refine List.flatMap_congr fun e' he' => ?_
  have hne : e' ≠ e := fun h => he (h ▸ he')
  simp [entry, chainVal_update hne]

/-! ## Overlaying a list of pairs -/

section overlay
variable [DecidableEq X]

/-- The table `g` with the pairs of `l` written over it, the first pair on top. -/
def overlay (l : List (X × X)) (g : X → X) : X → X := fun y => (l.lookup y).getD (g y)

theorem overlay_nil (g : X → X) : overlay [] g = g := by
  funext y
  simp [overlay]

/-- The first pair of the list is the outermost update. -/
theorem overlay_cons (p : X × X) (l : List (X × X)) (g : X → X) :
    overlay (p :: l) g = Function.update (overlay l g) p.1 p.2 := by
  funext y
  obtain ⟨a, b⟩ := p
  by_cases h : y = a
  · subst h
    simp [overlay]
  · have hb : (y == a) = false := beq_eq_false_iff_ne.mpr h
    simp [overlay, List.lookup_cons, hb, Function.update_of_ne h]

/-- The pairs of the first list shadow those of the second. -/
theorem overlay_append (l₁ l₂ : List (X × X)) (g : X → X) :
    overlay (l₁ ++ l₂) g = overlay l₁ (overlay l₂ g) := by
  induction l₁ with
  | nil => simp [overlay_nil]
  | cons p l ih => rw [List.cons_append, overlay_cons, overlay_cons, ih]

end overlay

end Program

section table
variable [DecidableEq X]

theorem table_of_not_programmed (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X) {y : X}
    (hy : ¬ Programmed len x ℓ y) : table len x ℓ g y = g y := by
  have hl : (pairs len x ℓ).lookup y = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    obtain ⟨e, k, hk, rfl⟩ := (Program.mem_pairs len).mp hp
    simp only [bne_iff_ne, ne_eq]
    exact fun h => hy ⟨e, k, hk, h.symm⟩
  simp [table, hl]

theorem table_programmed_eq (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g g' : X → X) {y : X}
    (hy : Programmed len x ℓ y) : table len x ℓ g y = table len x ℓ g' y := by
  obtain ⟨e, k, hk, rfl⟩ := hy
  have hs : ((pairs len x ℓ).lookup (chainVal x ℓ e k)).isSome := by
    rw [List.lookup_isSome_iff]
    exact ⟨_, (Program.mem_pairs len).mpr ⟨e, k, hk, rfl⟩, by simp⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  simp only [table, hv, Option.getD_some]

theorem table_chainVal {x : Fin E → X} {ℓ : Fin E → Fin L → X} (hD : Distinct len x ℓ)
    (g : X → X) {e : Fin E} {k : ℕ} (hk : k < len e) :
    table len x ℓ g (chainVal x ℓ e k) = chainVal x ℓ e (k + 1) := by
  have hl : (pairs len x ℓ).lookup (chainVal x ℓ e k) = some (chainVal x ℓ e (k + 1)) := by
    refine lookup_eq_some_of_unique ((Program.mem_pairs len).mpr ⟨e, k, hk, rfl⟩) ?_
    intro p hp hp1
    obtain ⟨e', k', hk', rfl⟩ := (Program.mem_pairs len).mp hp
    obtain ⟨rfl, rfl⟩ := hD e' k' e k hk'.le hk.le hp1
    rfl
  simp [table, hl]

theorem iterate_table {x : Fin E → X} {ℓ : Fin E → Fin L → X} (hD : Distinct len x ℓ)
    (g : X → X) {e : Fin E} {k : ℕ} (hk : k ≤ len e) :
    (table len x ℓ g)^[k] (x e) = chainVal x ℓ e k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), table_chainVal len hD g (by omega)]

end table

namespace Program

/-! ## One chain -/

section chain
variable [DecidableEq X]

/-- The table `G` with a chain of `n` links programmed into it: the link from the
    point `s` to `us j`, from `us j` to `us (j + 1)`, and so on, the first link on top. -/
def chainUpd (us : Fin L → X) : ℕ → ℕ → X → (X → X) → (X → X)
  | 0, _, _, G => G
  | n + 1, j, s, G =>
    if h : j < L then Function.update (chainUpd us n (j + 1) (us ⟨j, h⟩) G) s (us ⟨j, h⟩) else G

theorem chainUpd_succ (us : Fin L → X) (n j : ℕ) (s : X) (G : X → X) (h : j < L) :
    chainUpd us (n + 1) j s G =
      Function.update (chainUpd us n (j + 1) (us ⟨j, h⟩) G) s (us ⟨j, h⟩) := by
  simp [chainUpd, h]

/-- The chain from the depth `j` ignores the links before it. -/
theorem chainUpd_update (us : Fin L → X) {i : Fin L} (v : X) :
    ∀ (n j : ℕ) (s : X) (G : X → X), i.val < j →
      chainUpd (Function.update us i v) n j s G = chainUpd us n j s G
  | 0, _, _, _, _ => rfl
  | n + 1, j, s, G, hij => by
    by_cases h : j < L
    · have hne : (⟨j, h⟩ : Fin L) ≠ i := fun e => by simp [← e] at hij
      rw [chainUpd_succ _ _ _ _ _ h, chainUpd_succ _ _ _ _ _ h, Function.update_of_ne hne,
        chainUpd_update us v n (j + 1) _ G (by omega)]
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
theorem overlay_range' (x : Fin E → X) (ℓ : Fin E → Fin L → X) (e : Fin E) (G : X → X) :
    ∀ n j : ℕ, j + n ≤ L →
      overlay ((List.range' j n).map fun k => (chainVal x ℓ e k, chainVal x ℓ e (k + 1))) G =
        chainUpd (ℓ e) n j (chainVal x ℓ e j) G
  | 0, j, _ => by simp [overlay_nil, chainUpd]
  | n + 1, j, hj => by
    have h : j < L := by omega
    have hv : chainVal x ℓ e (j + 1) = ℓ e ⟨j, h⟩ := by simp [chainVal, h]
    rw [List.range'_succ, List.map_cons, overlay_cons, chainUpd_succ _ _ _ _ _ h,
      overlay_range' x ℓ e G n (j + 1) (by omega)]
    simp only [hv]

/-- The pairs of an entry written over `G` are its chain `chainUpd`. -/
theorem overlay_entry (hL : ∀ e, len e ≤ L) (x : Fin E → X) (ℓ : Fin E → Fin L → X) (e : Fin E)
    (G : X → X) : overlay (entry len x ℓ e) G = chainUpd (ℓ e) (len e) 0 (x e) G := by
  have := overlay_range' x ℓ e G (len e) 0 (by have := hL e; omega)
  rw [entry, List.range_eq_range']
  exact this

variable [Fintype X] [SampleableType X]

/-- A uniform table with a chain written over it is a uniform table, when the links
    are uniform and drawn independently of it: `n` links from the start `s`, `j + n ≤ L`. -/
theorem chain_resample (n : ℕ) :
    ∀ (j : ℕ) (s : X) (f : (X → X) → ProbComp Prop), j + n ≤ L →
      prEvent ($ᵗ (X → X) >>= f) =
        prEvent ($ᵗ (Fin L → X) >>= fun us => $ᵗ (X → X) >>= fun G => f (chainUpd us n j s G)) := by
  induction n with
  | zero =>
    intro j s f _
    simp only [chainUpd]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | succ n ih =>
    intro j s f hj
    have h : j < L := by omega
    calc prEvent ($ᵗ (X → X) >>= f)
        = prEvent ($ᵗ X >>= fun u => $ᵗ (X → X) >>= fun T => f (Function.update T s u)) :=
          CommitReveal.prEvent_resample s f
      _ = prEvent ($ᵗ X >>= fun u => $ᵗ (Fin L → X) >>= fun us => $ᵗ (X → X) >>= fun G =>
            f (Function.update (chainUpd us n (j + 1) u G) s u)) :=
          CommitReveal.prEvent_bind_congr' _ _ _ fun u =>
            ih (j + 1) u (fun T => f (Function.update T s u)) (by omega)
      _ = prEvent ($ᵗ (Fin L → X) >>= fun us => $ᵗ (X → X) >>= fun G =>
            f (Function.update (chainUpd us n (j + 1) (us ⟨j, h⟩) G) s (us ⟨j, h⟩))) := by
          symm
          rw [resample_fin ⟨j, h⟩]
          simp only [Function.update_self,
            chainUpd_update (i := ⟨j, h⟩) _ _ n (j + 1) _ _ (Nat.lt_succ_self j)]
      _ = _ := by simp only [chainUpd_succ _ n j s _ h]

/-! ## All chains -/

/-- A uniform table with the chains of the entries of `es` (distinct) written over it,
    the first entry on top, is a uniform table. -/
theorem key (hL : ∀ e, len e ≤ L) (x : Fin E → X) :
    ∀ (es : List (Fin E)), es.Nodup → ∀ f : (X → X) → ProbComp Prop,
      prEvent ($ᵗ (X → X) >>= f) =
        prEvent ($ᵗ (Fin E → Fin L → X) >>= fun ℓ => $ᵗ (X → X) >>= fun g =>
          f (overlay (es.flatMap (entry len x ℓ)) g))
  | [], _, f => by
    simp only [List.flatMap_nil, overlay_nil]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | e :: es, hnd, f => by
    obtain ⟨he, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons, overlay_append, overlay_entry len hL]
    symm
    rw [resample_fin e]
    simp only [Function.update_self, flatMap_entry_update len _ he]
    calc _ = prEvent ($ᵗ (Fin L → X) >>= fun us => $ᵗ (X → X) >>= fun G =>
            f (chainUpd us (len e) 0 (x e) G)) :=
          CommitReveal.prEvent_bind_congr' _ _ _ fun us =>
            (key hL x es hnd' (fun G => f (chainUpd us (len e) 0 (x e) G))).symm
      _ = _ := (chain_resample (len e) 0 (x e) f (by have := hL e; omega)).symm

end chain

end Program

/-- The game of Definition 4 for the chain scheme is the ideal game. -/
theorem advantage_eq_ideal [Fintype X] [DecidableEq X] [SampleableType X]
    (secrets : ProbComp (Fin E → X))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (hL : ∀ e, len e ≤ L)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) :
    advantage (scheme len secrets allowed adm ht) adv =
      Pr{let w ← idealGame (L := L) len secrets adv}[
        wins (scheme len secrets allowed adm ht) (table len w.1 w.2.1 w.2.2.1)
          (w.1, pkOf len (table len w.1 w.2.1 w.2.2.1) w.1) w.2.2.2] := by
  have hk : ∀ H : X → X, (scheme len secrets allowed adm ht).keygen H =
      (do let x ← secrets; return (x, pkOf len H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → X) × (Fin E → X),
      (scheme len secrets allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [advantage, experiment, idealGame, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  exact Program.key len hL x (List.finRange E) (List.nodup_finRange E)
    (fun H => (fun a => wins (scheme len secrets allowed adm ht) H (x, pkOf len H x) a) <$>
      adv (pkOf len H x))

end Introspection.Malleable.Chain
