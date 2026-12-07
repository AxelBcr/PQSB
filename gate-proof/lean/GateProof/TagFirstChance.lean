/-
Claim 4 for the candidate with tags over groups: the chance for a party with one spend, with the
count of arrangements in the place of `g!`, and the second part in the quoted form of
`ChainFirst.lean`.

* `ofOrderN`, `admittedT`, `admittedT_card_le`: the orders of the spend's openings that the walk
  accepts with some aim of its tags, as maps; at most `tarrangements` of them, since each takes at
  least one aim.
* `chain_party_tag_first`, `chain_party_tag_first_tries`: `A prod p_i` plus
  `sum_{l < g} (g)_(l+1) (prod_{j < l} p_j) b_l`, with `A` the arrangements the spend leaves, for one
  try and for `q`.
-/
import GateProof.TagFirstCases
import GateProof.ChainFirst

namespace Gate

open Finset
open scoped Classical

/-- An order of `range h` as a map on `Fin h`. -/
def ofOrderN (h : ℕ) (σ : List ℕ) : Fin h → Fin h :=
  fun i => ⟨σ.getD i.val 0 % h, Nat.mod_lt _ i.pos⟩

theorem ofOrderN_injective (h : ℕ) (σ : List ℕ) (hσ : σ ∈ orders (List.range h)) :
    Function.Injective (ofOrderN h σ) := by
  have hp := orders_perm _ σ hσ
  have hnd : σ.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hl : σ.length = h := by rw [hp.length_eq, List.length_range]
  have hlt : ∀ i (hi : i < σ.length), σ[i] < h := fun i hi =>
    List.mem_range.mp (hp.subset (List.getElem_mem hi))
  intro i j hij
  simp only [ofOrderN, Fin.mk.injEq] at hij
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    Nat.mod_eq_of_lt (hlt _ (by omega)), Nat.mod_eq_of_lt (hlt _ (by omega))] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

/-- **The admitted assignments, as maps:** the orders of the `h` shown openings that the walk
accepts with some aim of the shown tags. `GE` the entries of the openings, `TE` those of the tags. -/
noncomputable def admittedT (G0 : TGen) (pool : List Bytes) (evs : List REv) (GE TE : List Bytes) :
    Finset (Fin GE.length → Fin GE.length) :=
  (((orders (List.range GE.length)).filter fun σ => (orders (List.range TE.length)).any fun τ =>
      twalk G0 pool evs (fun p => GE.getD (σ.getD p 0) []) (fun g => TE.getD (τ.getD g 0) [])).toFinset).image
    (ofOrderN GE.length)

theorem admittedT_injective (G0 : TGen) (pool : List Bytes) (evs : List REv) (GE TE : List Bytes) :
    ∀ π ∈ admittedT G0 pool evs GE TE, Function.Injective π := by
  intro π hπ
  simp only [admittedT, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hπ
  obtain ⟨σ, ⟨hσ, -⟩, rfl⟩ := hπ
  exact ofOrderN_injective _ σ hσ

theorem filter_any_le (σs τs : List (List ℕ)) (P : List ℕ → List ℕ → Bool) :
    (σs.filter fun σ => τs.any (P σ)).length ≤
      (σs.flatMap fun σ => τs.map fun τ => (σ, τ)).countP (fun x => P x.1 x.2) := by
  induction σs with
  | nil => simp
  | cons σ σs ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.countP_append]
    split_ifs with h
    · simp only [List.length_cons]
      have : 1 ≤ (τs.map fun τ => (σ, τ)).countP (fun x => P x.1 x.2) := by
        rw [List.countP_map]
        obtain ⟨τ, hτ, hp⟩ := List.any_eq_true.mp h
        exact List.countP_pos_iff.mpr ⟨τ, hτ, by simpa using hp⟩
      omega
    · omega

/-- There are at most `tarrangements` admitted assignments. -/
theorem admittedT_card_le (G0 : TGen) (pool : List Bytes) (evs : List REv) (GE TE : List Bytes) :
    (admittedT G0 pool evs GE TE).card ≤ tarrangements G0 pool evs GE TE := by
  unfold admittedT tarrangements
  refine (Finset.card_image_le).trans ((List.toFinset_card_le _).trans ?_)
  exact filter_any_le _ _ (fun σ τ =>
    twalk G0 pool evs (fun p => GE.getD (σ.getD p 0) []) (fun g => TE.getD (τ.getD g 0) []))

section bound

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty]

/-- **Claim 4: a party with one spend of the lock with tags over groups.** The chance that some
admitted assignment of the `h` shown openings passes every gate is at most `A` times the product of
the forced chances, `A` the count of arrangements that the spend leaves, plus the second part in the
quoted form. -/
theorem chain_party_tag_first (G0 : TGen) (pool : List Bytes) (evs : List REv) (GE TE : List Bytes)
    (G : Fin GE.length → Fin GE.length → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : Fin GE.length → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table)
    (oth : Fin GE.length → Digests n Ty) (p b : Fin GE.length → ℚ)
    (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i) (hb : ∀ i a, (G i a).others Ty ≤ b i) :
    chance ((admittedT G0 pool evs GE TE).biUnion fun π =>
        univ.filter (fun ω : Fin (GE.length + 1) → ZMod n =>
          ∀ i : Fin GE.length, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      tarrangements G0 pool evs GE TE * ∏ i, p i +
        ∑ l : Fin GE.length, ((GE.length.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin GE.length => j.val < l.val), p j) * b l) := by
  refine (chain_party_gates_first _ (admittedT_injective G0 pool evs GE TE) G h h2 s0 hs0 oth p b
    hp hb).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedT_card_le G0 pool evs GE TE

/-- **The same for `q` tries:** `q` times the bound. -/
theorem chain_party_tag_first_tries (G0 : TGen) (pool : List Bytes) (evs : List REv)
    (GE TE : List Bytes) (G : Fin GE.length → Fin GE.length → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin GE.length → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table)
    (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (GE.length + 1) → ZMod n) → Fin GE.length →
      Digests n Ty)
    (p b : Fin GE.length → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i) :
    chance (univ.filter (fun ω : Fin q → Fin (GE.length + 1) → ZMod n =>
      ∃ j, ∃ π ∈ admittedT G0 pool evs GE TE, ∀ i : Fin GE.length, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (tarrangements G0 pool evs GE TE * ∏ i, p i +
        ∑ l : Fin GE.length, ((GE.length.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin GE.length => j.val < l.val), p j) * b l)) := by
  refine (chain_party_tries_first _ (admittedT_injective G0 pool evs GE TE) G h h2 s0 hs0 q oth p b
    hp hb).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedT_card_le G0 pool evs GE TE

end bound

/-- **The order of a party's own witness is admitted.** In the sixth case of `tag_party`, the order
of the shown openings at the positions is among `admittedT` for the spend's openings and tags. -/
theorem ofOrderN_mem_admittedT (G0 : TGen) (pool : List Bytes) (evs : List REv) (GE TE : List Bytes)
    (σ τ : List ℕ) (hσ : σ ∈ orders (List.range GE.length)) (hτ : τ ∈ orders (List.range TE.length))
    (hw : twalk G0 pool evs (fun p => GE.getD (σ.getD p 0) []) (fun g => TE.getD (τ.getD g 0) []) = true) :
    ofOrderN GE.length σ ∈ admittedT G0 pool evs GE TE := by
  simp only [admittedT, Finset.mem_image, List.mem_toFinset, List.mem_filter]
  exact ⟨σ, ⟨hσ, List.any_eq_true.mpr ⟨τ, hτ, hw⟩⟩, rfl⟩

end Gate
