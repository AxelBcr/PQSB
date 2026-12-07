/-
The second part of the bound in the quoted form, for a chain.

The figures of `docs/pins.md` and `docs/p2wsh.md` (branch `pqai-btc-pins`) take for the second part
`sum_l (h)_l prod_{j<l} p_j Delta_l`. `chain_party_le` of `Chain.lean` and `chain_party_le_far` of
`PinsChance.lean` prove other forms. This file proves the quoted one, with `b l` (the chance of
`GateSetup.others` at gate `l`) in the place of `Delta_l`:

    chance  <=  A prod_j p_j  +  sum_{l < g} (g)_(l+1) (prod_{j < l} p_j) b_l.

The argument, checked here against the model:

1. A try that passes every gate either passes every gate by the signature of the construction, or
   has a first gate `l` that it passes by another signature. Then gates `0 .. l - 1` pass by the
   construction (`chain_party_le_first`, the split by `Finset.min'`).
2. The construction's event at gate `j` is `hit`: `(ω (j + 1) - ω j) / k ∈ D`, so it reads the
   difference of the two digests alone. The other signature's event at gate `l` is a pair event
   on places `l` and `l + 1`. Peeling the gates from the front, place `j` is read by gate `j` alone
   among the gates `j .. l - 1` and the pair event at `l`, and for each value of the other places
   exactly `|D j|` of its values pass gate `j` (`slice_hit_first`). So the chance is the product
   (`chance_firstOther`). This is the bijection `(z_0 .. z_(l+1)) -> (d_0 .. d_(l-1), z_l, z_(l+1))`
   of the task, taken one place at a time. Under A1 the events are independent; no event reads
   more than the task says.
3. The event depends on the assignment only through the openings at gates `0 .. l`: an injective
   map `Fin (l + 1) ↪ Fin g`, of which there are `(g)_(l+1)` (`Fintype.card_embedding_eq`).

* `firstOther`, `firstOther_update`, `chance_firstOther`: the event of step 2 and its chance.
* `extendEmb`: an embedding of the first `l + 1` gates, as a map on all gates.
* `chain_party_le_first`: the bound for a chain, over any set of one-to-one assignments.
* `chain_party_gates_first`, `chain_party_tries_first`: for the gates of the lock, and for `q`
  tries.
* `chain_party_pins_first`, `chain_party_pins_first_tries`: for the lock with pins, with `A` the
  count of arrangements of claim 3, as `chain_party_pins_far` and `chain_party_pins_far_tries`.

No existing theorem is changed.
-/
import GateProof.PinsChance

namespace Gate

open Finset
open scoped Classical

section first

variable {n : ℕ} [Fact n.Prime] {g : ℕ}

/-- The outcomes for which every gate `j` with `r ≤ j < l` passes by the signature of the
construction (scalar `k j`, values `D j`) and gate `l` passes with a pair of digests in `O`. -/
noncomputable def firstOther (k : Fin g → ZMod n) (D : Fin g → Finset (ZMod n)) (l : Fin g)
    (O : Finset (ZMod n × ZMod n)) (r : ℕ) : Finset (Fin (g + 1) → ZMod n) :=
  univ.filter (fun ω => (∀ j : Fin g, r ≤ j.val → j.val < l.val →
    ω ∈ hit (k j) (D j) j.castSucc j.succ) ∧ (ω l.castSucc, ω l.succ) ∈ O)

/-- A place before `r` is read by none of the events of `firstOther _ _ l _ r`. -/
theorem firstOther_update (k : Fin g → ZMod n) (D : Fin g → Finset (ZMod n)) (l : Fin g)
    (O : Finset (ZMod n × ZMod n)) (r : ℕ) (hr : r ≤ l.val) (z : Fin (g + 1)) (hz : z.val < r)
    (ω : Fin (g + 1) → ZMod n) (v : ZMod n) :
    Function.update ω z v ∈ firstOther k D l O r ↔ ω ∈ firstOther k D l O r := by
  have hl1 : l.castSucc ≠ z := by
    intro h; have := congrArg Fin.val h; simp only [Fin.coe_castSucc] at this; omega
  have hl2 : l.succ ≠ z := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
  simp only [firstOther, mem_filter, mem_univ, true_and, Function.update_of_ne hl1,
    Function.update_of_ne hl2]
  refine and_congr_left' (forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_)
  refine hit_update ?_ ?_ ω v
  · intro h; have := congrArg Fin.val h; simp only [Fin.coe_castSucc] at this; omega
  · intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega

/-- **The construction at the gates before `l` and another signature at `l` are independent.**
The chance that gates `r .. l - 1` pass by the construction and gate `l` with a pair of `O` is the
product of the gates' chances `|D j| / n` and the chance of `O`. By induction on `l - r`, peeling
gate `r`, whose first place no other event reads. -/
theorem chance_firstOther (k : Fin g → ZMod n) (hk : ∀ j, k j ≠ 0) (D : Fin g → Finset (ZMod n))
    (l : Fin g) (O : Finset (ZMod n × ZMod n)) :
    ∀ t r, r + t = l.val →
      chance (firstOther k D l O r) =
        (∏ j ∈ univ.filter (fun j : Fin g => r ≤ j.val ∧ j.val < l.val),
          ((D j).card : ℚ) / n) * chance O := by
  have hne : l.castSucc ≠ l.succ := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.coe_castSucc, Fin.val_succ] at this; omega
  intro t
  induction t with
  | zero =>
    intro r hr
    have h0 : firstOther k D l O r = pairEvent l.castSucc l.succ O := by
      ext ω
      simp only [firstOther, pairEvent, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro _ j hj1 hj2
      omega
    have hf : univ.filter (fun j : Fin g => r ≤ j.val ∧ j.val < l.val) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
        not_lt]
      intro h1
      omega
    rw [h0, chance_pairEvent hne, hf, prod_empty, one_mul]
  | succ t ih =>
    intro r hr
    have hrg : r < g := by have := l.isLt; omega
    set j0 : Fin g := ⟨r, hrg⟩ with hj0
    have hj0v : j0.val = r := rfl
    have hsplit : firstOther k D l O r =
        hit (k j0) (D j0) j0.castSucc j0.succ ∩ firstOther k D l O (r + 1) := by
      ext ω
      simp only [firstOther, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, hO⟩
        exact ⟨h j0 (by omega) (by omega), fun j hj1 hj2 => h j (by omega) hj2, hO⟩
      · rintro ⟨h0, h, hO⟩
        refine ⟨fun j hj1 hj2 => ?_, hO⟩
        rcases Nat.eq_or_lt_of_le hj1 with heq | hlt
        · have : j = j0 := Fin.ext (by omega)
          rw [this]
          exact h0
        · exact h j hlt hj2
    have hnej : j0.castSucc ≠ j0.succ := by
      intro h; have := congrArg Fin.val h
      simp only [Fin.coe_castSucc, Fin.val_succ] at this; omega
    have hfilter : univ.filter (fun j : Fin g => r ≤ j.val ∧ j.val < l.val) =
        insert j0 (univ.filter (fun j : Fin g => r + 1 ≤ j.val ∧ j.val < l.val)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with heq | hlt
        · left; exact Fin.ext (by omega)
        · right; exact ⟨hlt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, h2⟩
    have hnot : j0 ∉ univ.filter (fun j : Fin g => r + 1 ≤ j.val ∧ j.val < l.val) := by
      simp only [mem_filter, mem_univ, true_and, not_and, not_lt]
      intro h; omega
    have hpriv := firstOther_update k D l O (r + 1) (by omega) j0.castSucc
      (by simp only [Fin.coe_castSucc]; omega)
    rw [hsplit, chance_inter_private_eq j0.castSucc _ (firstOther k D l O (r + 1)) (D j0).card
      hpriv (fun ω _ => slice_hit_first (hk j0) (D j0) hnej ω), ih (r + 1) (by omega), hfilter,
      prod_insert hnot, ZMod.card]
    ring

/-- An embedding of the first `l + 1` gates, as a map on all gates: the gates after `l` keep
their own number. Only its values at the gates `0 .. l` are read. -/
def extendEmb {l : ℕ} (e : Fin (l + 1) ↪ Fin g) : Fin g → Fin g :=
  fun j => if h : j.val < l + 1 then e ⟨j.val, h⟩ else j

/-- **The chain bound with the second part in the quoted form.** As `chain_party_le_admitted`,
with the second part split at the first gate `l` that passes by another signature: the gates
before it pass by the construction, `(g)_(l+1)` placements of different openings at the gates
`0 .. l`, each with chance at most `prod_{j<l} p_j` times `b l`. -/
theorem chain_party_le_first (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π)
    (k : Fin g → Fin g → ZMod n) (hk : ∀ i a, k i a ≠ 0)
    (Sg O : Fin g → Fin g → Finset (ZMod n × ZMod n)) (D : Fin g → Fin g → Finset (ZMod n))
    (hS : ∀ i a, Sg i a ⊆
      univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k i a ∈ D i a) ∪ O i a)
    (p b : Fin g → ℚ) (hp : ∀ i a, ((D i a).card : ℚ) / n ≤ p i)
    (hb : ∀ i a, chance (O i a) ≤ b i) :
    chance (S.biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ≤
      S.card * ∏ i, p i +
        ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_trans (by positivity) (hp i i)
  let Fst : (Fin g → Fin g) → Finset (Fin (g + 1) → ZMod n) := fun π =>
    univ.filter (fun ω => ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ)
  let Snd : (l : Fin g) → (Fin (l.val + 1) ↪ Fin g) → Finset (Fin (g + 1) → ZMod n) :=
    fun l e => firstOther (fun j => k j (extendEmb e j)) (fun j => D j (extendEmb e j)) l
      (O l (extendEmb e l)) 0
  have hsub : (S.biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ⊆
      (S.biUnion Fst) ∪ (univ : Finset (Fin g)).biUnion
        (fun l => (univ : Finset (Fin (l.val + 1) ↪ Fin g)).biUnion (Snd l)) := by
    intro ω hω
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hω
    obtain ⟨π, hπS, hπ⟩ := hω
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    by_cases hall : ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ
    · exact Or.inl ⟨π, hπS, by simp only [Fst, mem_filter, mem_univ, true_and]; exact hall⟩
    · right
      let Fail := univ.filter
        (fun i : Fin g => ω ∉ hit (k i (π i)) (D i (π i)) i.castSucc i.succ)
      have hFne : Fail.Nonempty := by
        push_neg at hall
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, by simp only [Fail, mem_filter, mem_univ, true_and]; exact hi⟩
      let l := Fail.min' hFne
      have hlF : ω ∉ hit (k l (π l)) (D l (π l)) l.castSucc l.succ := by
        have := min'_mem Fail hFne
        simp only [Fail, mem_filter, mem_univ, true_and] at this
        exact this
      have hbefore : ∀ j : Fin g, j.val < l.val →
          ω ∈ hit (k j (π j)) (D j (π j)) j.castSucc j.succ := by
        intro j hj
        by_contra hc
        have hjF : j ∈ Fail := by
          simp only [Fail, mem_filter, mem_univ, true_and]; exact hc
        have := Fin.le_iff_val_le_val.mp (min'_le Fail j hjF)
        exact absurd hj (by omega)
      have hlg : l.val + 1 ≤ g := l.isLt
      let e : Fin (l.val + 1) ↪ Fin g :=
        ⟨fun t => π (Fin.castLE hlg t), (hinj π hπS).comp (Fin.castLE_injective hlg)⟩
      have hext : ∀ j : Fin g, j.val ≤ l.val → extendEmb e j = π j := by
        intro j hj
        show (if h : j.val < l.val + 1 then e ⟨j.val, h⟩ else j) = π j
        rw [dif_pos (by omega)]
        rfl
      refine ⟨l, e, ?_⟩
      simp only [Snd, firstOther, mem_filter, mem_univ, true_and]
      refine ⟨fun j _ hj => ?_, ?_⟩
      · rw [hext j hj.le]
        exact hbefore j hj
      · rw [hext l le_rfl]
        rcases mem_union.mp (hS l (π l) (hπ l)) with h | h
        · exfalso
          apply hlF
          simp only [mem_filter, mem_univ, true_and] at h
          simp only [hit, mem_filter, mem_univ, true_and]
          exact h
        · exact h
  have h1 : chance (S.biUnion Fst) ≤ S.card * ∏ i, p i := by
    refine chance_biUnion_le_card_mul _ _ _ (fun π _ => ?_)
    have := chance_chain_forced (fun i => k i (π i)) (fun i => hk i (π i)) (fun i => D i (π i))
    simp only [Fst]
    rw [this]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => hp i (π i))
  have h2 : ∀ l : Fin g, chance ((univ : Finset (Fin (l.val + 1) ↪ Fin g)).biUnion (Snd l)) ≤
      ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
        ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l) := by
    intro l
    have hcard : ((univ : Finset (Fin (l.val + 1) ↪ Fin g)).card : ℚ) =
        ((g.descFactorial (l.val + 1) : ℕ) : ℚ) := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [← hcard]
    refine chance_biUnion_le_card_mul _ _ _ (fun e _ => ?_)
    simp only [Snd]
    rw [chance_firstOther (fun j => k j (extendEmb e j)) (fun j => hk j _)
      (fun j => D j (extendEmb e j)) l (O l (extendEmb e l)) l.val 0 (by simp)]
    have hf : univ.filter (fun j : Fin g => 0 ≤ j.val ∧ j.val < l.val) =
        univ.filter (fun j : Fin g => j.val < l.val) := by
      ext j
      simp
    rw [hf]
    exact mul_le_mul (prod_le_prod (fun j _ => by positivity) (fun j _ => hp j _)) (hb l _)
      (chance_nonneg _) (prod_nonneg (fun j _ => hp0 j))
  calc chance _ ≤ chance ((S.biUnion Fst) ∪ (univ : Finset (Fin g)).biUnion
        (fun l => (univ : Finset (Fin (l.val + 1) ↪ Fin g)).biUnion (Snd l))) := chance_mono hsub
    _ ≤ chance (S.biUnion Fst) + chance ((univ : Finset (Fin g)).biUnion
          (fun l => (univ : Finset (Fin (l.val + 1) ↪ Fin g)).biUnion (Snd l))) :=
        chance_union_le _ _
    _ ≤ S.card * ∏ i, p i +
          ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
            ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l) :=
        add_le_add h1 ((chance_biUnion_le _ _).trans (sum_le_sum (fun l _ => h2 l)))

/-- **The paper's chained bound, with `g!`** (Appendix "Reusing hashes between neighboring
positions" of `Paper/introspection-pqsb.tex`): `chain_party_le_first` over every permutation. -/
theorem chain_party_le_first_perms (k : Fin g → Fin g → ZMod n) (hk : ∀ i a, k i a ≠ 0)
    (Sg O : Fin g → Fin g → Finset (ZMod n × ZMod n)) (D : Fin g → Fin g → Finset (ZMod n))
    (hS : ∀ i a, Sg i a ⊆
      univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k i a ∈ D i a) ∪ O i a)
    (p b : Fin g → ℚ) (hp : ∀ i a, ((D i a).card : ℚ) / n ≤ p i)
    (hb : ∀ i a, chance (O i a) ≤ b i) :
    chance ((univ : Finset (Equiv.Perm (Fin g))).biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ≤
      g.factorial * ∏ i, p i +
        ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l) := by
  have hp0 : 0 ≤ ∏ i, p i := prod_nonneg (fun i _ => le_trans (by positivity) (hp i i))
  have hinj : ∀ π ∈ Finset.image (fun σ : Equiv.Perm (Fin g) => (⇑σ : Fin g → Fin g)) univ,
      Function.Injective π := by
    intro π hπ
    obtain ⟨σ, -, rfl⟩ := mem_image.mp hπ
    exact Equiv.injective σ
  have h := chain_party_le_first _ hinj k hk Sg O D hS p b hp hb
  have heq : (Finset.image (fun σ : Equiv.Perm (Fin g) => (⇑σ : Fin g → Fin g)) univ).biUnion
      (fun π => univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) =
      (univ : Finset (Equiv.Perm (Fin g))).biUnion (fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) := by
    ext ω
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, hσ⟩
      exact ⟨σ, hσ⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, ⟨σ, rfl⟩, hσ⟩
  rw [heq] at h
  refine h.trans ?_
  gcongr
  have hc := card_image_le (s := (univ : Finset (Equiv.Perm (Fin g))))
    (f := fun σ : Equiv.Perm (Fin g) => (⇑σ : Fin g → Fin g))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at hc
  exact_mod_cast hc

end first

section gatesfirst

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty] {g : ℕ}

/-- **The gates of the lock, over a set of assignments, with the second part in the quoted
form.** As `chain_party_gates_far`, with the second part of `chain_party_le_first`. -/
theorem chain_party_gates_first (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π) (G : Fin g → Fin g → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table)
    (oth : Fin g → Digests n Ty) (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i) :
    chance (S.biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      S.card * ∏ i, p i +
        ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  refine chain_party_le_first S hinj (fun i a => (G i a).k) (fun i a => (G i a).k_ne)
    (fun i a => passGiven fn (G i a).r0 (s0 a) (G i a).W h (oth i))
    (fun i a => otherGiven fn (G i a).r0 (s0 a) (G i a).k (G i a).W h (oth i))
    (fun i a => passAll (G i a).L (s0 a)) (fun i a => ?_) p b (fun i a => ?_) (fun i a => ?_)
  · have hsub := passGiven_subset h (oth i) h2 (G i a).k_ne (G i a).r0_ne
      ((G i a).range _ (hs0 i a)).ne_zero (G i a).pair ((G i a).range _ (hs0 i a)) (G i a).hW
    intro q hq
    have := hsub hq
    simp only [otherGiven, intendedPairs, mem_union] at this ⊢
    tauto
  · rw [card_passAll ((G i a).range _ (hs0 i a))]
    push_cast
    exact hp i a
  · exact (chance_otherGiven_le (G i a) h (oth i) (hs0 i a)).trans (hb i a)

/-- **The same for `q` tries:** `q` times the bound. -/
theorem chain_party_tries_first (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π) (G : Fin g → Fin g → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π ∈ S, ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (S.card * ∏ i, p i +
        ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l)) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have key := chance_tries_le (Ω := Fin q → Fin (g + 1) → ZMod n) (univ : Finset (Fin q))
    (fun j => Equiv.funSplitAt j (Fin (g + 1) → ZMod n))
    (fun j rest => S.biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
          passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j rest i)))
    (S.card * ∏ i, p i +
      ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
        ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l))
    (fun j _ rest => chain_party_gates_first S hinj G h h2 s0 hs0 (oth j rest) p b hp hb)
  rw [card_univ, Fintype.card_fin] at key
  refine le_trans (chance_mono (fun ω hω => ?_)) key
  simp only [mem_filter, mem_univ, true_and] at hω
  obtain ⟨j, π, hπ, hj⟩ := hω
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨j, π, hπ, by simpa [Equiv.funSplitAt, Equiv.piSplitAt] using hj⟩

end gatesfirst

section pinsfirst

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty] {g : ℕ}
variable {α : Type*} [DecidableEq α]

/-- **Claim 4 with the second part in the quoted form.** For the lock with pins: `A` the count of
arrangements of claim 3, times the product of the forced chances, plus
`sum_{l < g} (g)_(l+1) (prod_{j < l} p_j) b_l`. -/
theorem chain_party_pins_first (k : ℕ) (T : List α) (Ge : Fin g → α) (pool : List α)
    (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n)
    (hs0 : ∀ i a, s0 a ∈ (G i a).table) (oth : Fin g → Digests n Ty) (p b : Fin g → ℚ)
    (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i) (hb : ∀ i a, (G i a).others Ty ≤ b i) :
    chance ((admittedSet k T Ge pool).biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      arrangements k T Ge 0 pool (List.finRange g) * ∏ i, p i +
        ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l) := by
  refine (chain_party_gates_first _ (admittedSet_injective k T Ge pool) G h h2 s0 hs0 oth p b
    hp hb).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedSet_card_le k T Ge pool

/-- **The same for `q` tries:** `q` times the bound. -/
theorem chain_party_pins_first_tries (k : ℕ) (T : List α) (Ge : Fin g → α) (pool : List α)
    (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n)
    (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π ∈ admittedSet k T Ge pool, ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (arrangements k T Ge 0 pool (List.finRange g) * ∏ i, p i +
        ∑ l : Fin g, ((g.descFactorial (l.val + 1) : ℕ) : ℚ) *
          ((∏ j ∈ univ.filter (fun j : Fin g => j.val < l.val), p j) * b l)) := by
  refine (chain_party_tries_first _ (admittedSet_injective k T Ge pool) G h h2 s0 hs0 q oth p b
    hp hb).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedSet_card_le k T Ge pool

end pinsfirst

end Gate
