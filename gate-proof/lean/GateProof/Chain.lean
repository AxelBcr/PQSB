/-
The chain: neighbouring gates share a digest.

A reader's form of the pool lock (§4k of `multisig/research/gate-private-choices.md`, 29 November
2026): one separator inside each gate and none between gates. Gate `i` then takes its first digest
where gate `i - 1` took its second. A lock of `g` gates has `g + 1` places and so `g + 1` digests
of the opening's type, where a lock with a separator between gates has `2 g`.

The outcome here is a digest for each of the `g + 1` places, uniform and independent: A1 for the
places of the lock, the same assumption that `Pool.lean` uses for two gates.

* `pairEvent x y S`: the digests at the places `x` and `y` are a pair of `S`.
  `chance_pairEvent_inter`: with an event that looks at neither place it multiplies.
* `chance_chainHit`, `chance_chain_forced`: the signatures of the construction at the `g` gates
  are independent, for any sets of values and any scalars: the chance is the product.
* `chain_party_le`: a party with one spend. Some placement of the `g` shown openings passes every
  gate with chance at most `g!` times the product of the forced chances, and for every gate
  `g (g - 1)` times the chance of another signature there times the whole chance of a gate that
  shares no place with it.
* `chain_party_gates`: the same for gates as `GateSetup` describes them, whatever the digests of
  the other types are.
* `chain_party_tries`: for `q` tries.
* `chain_owner_exact`, `chain_banked_owner_le`, `chain_banked_owner_ge`: the owner's count along
  a chain, the counterparts of `pool_owner_exact`, `banked_owner_le` and `banked_owner_ge`. Those
  three give every gate two places of its own and do not cover a chain as they stand.

What this does not give: a product of the bounds of all gates. Two neighbouring gates may pass
with another signature on the same values of the digest they share (`chance_chain_le`). The bound
asks only that every gate has some gate that shares no place with it.
-/
import GateProof.PoolParty

namespace Gate

open Finset
open scoped Classical

/-! ### Two places and the rest -/

section places

variable {n : ℕ} [Fact n.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- The outcomes whose digests at the places `x` and `y` are a pair of `S`. -/
noncomputable def pairEvent (x y : I) (S : Finset (ZMod n × ZMod n)) : Finset (I → ZMod n) :=
  univ.filter (fun ω => (ω x, ω y) ∈ S)

/-- A place that the pair does not use does not move its event. -/
theorem pairEvent_update {x y i : I} (hx : i ≠ x) (hy : i ≠ y) (S : Finset (ZMod n × ZMod n))
    (ω : I → ZMod n) (v : ZMod n) :
    Function.update ω i v ∈ pairEvent x y S ↔ ω ∈ pairEvent x y S := by
  simp only [pairEvent, mem_filter, mem_univ, true_and, Function.update_of_ne hx.symm,
    Function.update_of_ne hy.symm]

theorem pairEvent_mono {x y : I} {S S' : Finset (ZMod n × ZMod n)} (h : S ⊆ S') :
    (pairEvent x y S : Finset (I → ZMod n)) ⊆ pairEvent x y S' := by
  intro ω hω
  simp only [pairEvent, mem_filter, mem_univ, true_and] at hω ⊢
  exact h hω

/-- The signature of the construction, as a pair event. -/
theorem pairEvent_forced (k : ZMod n) (D : Finset (ZMod n)) (x y : I) :
    pairEvent x y (univ.filter (fun p : ZMod n × ZMod n => (p.2 - p.1) / k ∈ D)) = hit k D x y := by
  ext ω
  simp only [pairEvent, hit, mem_filter, mem_univ, true_and]

/-- The outcomes with a given digest at the place `x`. -/
noncomputable def atPlace (x : I) (u : ZMod n) : Finset (I → ZMod n) :=
  univ.filter (fun ω => ω x = u)

theorem slice_atPlace (x : I) (u : ZMod n) (ω : I → ZMod n) :
    (slice x (atPlace x u) ω).card = 1 := by
  have : slice x (atPlace x u) ω = {u} := by
    ext v
    simp only [slice, atPlace, mem_filter, mem_univ, true_and, Function.update_self,
      mem_singleton]
  rw [this, card_singleton]

theorem atPlace_update {x i : I} (hx : i ≠ x) (u : ZMod n) (ω : I → ZMod n) (v : ZMod n) :
    Function.update ω i v ∈ atPlace x u ↔ ω ∈ atPlace x u := by
  simp only [atPlace, mem_filter, mem_univ, true_and, Function.update_of_ne hx.symm]

/-- **Two places and the rest.** `F` looks at neither `x` nor `y`. Then the event that the digests
at `x` and `y` are a pair of `S` multiplies with `F`. -/
theorem chance_pairEvent_inter {x y : I} (hxy : x ≠ y) (S : Finset (ZMod n × ZMod n))
    (F : Finset (I → ZMod n)) (hFx : ∀ ω v, Function.update ω x v ∈ F ↔ ω ∈ F)
    (hFy : ∀ ω v, Function.update ω y v ∈ F ↔ ω ∈ F) :
    chance (pairEvent x y S ∩ F) = chance S * chance F := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  have hsplit : pairEvent x y S ∩ F =
      S.biUnion (fun p => atPlace x p.1 ∩ (atPlace y p.2 ∩ F)) := by
    ext ω
    simp only [pairEvent, atPlace, mem_inter, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨h, hF⟩
      exact ⟨(ω x, ω y), h, rfl, rfl, hF⟩
    · rintro ⟨p, hp, h1, h2, hF⟩
      refine ⟨?_, hF⟩
      rw [h1, h2]
      exact hp
  have hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Disjoint (atPlace x a.1 ∩ (atPlace y a.2 ∩ F) : Finset (I → ZMod n))
        (atPlace x b.1 ∩ (atPlace y b.2 ∩ F)) := by
    intro a _ b _ hab
    rw [disjoint_left]
    intro ω ha hb
    simp only [atPlace, mem_inter, mem_filter, mem_univ, true_and] at ha hb
    exact hab (Prod.ext (ha.1.symm.trans hb.1) (ha.2.1.symm.trans hb.2.1))
  have hone : ∀ p ∈ S, chance (atPlace x p.1 ∩ (atPlace y p.2 ∩ F) : Finset (I → ZMod n)) =
      1 / (n : ℚ) ^ 2 * chance F := by
    intro p _
    have h2 : chance (atPlace y p.2 ∩ F : Finset (I → ZMod n)) = 1 / (n : ℚ) * chance F := by
      have := chance_inter_private_eq y (atPlace y p.2) F 1 hFy
        (fun ω _ => slice_atPlace y p.2 ω)
      rw [this, ZMod.card]
      norm_num
    have h1 := chance_inter_private_eq x (atPlace x p.1) (atPlace y p.2 ∩ F) 1
      (fun ω v => by
        simp only [mem_inter, atPlace_update hxy, hFx])
      (fun ω _ => slice_atPlace x p.1 ω)
    rw [h1, h2, ZMod.card]
    field_simp
    norm_num
  rw [hsplit, chance_biUnion_disjoint _ _ hdisj, sum_congr rfl hone, sum_const, nsmul_eq_mul,
    chance_pairs]
  field_simp

/-- The chance of a pair event is the chance of its set of pairs. -/
theorem chance_pairEvent {x y : I} (hxy : x ≠ y) (S : Finset (ZMod n × ZMod n)) :
    chance (pairEvent x y S : Finset (I → ZMod n)) = chance S := by
  have h := chance_pairEvent_inter hxy S (univ : Finset (I → ZMod n)) (fun _ _ => by simp)
    (fun _ _ => by simp)
  have h1 : chance (univ : Finset (I → ZMod n)) = 1 := by
    have : (Fintype.card (I → ZMod n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold chance
    rw [card_univ, div_self this]
  rwa [inter_univ, h1, mul_one] at h

end places

/-! ### The signatures of the construction along the chain -/

section chain

variable {n : ℕ} [Fact n.Prime] {g : ℕ}

/-- The outcomes for which the signature of the construction passes at each of the first `r`
gates of a chain. Gate `i` takes its digests at the places `i` and `i + 1`, has the scalar `k i`,
and `D i` is the set of values of `(Y - X) / k` that pass it. -/
noncomputable def chainHit (k : Fin g → ZMod n) (D : Fin g → Finset (ZMod n)) (r : ℕ) :
    Finset (Fin (g + 1) → ZMod n) :=
  univ.filter (fun ω => ∀ i : Fin g, i.val < r → ω ∈ hit (k i) (D i) i.castSucc i.succ)

/-- The first `r` gates do not look at a place behind place `r`. -/
theorem chainHit_update (k : Fin g → ZMod n) (D : Fin g → Finset (ZMod n)) (r : ℕ)
    (j : Fin (g + 1)) (hj : r < j.val) (ω : Fin (g + 1) → ZMod n) (v : ZMod n) :
    Function.update ω j v ∈ chainHit k D r ↔ ω ∈ chainHit k D r := by
  simp only [chainHit, mem_filter, mem_univ, true_and]
  refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
  refine hit_update ?_ ?_ ω v
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.coe_castSucc] at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_succ] at this
    omega

/-- **The signatures of the construction along a chain are independent.** For any scalars other
than zero and any sets of values, the chance that the first `r` gates all pass with the signature
of the construction is the product of the gates' chances. Each gate brings one new place. -/
theorem chance_chainHit (k : Fin g → ZMod n) (hk : ∀ i, k i ≠ 0) (D : Fin g → Finset (ZMod n))
    (r : ℕ) (hr : r ≤ g) :
    chance (chainHit k D r) =
      ∏ i ∈ univ.filter (fun i : Fin g => i.val < r), ((D i).card : ℚ) / n := by
  induction r with
  | zero =>
    have h0 : chainHit k D 0 = univ := by
      ext ω
      simp [chainHit]
    have h1 : chance (univ : Finset (Fin (g + 1) → ZMod n)) = 1 := by
      have : (Fintype.card (Fin (g + 1) → ZMod n) : ℚ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      unfold chance
      rw [card_univ, div_self this]
    rw [h0, h1]
    simp
  | succ r ih =>
    have hrg : r < g := hr
    set i0 : Fin g := ⟨r, hrg⟩ with hi0
    have hsplit : chainHit k D (r + 1) =
        hit (k i0) (D i0) i0.castSucc i0.succ ∩ chainHit k D r := by
      ext ω
      simp only [chainHit, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        exact ⟨h i0 (Nat.lt_succ_self r), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩
      · rintro ⟨h0, h⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact h i hlt
        · have : i = i0 := Fin.ext heq
          rw [this]
          exact h0
    have hne : i0.castSucc ≠ i0.succ := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.coe_castSucc, Fin.val_succ] at this
      omega
    have hfilter : univ.filter (fun i : Fin g => i.val < r + 1) =
        insert i0 (univ.filter (fun i : Fin g => i.val < r)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self r
        · exact Nat.lt_succ_of_lt hlt
    have hnot : i0 ∉ univ.filter (fun i : Fin g => i.val < r) := by
      simp [hi0]
    rw [hsplit, chance_inter_private_eq i0.succ _ (chainHit k D r) (D i0).card
      (chainHit_update k D r i0.succ (by simp [hi0]))
      (fun ω _ => slice_hit_second (hk i0) (D i0) hne ω), ih (Nat.le_of_lt hrg), hfilter,
      prod_insert hnot, ZMod.card]

/-- **All gates of a chain, with the signature of the construction at each.** The chance is the
product of the gates' chances, as it is for gates with digests of their own. -/
theorem chance_chain_forced (k : Fin g → ZMod n) (hk : ∀ i, k i ≠ 0)
    (D : Fin g → Finset (ZMod n)) :
    chance (univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, ω ∈ hit (k i) (D i) i.castSucc i.succ)) = ∏ i, ((D i).card : ℚ) / n := by
  have h := chance_chainHit k hk D g le_rfl
  have h1 : chainHit k D g = univ.filter (fun ω : Fin (g + 1) → ZMod n =>
      ∀ i : Fin g, ω ∈ hit (k i) (D i) i.castSucc i.succ) := by
    ext ω
    simp only [chainHit, mem_filter, mem_univ, true_and]
    exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
  have h2 : univ.filter (fun i : Fin g => i.val < g) = univ := by
    ext i
    simp
  rw [← h1, h, h2]

/-! ### A party with one spend -/

/-- Two gates of a chain share no place when their numbers differ by two or more. -/
def FarApart (i j : Fin g) : Prop := j.val + 1 < i.val ∨ i.val + 1 < j.val

/-- **A party with one spend, at a chain.** The spend showed `g` openings. `S i a` is the set of
pairs of digests with which gate `i` passes with the opening `a`, by any signature. It lies in
the pairs of the signature of the construction, whose values are `D i a` with the scalar `k i a`,
together with a set `O i a` for every other signature. `p i` bounds the chance of the first at
gate `i`, `b i` the chance of the second. `far i` is a gate that shares no place with gate `i`.

The chance that some placement of the shown openings passes every gate is at most `g!` times the
product of the `p i`, and for every gate `g (g - 1)` times `b i (p (far i) + b (far i))`.

The second part is: gate `i` passes with another signature, and gate `far i` passes at all. The
two are independent, since they share no place. Nothing is asked of the gates in between. -/
theorem chain_party_le (k : Fin g → Fin g → ZMod n) (hk : ∀ i a, k i a ≠ 0)
    (S O : Fin g → Fin g → Finset (ZMod n × ZMod n)) (D : Fin g → Fin g → Finset (ZMod n))
    (hS : ∀ i a, S i a ⊆
      univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k i a ∈ D i a) ∪ O i a)
    (p b : Fin g → ℚ) (hp : ∀ i a, ((D i a).card : ℚ) / n ≤ p i)
    (hb : ∀ i a, chance (O i a) ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance ((univ : Finset (Equiv.Perm (Fin g))).biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ S i (π i))) ≤
      g.factorial * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  have hne : ∀ i : Fin g, i.castSucc ≠ i.succ := by
    intro i h
    have := congrArg Fin.val h
    simp only [Fin.coe_castSucc, Fin.val_succ] at this
    omega
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_trans (by positivity) (hp i i)
  have hb0 : ∀ i, 0 ≤ b i := fun i => le_trans (chance_nonneg _) (hb i i)
  -- the two parts
  let Fst : Equiv.Perm (Fin g) → Finset (Fin (g + 1) → ZMod n) := fun π =>
    univ.filter (fun ω => ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ)
  let Snd : Fin g → Fin g × Fin g → Finset (Fin (g + 1) → ZMod n) := fun i ac =>
    pairEvent i.castSucc i.succ (O i ac.1) ∩
      pairEvent (far i).castSucc (far i).succ (S (far i) ac.2)
  have hsub : ((univ : Finset (Equiv.Perm (Fin g))).biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ S i (π i))) ⊆
      (univ.biUnion Fst) ∪
        (univ : Finset (Fin g)).biUnion (fun i =>
          ((univ : Finset (Fin g)).offDiag).biUnion (Snd i)) := by
    intro ω hω
    simp only [mem_biUnion, mem_univ, true_and, mem_filter] at hω
    obtain ⟨π, hπ⟩ := hω
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    by_cases hall : ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ
    · exact Or.inl ⟨π, by simp only [Fst, mem_filter, mem_univ, true_and]; exact hall⟩
    · right
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      have hO : (ω i.castSucc, ω i.succ) ∈ O i (π i) := by
        rcases mem_union.mp (hS i (π i) (hπ i)) with h | h
        · exfalso
          apply hi
          simp only [mem_filter, mem_univ, true_and] at h
          simp only [hit, mem_filter, mem_univ, true_and]
          exact h
        · exact h
      have hneq : π i ≠ π (far i) := by
        intro h
        have h' : i = far i := π.injective h
        have hf := hfar i
        unfold FarApart at hf
        rw [← h'] at hf
        omega
      refine ⟨i, (π i, π (far i)), ?_, ?_⟩
      · simp only [mem_offDiag, mem_univ, true_and]
        exact hneq
      · simp only [Snd, mem_inter, pairEvent, mem_filter, mem_univ, true_and]
        exact ⟨hO, hπ (far i)⟩
  -- the first part
  have h1 : chance (univ.biUnion Fst) ≤ g.factorial * ∏ i, p i := by
    have hcard : ((univ : Finset (Equiv.Perm (Fin g))).card : ℚ) = g.factorial := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard]
    refine chance_biUnion_le_card_mul _ _ _ (fun π _ => ?_)
    have := chance_chain_forced (fun i => k i (π i)) (fun i => hk i (π i)) (fun i => D i (π i))
    simp only [Fst]
    rw [this]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => hp i (π i))
  -- the second part
  have hpass : ∀ j a, chance (S j a) ≤ p j + b j := by
    intro j a
    refine (chance_mono (hS j a)).trans ((chance_union_le _ _).trans ?_)
    have hforced : chance (univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k j a ∈ D j a)) =
        ((D j a).card : ℚ) / n := by
      rw [← chance_pairEvent (I := Fin (g + 1)) (hne j), pairEvent_forced,
        chance_hit (hk j a) (D j a) (hne j)]
    rw [hforced]
    exact add_le_add (hp j a) (hb j a)
  have h2 : ∀ i : Fin g, chance (((univ : Finset (Fin g)).offDiag).biUnion (Snd i)) ≤
      ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) := by
    intro i
    have hcard : ((univ : Finset (Fin g)).offDiag.card : ℚ) = ((g * (g - 1) : ℕ) : ℚ) := by
      rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
    rw [← hcard]
    refine chance_biUnion_le_card_mul _ _ _ (fun ac _ => ?_)
    have hf := hfar i
    unfold FarApart at hf
    have hx : ∀ ω v, Function.update ω i.castSucc v ∈
        pairEvent (far i).castSucc (far i).succ (S (far i) ac.2) ↔
        ω ∈ pairEvent (far i).castSucc (far i).succ (S (far i) ac.2) := by
      intro ω v
      refine pairEvent_update ?_ ?_ _ ω v
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castSucc] at this
        omega
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castSucc, Fin.val_succ] at this
        omega
    have hy : ∀ ω v, Function.update ω i.succ v ∈
        pairEvent (far i).castSucc (far i).succ (S (far i) ac.2) ↔
        ω ∈ pairEvent (far i).castSucc (far i).succ (S (far i) ac.2) := by
      intro ω v
      refine pairEvent_update ?_ ?_ _ ω v
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castSucc, Fin.val_succ] at this
        omega
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.val_succ] at this
        omega
    simp only [Snd]
    rw [chance_pairEvent_inter (hne i) _ _ hx hy, chance_pairEvent (hne (far i))]
    exact mul_le_mul (hb i ac.1) (hpass (far i) ac.2) (chance_nonneg _) (hb0 i)
  calc chance _ ≤ chance ((univ.biUnion Fst) ∪
        (univ : Finset (Fin g)).biUnion (fun i =>
          ((univ : Finset (Fin g)).offDiag).biUnion (Snd i))) := chance_mono hsub
    _ ≤ chance (univ.biUnion Fst) + chance ((univ : Finset (Fin g)).biUnion (fun i =>
          ((univ : Finset (Fin g)).offDiag).biUnion (Snd i))) := chance_union_le _ _
    _ ≤ g.factorial * ∏ i, p i +
          ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) :=
        add_le_add h1 ((chance_biUnion_le _ _).trans (sum_le_sum (fun i _ => h2 i)))

end chain

/-! ### The owner along a chain -/

section owner

variable {n : ℕ} [Fact n.Prime] {g : ℕ}

/-- The outcomes for which the `T` of the construction has exactly each gate's length along a
chain, when gate `i` uses the opening with the second number `σ i`. All openings have the scalar
`k`. -/
noncomputable def chainWay (k : ZMod n) (L L' : Fin g → ℕ) (σ : Fin g → ZMod n) :
    Finset (Fin (g + 1) → ZMod n) :=
  univ.filter (fun ω => ∀ i : Fin g, ω ∈ hit k (exactDiffs (L i) (L' i) (σ i)) i.castSucc i.succ)

/-- One way along a chain has the product of the gates' chances, as with digests of its own for
every gate. -/
theorem chance_chainWay {k : ZMod n} (hk : k ≠ 0) (L L' : Fin g → ℕ) (hL : ∀ i, L' i ≤ L i)
    (σ : Fin g → ZMod n) (hrange : ∀ i, InRange (L i) (σ i)) :
    chance (chainWay k L L' σ) = ∏ i, ((4 * L i - 4 * L' i : ℕ) : ℚ) / n := by
  unfold chainWay
  rw [chance_chain_forced (fun _ => k) (fun _ => hk) (fun i => exactDiffs (L i) (L' i) (σ i))]
  exact prod_congr rfl (fun i _ => by rw [card_exactDiffs (hL i) (hrange i)])

/-- The event that some choice of a different opening of `S` for every gate of a chain passes. -/
noncomputable def chainPoolPass (k : ZMod n) (S : Finset (ZMod n)) (L L' : Fin g → ℕ) :
    Finset (Fin (g + 1) → ZMod n) :=
  (univ : Finset (Fin g ↪ {s // s ∈ S})).biUnion fun σ => chainWay k L L' (fun i => (σ i).1)

/-- **The owner at a chain with one scalar: the count is exact.** As `pool_owner_exact`, with
the digests at the `g + 1` places of a chain where that theorem has two places for every gate.
The number of ways times the product of the gates' chances. -/
theorem chain_owner_exact {k : ZMod n} (hk : k ≠ 0) (S : Finset (ZMod n)) (L L' : Fin g → ℕ)
    (hL : ∀ i, L' i ≤ L i) (hrange : ∀ i, ∀ s ∈ S, InRange (L i) s)
    (hapart : ∀ i, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Apart (L i) a b) :
    chance (chainPoolPass k S L L') =
      (S.card.descFactorial g : ℕ) * ∏ i, ((4 * L i - 4 * L' i : ℕ) : ℚ) / n := by
  unfold chainPoolPass
  rw [chance_biUnion_disjoint]
  · rw [sum_congr rfl (fun σ _ => chance_chainWay hk L L' hL _ (fun i => hrange i _ (σ i).2)),
      sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      nsmul_eq_mul]
  · intro σ _ σ' _ hne
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ σ' i := by
      by_contra hcon
      push_neg at hcon
      exact hne (DFunLike.ext _ _ hcon)
    rw [disjoint_left]
    intro ω h1 h2
    simp only [chainWay, mem_filter, mem_univ, true_and] at h1 h2
    exact hi (Subtype.ext (exact_unique (L' := L' i) (hrange i _ (σ i).2) (hrange i _ (σ' i).2)
      (fun hab => hapart i _ (σ i).2 _ (σ' i).2 hab) (h1 i) (h2 i)))

/-- **Two banks along a chain, the upper bound.** As `banked_owner_le`. -/
theorem chain_banked_owner_le {k : ZMod n} (hk : k ≠ 0) (SA SB : Finset (ZMod n))
    (L L' : Fin g → ℕ) (hL : ∀ i, L' i ≤ L i)
    (hrA : ∀ i, ∀ s ∈ SA, InRange (L i) s)
    (haA : ∀ i, ∀ a ∈ SA, ∀ b ∈ SA, a ≠ b → Apart (L i) a b)
    (hrB : ∀ i, ∀ s ∈ SB, InRange (L i) s)
    (haB : ∀ i, ∀ a ∈ SB, ∀ b ∈ SB, a ≠ b → Apart (L i) a b) :
    chance (chainPoolPass k SA L L' ∪ chainPoolPass k SB L L') ≤
      ((SA.card.descFactorial g + SB.card.descFactorial g : ℕ) : ℚ) *
        ∏ i, ((4 * L i - 4 * L' i : ℕ) : ℚ) / n := by
  refine (chance_union_le _ _).trans (le_of_eq ?_)
  rw [chain_owner_exact hk SA L L' hL hrA haA, chain_owner_exact hk SB L L' hL hrB haB]
  push_cast
  ring

/-- **Two banks along a chain, the lower bound.** As `banked_owner_ge`: `T` holds gates at whose
limit the openings of both banks together are apart. -/
theorem chain_banked_owner_ge {k : ZMod n} (hk : k ≠ 0) (SA SB : Finset (ZMod n))
    (L L' : Fin g → ℕ) (hL : ∀ i, L' i ≤ L i)
    (hrA : ∀ i, ∀ s ∈ SA, InRange (L i) s)
    (haA : ∀ i, ∀ a ∈ SA, ∀ b ∈ SA, a ≠ b → Apart (L i) a b)
    (hrB : ∀ i, ∀ s ∈ SB, InRange (L i) s)
    (haB : ∀ i, ∀ a ∈ SB, ∀ b ∈ SB, a ≠ b → Apart (L i) a b)
    (T : Finset (Fin g))
    (haT : ∀ i ∈ T, ∀ a ∈ SA, ∀ b ∈ SB, a ≠ b → Apart (L i) a b) :
    ((SA.card.descFactorial g + SB.card.descFactorial g : ℕ) : ℚ) *
        (∏ i, ((4 * L i - 4 * L' i : ℕ) : ℚ) / n) -
      ((univ.filter fun σ : Fin g ↪ {s // s ∈ SA} => ∀ i ∈ T, (σ i).1 ∈ SB).card : ℚ) *
        (∏ i, ((4 * L i - 4 * L' i : ℕ) : ℚ) / n) ≤
      chance (chainPoolPass k SA L L' ∪ chainPoolPass k SB L L') := by
  set P : ℚ := ∏ i, ((4 * L i - 4 * L' i : ℕ) : ℚ) / n with hP
  have hsub : chainPoolPass k SA L L' ∩ chainPoolPass k SB L L' ⊆
      (univ.filter fun σ : Fin g ↪ {s // s ∈ SA} => ∀ i ∈ T, (σ i).1 ∈ SB).biUnion fun σ =>
        chainWay k L L' (fun i => (σ i).1) := by
    intro ω hω
    rw [mem_inter] at hω
    unfold chainPoolPass at hω
    obtain ⟨σ, -, h1⟩ := mem_biUnion.mp hω.1
    obtain ⟨τ, -, h2⟩ := mem_biUnion.mp hω.2
    refine mem_biUnion.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, h1⟩
    simp only [chainWay, mem_filter, mem_univ, true_and] at h1 h2
    have e := exact_unique (hrA i _ (σ i).2) (hrB i _ (τ i).2)
      (haT i hi _ (σ i).2 _ (τ i).2) (h1 i) (h2 i)
    rw [e]
    exact (τ i).2
  have hinter : chance (chainPoolPass k SA L L' ∩ chainPoolPass k SB L L') ≤
      ((univ.filter fun σ : Fin g ↪ {s // s ∈ SA} => ∀ i ∈ T, (σ i).1 ∈ SB).card : ℚ) * P :=
    (chance_mono hsub).trans (chance_biUnion_le_card_mul _ _ P (fun σ _ =>
      (chance_chainWay hk L L' hL _ (fun i => hrA i _ (σ i).2)).le))
  rw [chance_union_eq, chain_owner_exact hk SA L L' hL hrA haA,
    chain_owner_exact hk SB L L' hL hrB haB]
  push_cast
  linarith

end owner

/-! ### The gates of the lock -/

section gates

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty] {g : ℕ}

/-- The part of a gate's upper bound that is not the signature of the construction: every other
signature of the opening's type, and every signature of another type. -/
noncomputable def GateSetup.others (G : GateSetup fn) (Ty : Type*) [Fintype Ty] : ℚ :=
  (4 * ∑ w ∈ G.W.filter (fun w => w.1 ≠ G.r0), lam fn w.1 ^ 2 * wt G.r0 w.1 : ℕ) / (n : ℚ) ^ 2
    + (Fintype.card Ty - 1 : ℕ) * ((4 * ∑ w ∈ G.W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2)

/-- A gate's upper bound is the chance of the signature of the construction and the rest. -/
theorem GateSetup.upper_eq (G : GateSetup fn) :
    G.upper Ty = (4 * G.L : ℚ) / n + G.others Ty := by
  unfold GateSetup.upper GateSetup.others
  ring

/-- The pairs of digests of the opening's type with which a gate passes by a signature that is
not the one of the construction: another signature of the opening's type, or a signature of
another type, whose digests are `oth`. -/
noncomputable def otherGiven (fn : ZMod n → ZMod n) (r0 s0 k : ZMod n)
    (W : Finset (ZMod n × ZMod n)) (h : Ty) (oth : Digests n Ty) : Finset (ZMod n × ZMod n) :=
  otherPairs fn r0 s0 k W ∪
    (univ.erase h).biUnion (fun τ => univ.filter (fun p : ZMod n × ZMod n =>
      GatePassOther fn r0 s0 W p.1 p.2 (oth τ).1 (oth τ).2))

/-- The chance of `otherGiven`, whatever the digests of the other types are. -/
theorem chance_otherGiven_le (G : GateSetup fn) (h : Ty) (oth : Digests n Ty) {s0 : ZMod n}
    (hs0 : s0 ∈ G.table) :
    chance (otherGiven fn G.r0 s0 G.k G.W h oth) ≤ G.others Ty := by
  have hs0' : s0 ≠ 0 := by
    haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
    exact (G.range s0 hs0).ne_zero
  unfold otherGiven GateSetup.others
  refine (chance_union_le _ _).trans (add_le_add (chance_otherPairs_le fn G.r0_ne s0 G.k G.W) ?_)
  refine (chance_biUnion_le_card_mul _ _ ((4 * ∑ w ∈ G.W, lam fn w.1 ^ 2 : ℕ) / (n : ℚ) ^ 2)
    (fun τ _ => ?_)).trans (le_of_eq ?_)
  · rw [chance_pairs]
    gcongr
    exact_mod_cast card_otherType_fixed_X'Y'_le G.k_ne G.r0_ne hs0' G.pair G.W (oth τ).1 (oth τ).2
  · rw [card_erase_of_mem (mem_univ h), card_univ]

/-- **A party with one spend, at a chain of gates.** `G i a` is gate `i` with the shown opening
`a`: its scalar and first number, its second number `s0 a` in the table, and the gate's limit.
`p i` bounds `4 L / n` for gate `i`, and `b i` the rest of the gate's upper bound. `far i` is a
gate that shares no place with gate `i`. The digests of the opening's type at the `g + 1` places
are a uniform draw. The digests of the other types are given, for every gate: old, chosen,
anything. -/
theorem chain_party_gates (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table) (oth : Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance ((univ : Finset (Equiv.Perm (Fin g))).biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      g.factorial * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  refine chain_party_le (fun i a => (G i a).k) (fun i a => (G i a).k_ne)
    (fun i a => passGiven fn (G i a).r0 (s0 a) (G i a).W h (oth i))
    (fun i a => otherGiven fn (G i a).r0 (s0 a) (G i a).k (G i a).W h (oth i))
    (fun i a => passAll (G i a).L (s0 a)) (fun i a => ?_) p b (fun i a => ?_) (fun i a => ?_)
    far hfar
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

/-- **The same for `q` tries.** Each try has new digests of the opening's type at the `g + 1`
places. The digests of the other types of a try may depend on every other try. -/
theorem chain_party_tries (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0)
    (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π : Equiv.Perm (Fin g), ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (g.factorial * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i)))) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have key := chance_tries_le (Ω := Fin q → Fin (g + 1) → ZMod n) (univ : Finset (Fin q))
    (fun j => Equiv.funSplitAt j (Fin (g + 1) → ZMod n))
    (fun j rest => (univ : Finset (Equiv.Perm (Fin g))).biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
          passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j rest i)))
    (g.factorial * ∏ i, p i + ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))))
    (fun j _ rest => chain_party_gates G h h2 s0 hs0 (oth j rest) p b hp hb far hfar)
  rw [card_univ, Fintype.card_fin] at key
  refine le_trans (chance_mono (fun ω hω => ?_)) key
  simp only [mem_filter, mem_univ, true_and] at hω
  obtain ⟨j, π, hj⟩ := hω
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨j, π, by simpa [Equiv.funSplitAt, Equiv.piSplitAt] using hj⟩

end gates

end Gate
