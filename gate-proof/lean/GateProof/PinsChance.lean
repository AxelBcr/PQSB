/-
Claim 4 of the lock with pins: the chance for a party with one spend, with the count of claim 3 in
the place of `g!`.

`chain_party_le` of `Chain.lean` bounds the chance that some placement of the `g` shown openings
passes every gate of a chain by `g!` times the product of the forced chances, plus a second part.
Its union runs over every permutation. With pins only the admitted assignments are accepted
(`pin_party`, `PinsCases.lean`), so the union runs over those alone.

* `chain_party_le_admitted`: the same bound for the union over any set `S` of assignments, each one
  to one, with `S.card` in the place of `g!`. **The second part holds as it stands**: it is a sum over
  the gates and over ordered pairs of different openings, and does not count the assignments. The
  proof is `chain_party_le`'s with `S` for the set of all permutations; that theorem is unchanged.
* `chain_party_gates_admitted`, `chain_party_tries_admitted`: the same for the gates of the lock and
  for `q` tries, as `chain_party_gates` and `chain_party_tries`.
* `ofOrder`, `admittedSet`, `admittedSet_card_le`: the assignments of claim 3 as maps, at most
  `arrangements` of them; `chain_party_pins`: the bound with `arrangements` in the place of `g!`.
-/
import GateProof.Chain
import GateProof.PinsCount
import GateProof.Width

namespace Gate

open Finset
open scoped Classical

/-! ### Lengths of 55 and 56 bytes -/

/-- **The statements on lengths cover 55 and 56 bytes.** `Width.lean` asks `8 + w ≤ cap` of a gate
and `9 + w ≤ cap` of one with an exact length; with a first number of 21 bytes that is 30 bytes or
more. Level 88 has its first gate at 55 bytes, level 80 at 56. No case had to be added. -/
theorem width_covers_55 : 9 + 21 ≤ 55 ∧ lenBoundW 21 55 = 2 ^ 215 - 1 ∧
    lenBoundW 21 56 = 2 ^ 223 - 1 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [lenBoundW]

section chain

variable {n : ℕ} [Fact n.Prime] {g : ℕ}

/-- **The chain bound over a set of assignments.** As `chain_party_le`, with the union over the
assignments `S`, each one to one, and `S.card` in the place of `g!`. The second part is unchanged. -/
theorem chain_party_le_admitted (S : Finset (Fin g → Fin g)) (hinj : ∀ π ∈ S, Function.Injective π)
    (k : Fin g → Fin g → ZMod n) (hk : ∀ i a, k i a ≠ 0)
    (Sg O : Fin g → Fin g → Finset (ZMod n × ZMod n)) (D : Fin g → Fin g → Finset (ZMod n))
    (hS : ∀ i a, Sg i a ⊆
      univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k i a ∈ D i a) ∪ O i a)
    (p b : Fin g → ℚ) (hp : ∀ i a, ((D i a).card : ℚ) / n ≤ p i)
    (hb : ∀ i a, chance (O i a) ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance (S.biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ≤
      S.card * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) := by
  have hne : ∀ i : Fin g, i.castSucc ≠ i.succ := by
    intro i h
    have := congrArg Fin.val h
    simp only [Fin.coe_castSucc, Fin.val_succ] at this
    omega
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_trans (by positivity) (hp i i)
  have hb0 : ∀ i, 0 ≤ b i := fun i => le_trans (chance_nonneg _) (hb i i)
  let Fst : (Fin g → Fin g) → Finset (Fin (g + 1) → ZMod n) := fun π =>
    univ.filter (fun ω => ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ)
  let Snd : Fin g → Fin g × Fin g → Finset (Fin (g + 1) → ZMod n) := fun i ac =>
    pairEvent i.castSucc i.succ (O i ac.1) ∩
      pairEvent (far i).castSucc (far i).succ (Sg (far i) ac.2)
  have hsub : (S.biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ⊆
      (S.biUnion Fst) ∪
        (univ : Finset (Fin g)).biUnion (fun i =>
          ((univ : Finset (Fin g)).offDiag).biUnion (Snd i)) := by
    intro ω hω
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hω
    obtain ⟨π, hπS, hπ⟩ := hω
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    by_cases hall : ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ
    · exact Or.inl ⟨π, hπS, by simp only [Fst, mem_filter, mem_univ, true_and]; exact hall⟩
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
        have h' : i = far i := hinj π hπS h
        have hf := hfar i
        unfold FarApart at hf
        rw [← h'] at hf
        omega
      refine ⟨i, (π i, π (far i)), ?_, ?_⟩
      · simp only [mem_offDiag, mem_univ, true_and]
        exact hneq
      · simp only [Snd, mem_inter, pairEvent, mem_filter, mem_univ, true_and]
        exact ⟨hO, hπ (far i)⟩
  have h1 : chance (S.biUnion Fst) ≤ S.card * ∏ i, p i := by
    refine chance_biUnion_le_card_mul _ _ _ (fun π _ => ?_)
    have := chance_chain_forced (fun i => k i (π i)) (fun i => hk i (π i)) (fun i => D i (π i))
    simp only [Fst]
    rw [this]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => hp i (π i))
  have hpass : ∀ j a, chance (Sg j a) ≤ p j + b j := by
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
        pairEvent (far i).castSucc (far i).succ (Sg (far i) ac.2) ↔
        ω ∈ pairEvent (far i).castSucc (far i).succ (Sg (far i) ac.2) := by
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
        pairEvent (far i).castSucc (far i).succ (Sg (far i) ac.2) ↔
        ω ∈ pairEvent (far i).castSucc (far i).succ (Sg (far i) ac.2) := by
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
  calc chance _ ≤ chance ((S.biUnion Fst) ∪
        (univ : Finset (Fin g)).biUnion (fun i =>
          ((univ : Finset (Fin g)).offDiag).biUnion (Snd i))) := chance_mono hsub
    _ ≤ chance (S.biUnion Fst) + chance ((univ : Finset (Fin g)).biUnion (fun i =>
          ((univ : Finset (Fin g)).offDiag).biUnion (Snd i))) := chance_union_le _ _
    _ ≤ S.card * ∏ i, p i +
          ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) :=
        add_le_add h1 ((chance_biUnion_le _ _).trans (sum_le_sum (fun i _ => h2 i)))

end chain

/-! ### A second part with several gates apart

`chain_party_le_admitted` pairs a gate `i` that passes by another signature with one gate that
shares no place with it. When the strict gates sit next to each other, or there is one strict gate,
that other gate can be loose, and the second part grows past the first: with the pins of level 88
it is about `2^-83`. Pairing gate `i` with several gates, each sharing no place with `i` nor with
the others, multiplies their chances, since events on disjoint places of a uniform draw are
independent. -/

section far

variable {n : ℕ} [Fact n.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- The outcomes in every pair event of a list. -/
noncomputable def pairsEvent : List (I × I × Finset (ZMod n × ZMod n)) → Finset (I → ZMod n)
  | [] => univ
  | e :: l => pairEvent e.1 e.2.1 e.2.2 ∩ pairsEvent l

theorem pairsEvent_update (l : List (I × I × Finset (ZMod n × ZMod n))) (z : I)
    (hz : ∀ e ∈ l, z ≠ e.1 ∧ z ≠ e.2.1) (ω : I → ZMod n) (v : ZMod n) :
    Function.update ω z v ∈ pairsEvent l ↔ ω ∈ pairsEvent l := by
  induction l with
  | nil => simp [pairsEvent]
  | cons e l ih =>
    simp only [pairsEvent, mem_inter]
    rw [pairEvent_update (hz e List.mem_cons_self).1 (hz e List.mem_cons_self).2,
      ih (fun e' he' => hz e' (List.mem_cons_of_mem _ he'))]

/-- **Pair events on disjoint places multiply.** -/
theorem chance_pairsEvent : ∀ (l : List (I × I × Finset (ZMod n × ZMod n))),
    (∀ e ∈ l, e.1 ≠ e.2.1) →
    l.Pairwise (fun e e' => e.1 ≠ e'.1 ∧ e.1 ≠ e'.2.1 ∧ e.2.1 ≠ e'.1 ∧ e.2.1 ≠ e'.2.1) →
    chance (pairsEvent l) = (l.map fun e => chance e.2.2).prod
  | [], _, _ => by
    have : (Fintype.card (I → ZMod n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [pairsEvent, chance]
  | e :: l, hne, hpw => by
    simp only [List.pairwise_cons] at hpw
    simp only [pairsEvent, List.map_cons, List.prod_cons]
    rw [chance_pairEvent_inter (hne e List.mem_cons_self) _ _
      (pairsEvent_update l e.1 (fun e' he' => ⟨(hpw.1 e' he').1, (hpw.1 e' he').2.1⟩))
      (pairsEvent_update l e.2.1 (fun e' he' => ⟨(hpw.1 e' he').2.2.1, (hpw.1 e' he').2.2.2⟩)),
      chance_pairsEvent l (fun e' he' => hne e' (List.mem_cons_of_mem _ he')) hpw.2]

end far

section chainfar

variable {n : ℕ} [Fact n.Prime] {g : ℕ}

theorem farApart_places {i j : Fin g} (h : FarApart i j) :
    i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧ i.succ ≠ j.castSucc ∧ i.succ ≠ j.succ := by
  unfold FarApart at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> have := congrArg Fin.val e <;>
    simp only [Fin.coe_castSucc, Fin.val_succ] at this <;> omega

/-- The gates of the second part for gate `i`: `i` itself, then its far gates `F i`. -/
def farGates (i : Fin g) {m : ℕ} (F : Fin m → Fin g) : Fin (m + 1) → Fin g := Fin.cons i F

theorem farGates_injective (i : Fin g) {m : ℕ} (F : Fin m → Fin g) (hF : ∀ t, FarApart i (F t))
    (hFF : ∀ t u, t ≠ u → FarApart (F t) (F u)) : Function.Injective (farGates i F) := by
  have hne : ∀ {a b : Fin g}, FarApart a b → a ≠ b := by
    intro a b h e; subst e; unfold FarApart at h; omega
  intro t u htu
  cases t using Fin.cases with
  | zero =>
    cases u using Fin.cases with
    | zero => rfl
    | succ u => exact absurd htu (by simp [farGates]; exact hne (hF u))
  | succ t =>
    cases u using Fin.cases with
    | zero => exact absurd htu.symm (by simp [farGates]; exact hne (hF t))
    | succ u =>
      simp only [farGates, Fin.cons_succ] at htu
      by_contra h
      exact hne (hFF t u (fun e => h (by rw [e]))) htu

/-- **The chain bound with several gates apart.** As `chain_party_le_admitted`, with the second
part for gate `i` taken over its `m i` far gates `F i`, each sharing no place with `i` nor with
another of them: `g (g - 1) .. (g - m i)` placements of different openings, times `b i` and the
whole chances of the far gates. -/
theorem chain_party_le_far (S : Finset (Fin g → Fin g)) (hinj : ∀ π ∈ S, Function.Injective π)
    (k : Fin g → Fin g → ZMod n) (hk : ∀ i a, k i a ≠ 0)
    (Sg O : Fin g → Fin g → Finset (ZMod n × ZMod n)) (D : Fin g → Fin g → Finset (ZMod n))
    (hS : ∀ i a, Sg i a ⊆
      univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k i a ∈ D i a) ∪ O i a)
    (p b : Fin g → ℚ) (hp : ∀ i a, ((D i a).card : ℚ) / n ≤ p i)
    (hb : ∀ i a, chance (O i a) ≤ b i)
    (m : Fin g → ℕ) (F : (i : Fin g) → Fin (m i) → Fin g) (hF : ∀ i t, FarApart i (F i t))
    (hFF : ∀ i t u, t ≠ u → FarApart (F i t) (F i u)) :
    chance (S.biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ≤
      S.card * ∏ i, p i +
        ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t))) := by
  have hne : ∀ i : Fin g, i.castSucc ≠ i.succ := by
    intro i h
    have := congrArg Fin.val h
    simp only [Fin.coe_castSucc, Fin.val_succ] at this
    omega
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_trans (by positivity) (hp i i)
  have hb0 : ∀ i, 0 ≤ b i := fun i => le_trans (chance_nonneg _) (hb i i)
  let Fst : (Fin g → Fin g) → Finset (Fin (g + 1) → ZMod n) := fun π =>
    univ.filter (fun ω => ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ)
  -- the second part: gate i by another signature with opening e 0, its far gate t with opening e (t + 1)
  let lst : (i : Fin g) → (Fin (m i + 1) ↪ Fin g) → List (Fin (g + 1) × Fin (g + 1) × Finset (ZMod n × ZMod n)) :=
    fun i e => (i.castSucc, i.succ, O i (e 0)) ::
      (List.finRange (m i)).map fun t => ((F i t).castSucc, (F i t).succ, Sg (F i t) (e t.succ))
  let Snd : (i : Fin g) → (Fin (m i + 1) ↪ Fin g) → Finset (Fin (g + 1) → ZMod n) :=
    fun i e => pairsEvent (lst i e)
  have hsub : (S.biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈ Sg i (π i))) ⊆
      (S.biUnion Fst) ∪ (univ : Finset (Fin g)).biUnion (fun i => (univ : Finset (Fin (m i + 1) ↪ Fin g)).biUnion (Snd i)) := by
    intro ω hω
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hω
    obtain ⟨π, hπS, hπ⟩ := hω
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    by_cases hall : ∀ i : Fin g, ω ∈ hit (k i (π i)) (D i (π i)) i.castSucc i.succ
    · exact Or.inl ⟨π, hπS, by simp only [Fst, mem_filter, mem_univ, true_and]; exact hall⟩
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
      let e : Fin (m i + 1) ↪ Fin g :=
        ⟨fun t => π (farGates i (F i) t),
          (hinj π hπS).comp (farGates_injective i (F i) (hF i) (hFF i))⟩
      refine ⟨i, e, ?_⟩
      simp only [Snd, lst, pairsEvent, mem_inter]
      refine ⟨by simp only [pairEvent, mem_filter, mem_univ, true_and]; exact hO, ?_⟩
      clear hi hO
      have : ∀ (l : List (Fin (m i))), ω ∈ pairsEvent (l.map fun t =>
          ((F i t).castSucc, (F i t).succ, Sg (F i t) (e t.succ))) := by
        intro l
        induction l with
        | nil => simp [pairsEvent]
        | cons t l ih =>
          simp only [List.map_cons, pairsEvent, mem_inter, ih, and_true]
          simp only [pairEvent, mem_filter, mem_univ, true_and]
          exact hπ (F i t)
      exact this _
  have h1 : chance (S.biUnion Fst) ≤ S.card * ∏ i, p i := by
    refine chance_biUnion_le_card_mul _ _ _ (fun π _ => ?_)
    have := chance_chain_forced (fun i => k i (π i)) (fun i => hk i (π i)) (fun i => D i (π i))
    simp only [Fst]
    rw [this]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => hp i (π i))
  have hpass : ∀ j a, chance (Sg j a) ≤ p j + b j := by
    intro j a
    refine (chance_mono (hS j a)).trans ((chance_union_le _ _).trans ?_)
    have hforced : chance (univ.filter (fun q : ZMod n × ZMod n => (q.2 - q.1) / k j a ∈ D j a)) =
        ((D j a).card : ℚ) / n := by
      rw [← chance_pairEvent (I := Fin (g + 1)) (hne j), pairEvent_forced,
        chance_hit (hk j a) (D j a) (hne j)]
    rw [hforced]
    exact add_le_add (hp j a) (hb j a)
  have h2 : ∀ i : Fin g, chance ((univ : Finset (Fin (m i + 1) ↪ Fin g)).biUnion (Snd i)) ≤
      ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t))) := by
    intro i
    have hcard : ((univ : Finset (Fin (m i + 1) ↪ Fin g)).card : ℚ) =
        ((g.descFactorial (m i + 1) : ℕ) : ℚ) := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [← hcard]
    refine chance_biUnion_le_card_mul _ _ _ (fun e _ => ?_)
    have hdist : ∀ x ∈ lst i e, x.1 ≠ x.2.1 := by
      intro x hx
      simp only [lst, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with rfl | ⟨t, rfl⟩
      · exact hne i
      · exact hne (F i t)
    have hpw : (lst i e).Pairwise
        (fun x x' => x.1 ≠ x'.1 ∧ x.1 ≠ x'.2.1 ∧ x.2.1 ≠ x'.1 ∧ x.2.1 ≠ x'.2.1) := by
      simp only [lst, List.pairwise_cons, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
      refine ⟨fun t => farApart_places (hF i t), ?_⟩
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (m i))
      intro t u _ _ htu
      exact farApart_places (hFF i t u htu)
    simp only [Snd]
    rw [chance_pairsEvent _ hdist hpw]
    simp only [lst, List.map_cons, List.prod_cons, List.map_map]
    refine mul_le_mul (hb i _) ?_ (List.prod_nonneg (fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨t, -, rfl⟩ := hx; exact chance_nonneg _)) (hb0 i)
    rw [← Fin.prod_univ_def]
    exact Finset.prod_le_prod (fun t _ => chance_nonneg _) (fun t _ => hpass _ _)
  calc chance _ ≤ chance ((S.biUnion Fst) ∪ (univ : Finset (Fin g)).biUnion
        (fun i => (univ : Finset (Fin (m i + 1) ↪ Fin g)).biUnion (Snd i))) := chance_mono hsub
    _ ≤ chance (S.biUnion Fst) + chance ((univ : Finset (Fin g)).biUnion
          (fun i => (univ : Finset (Fin (m i + 1) ↪ Fin g)).biUnion (Snd i))) := chance_union_le _ _
    _ ≤ S.card * ∏ i, p i +
          ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t))) :=
        add_le_add h1 ((chance_biUnion_le _ _).trans (sum_le_sum (fun i _ => h2 i)))

end chainfar

section gatesfar

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty] {g : ℕ}

/-- **The gates of the lock, over the admitted assignments, with several gates apart.** -/
theorem chain_party_gates_far (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π) (G : Fin g → Fin g → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table)
    (oth : Fin g → Digests n Ty) (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (m : Fin g → ℕ) (F : (i : Fin g) → Fin (m i) → Fin g) (hF : ∀ i t, FarApart i (F i t))
    (hFF : ∀ i t u, t ≠ u → FarApart (F i t) (F i u)) :
    chance (S.biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      S.card * ∏ i, p i +
        ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t))) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  refine chain_party_le_far S hinj (fun i a => (G i a).k) (fun i a => (G i a).k_ne)
    (fun i a => passGiven fn (G i a).r0 (s0 a) (G i a).W h (oth i))
    (fun i a => otherGiven fn (G i a).r0 (s0 a) (G i a).k (G i a).W h (oth i))
    (fun i a => passAll (G i a).L (s0 a)) (fun i a => ?_) p b (fun i a => ?_) (fun i a => ?_)
    m F hF hFF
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

/-- **The same for `q` tries.** -/
theorem chain_party_tries_far (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π) (G : Fin g → Fin g → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (m : Fin g → ℕ) (F : (i : Fin g) → Fin (m i) → Fin g) (hF : ∀ i t, FarApart i (F i t))
    (hFF : ∀ i t u, t ≠ u → FarApart (F i t) (F i u)) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π ∈ S, ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (S.card * ∏ i, p i +
        ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t)))) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have key := chance_tries_le (Ω := Fin q → Fin (g + 1) → ZMod n) (univ : Finset (Fin q))
    (fun j => Equiv.funSplitAt j (Fin (g + 1) → ZMod n))
    (fun j rest => S.biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
          passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j rest i)))
    (S.card * ∏ i, p i +
      ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t))))
    (fun j _ rest => chain_party_gates_far S hinj G h h2 s0 hs0 (oth j rest) p b hp hb m F hF hFF)
  rw [card_univ, Fintype.card_fin] at key
  refine le_trans (chance_mono (fun ω hω => ?_)) key
  simp only [mem_filter, mem_univ, true_and] at hω
  obtain ⟨j, π, hπ, hj⟩ := hω
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨j, π, hπ, by simpa [Equiv.funSplitAt, Equiv.piSplitAt] using hj⟩

end gatesfar

section gates

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty] {g : ℕ}

/-- **The gates of the lock, over the admitted assignments.** `chain_party_gates` with the union
over `S` and `S.card` in the place of `g!`. -/
theorem chain_party_gates_admitted (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π) (G : Fin g → Fin g → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table)
    (oth : Fin g → Digests n Ty) (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance (S.biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      S.card * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  refine chain_party_le_admitted S hinj (fun i a => (G i a).k) (fun i a => (G i a).k_ne)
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

/-- **The same for `q` tries**, as `chain_party_tries`: `q` times the bound. -/
theorem chain_party_tries_admitted (S : Finset (Fin g → Fin g))
    (hinj : ∀ π ∈ S, Function.Injective π) (G : Fin g → Fin g → GateSetup fn) (h : Ty)
    (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n) (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π ∈ S, ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (S.card * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i)))) := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have key := chance_tries_le (Ω := Fin q → Fin (g + 1) → ZMod n) (univ : Finset (Fin q))
    (fun j => Equiv.funSplitAt j (Fin (g + 1) → ZMod n))
    (fun j rest => S.biUnion fun π =>
      univ.filter (fun ω : Fin (g + 1) → ZMod n =>
        ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
          passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j rest i)))
    (S.card * ∏ i, p i + ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))))
    (fun j _ rest => chain_party_gates_admitted S hinj G h h2 s0 hs0 (oth j rest) p b hp hb far hfar)
  rw [card_univ, Fintype.card_fin] at key
  refine le_trans (chance_mono (fun ω hω => ?_)) key
  simp only [mem_filter, mem_univ, true_and] at hω
  obtain ⟨j, π, hπ, hj⟩ := hω
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨j, π, hπ, by simpa [Equiv.funSplitAt, Equiv.piSplitAt] using hj⟩

end gates

/-! ### The admitted assignments of claim 3 as maps -/

section admitted

variable {α : Type*} [DecidableEq α] {g : ℕ}

/-- An order of the positions as a map: position `i` gets `σ[i]`. -/
def ofOrder (σ : List (Fin g)) : Fin g → Fin g := fun i => σ.getD i i

theorem ofOrder_injective (σ : List (Fin g)) (hσ : σ ∈ orders (List.finRange g)) :
    Function.Injective (ofOrder σ) := by
  have hp := orders_perm _ σ hσ
  have hnd : σ.Nodup := hp.nodup_iff.mpr (List.nodup_finRange g)
  have hl : σ.length = g := by rw [hp.length_eq, List.length_finRange]
  intro i j h
  simp only [ofOrder] at h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- **The admitted assignments, as maps:** the orders of the `g` openings that the walk of claim 3
takes, the entries of the openings `G`, the tags' entries `T`, the pool `pool` in the order of the
stack. -/
noncomputable def admittedSet (k : ℕ) (T : List α) (G : Fin g → α) (pool : List α) :
    Finset (Fin g → Fin g) :=
  (((orders (List.finRange g)).filter (pwalk k T G 0 pool)).toFinset).image ofOrder

theorem admittedSet_injective (k : ℕ) (T : List α) (G : Fin g → α) (pool : List α) :
    ∀ π ∈ admittedSet k T G pool, Function.Injective π := by
  intro π hπ
  simp only [admittedSet, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hπ
  obtain ⟨σ, ⟨hσ, -⟩, rfl⟩ := hπ
  exact ofOrder_injective σ hσ

/-- There are at most `arrangements` admitted assignments. -/
theorem admittedSet_card_le (k : ℕ) (T : List α) (G : Fin g → α) (pool : List α) :
    (admittedSet k T G pool).card ≤ arrangements k T G 0 pool (List.finRange g) := by
  unfold admittedSet arrangements
  refine (Finset.card_image_le).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.countP_eq_length_filter]

/-- An admitted order is among the admitted assignments. -/
theorem ofOrder_mem_admittedSet (k : ℕ) (T : List α) (G : Fin g → α) (pool : List α)
    (σ : List (Fin g)) (hσ : σ ∈ orders (List.finRange g)) (hw : pwalk k T G 0 pool σ = true) :
    ofOrder σ ∈ admittedSet k T G pool := by
  simp only [admittedSet, Finset.mem_image, List.mem_toFinset, List.mem_filter]
  exact ⟨σ, ⟨hσ, hw⟩, rfl⟩

end admitted

section pins

variable {n : ℕ} [Fact n.Prime] {fn : ZMod n → ZMod n} {Ty : Type*} [Fintype Ty] {g : ℕ}
variable {α : Type*} [DecidableEq α]

/-- **Claim 4: a party with one spend of the lock with pins.** The chance that some admitted
assignment of the `g` shown openings passes every gate is at most `A` times the product of the
forced chances, `A` the count of arrangements of claim 3, plus the second part of
`chain_party_gates` as it stands. -/
theorem chain_party_pins (k : ℕ) (T : List α) (Ge : Fin g → α) (pool : List α)
    (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n)
    (hs0 : ∀ i a, s0 a ∈ (G i a).table) (oth : Fin g → Digests n Ty) (p b : Fin g → ℚ)
    (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i) (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance ((admittedSet k T Ge pool).biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      arrangements k T Ge 0 pool (List.finRange g) * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i))) := by
  refine (chain_party_gates_admitted _ (admittedSet_injective k T Ge pool) G h h2 s0 hs0 oth p b
    hp hb far hfar).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedSet_card_le k T Ge pool

/-- **The same for `q` tries:** `q` times the bound. -/
theorem chain_party_pins_tries (k : ℕ) (T : List α) (Ge : Fin g → α) (pool : List α)
    (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n)
    (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (far : Fin g → Fin g) (hfar : ∀ i, FarApart i (far i)) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π ∈ admittedSet k T Ge pool, ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (arrangements k T Ge 0 pool (List.finRange g) * ∏ i, p i +
        ∑ i, ((g * (g - 1) : ℕ) : ℚ) * (b i * (p (far i) + b (far i)))) := by
  refine (chain_party_tries_admitted _ (admittedSet_injective k T Ge pool) G h h2 s0 hs0 q oth p b
    hp hb far hfar).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedSet_card_le k T Ge pool

/-- **Claim 4, with several gates apart in the second part.** `chain_party_pins` with the second
part of `chain_party_le_far`: for each gate, its far gates `F i`. -/
theorem chain_party_pins_far (k : ℕ) (T : List α) (Ge : Fin g → α) (pool : List α)
    (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n)
    (hs0 : ∀ i a, s0 a ∈ (G i a).table) (oth : Fin g → Digests n Ty) (p b : Fin g → ℚ)
    (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i) (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (m : Fin g → ℕ) (F : (i : Fin g) → Fin (m i) → Fin g) (hF : ∀ i t, FarApart i (F i t))
    (hFF : ∀ i t u, t ≠ u → FarApart (F i t) (F i u)) :
    chance ((admittedSet k T Ge pool).biUnion fun π =>
        univ.filter (fun ω : Fin (g + 1) → ZMod n =>
          ∀ i : Fin g, (ω i.castSucc, ω i.succ) ∈
            passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth i))) ≤
      arrangements k T Ge 0 pool (List.finRange g) * ∏ i, p i +
        ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t))) := by
  refine (chain_party_gates_far _ (admittedSet_injective k T Ge pool) G h h2 s0 hs0 oth p b
    hp hb m F hF hFF).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedSet_card_le k T Ge pool

/-- **The same for `q` tries.** -/
theorem chain_party_pins_far_tries (k : ℕ) (T : List α) (Ge : Fin g → α) (pool : List α)
    (G : Fin g → Fin g → GateSetup fn) (h : Ty) (h2 : (2 : ZMod n) ≠ 0) (s0 : Fin g → ZMod n)
    (hs0 : ∀ i a, s0 a ∈ (G i a).table) (q : ℕ)
    (oth : (j : Fin q) → ({i : Fin q // i ≠ j} → Fin (g + 1) → ZMod n) → Fin g → Digests n Ty)
    (p b : Fin g → ℚ) (hp : ∀ i a, (4 * (G i a).L : ℚ) / n ≤ p i)
    (hb : ∀ i a, (G i a).others Ty ≤ b i)
    (m : Fin g → ℕ) (F : (i : Fin g) → Fin (m i) → Fin g) (hF : ∀ i t, FarApart i (F i t))
    (hFF : ∀ i t u, t ≠ u → FarApart (F i t) (F i u)) :
    chance (univ.filter (fun ω : Fin q → Fin (g + 1) → ZMod n =>
      ∃ j, ∃ π ∈ admittedSet k T Ge pool, ∀ i : Fin g, (ω j i.castSucc, ω j i.succ) ∈
        passGiven fn (G i (π i)).r0 (s0 (π i)) (G i (π i)).W h (oth j (fun i => ω i.1) i))) ≤
      q * (arrangements k T Ge 0 pool (List.finRange g) * ∏ i, p i +
        ∑ i, ((g.descFactorial (m i + 1) : ℕ) : ℚ) * (b i * ∏ t, (p (F i t) + b (F i t)))) := by
  refine (chain_party_tries_far _ (admittedSet_injective k T Ge pool) G h h2 s0 hs0 q oth p b
    hp hb m F hF hFF).trans ?_
  have hp0 : 0 ≤ ∏ i, p i := by
    refine prod_nonneg (fun i _ => le_trans ?_ (hp i i))
    positivity
  gcongr
  exact_mod_cast admittedSet_card_le k T Ge pool

end pins

end Gate
