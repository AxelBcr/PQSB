/-
Claim 3 for the candidate with tags over groups: what a party with one spend can show.

A spend showed `h` openings and `G` tags (`Y`). The party also has `SHA256` of each shown opening.
`tag_party`: an accepted witness of its own is in one of six cases. In the first five a hash is
broken as A2, A5, A6 or A7 say (the cases of `pin_party`). In the sixth the openings are the shown
ones in some order, the tags are the shown tags, and the pair of that order and that aim is one that
the walk accepts, so `tarrangements` counts it. That the tags are the shown ones is proved, not
assumed: a tag that is `SHA256` of a shown opening `O` opens `HASH160(O)`, which a lookup also takes,
and the walk takes each entry once.

* `takenOf`, `twalkRun_perm`, `takenOf_perm`: the entries the walk takes, with those left, are a
  rearrangement of the pool.
* `twalkRun_congr`: the walk reads the openings at the positions looked up and the tags of the
  groups checked, and nothing else.
* `flat_belowEnd`: the gates' items by name.
* `TLock.cover`: every position is looked up once and every group checked once.
* `tag_party`: claim 3.
-/
import GateProof.TagFirstBytes
import GateProof.PinsCases

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The entries the walk takes -/

/-- The groups checked by the events, in order. -/
def grpIds : List REv → List ℕ
  | [] => []
  | .grp g _ _ :: es => g :: grpIds es
  | _ :: es => grpIds es

/-- The entries the walk takes, in the order of the events. -/
def takenOf (byPos tagE : ℕ → Bytes) : List REv → List Bytes
  | [] => []
  | .grp g _ _ :: es => tagE g :: takenOf byPos tagE es
  | .look _ _ p :: es => byPos p :: takenOf byPos tagE es
  | .free p :: es => byPos p :: takenOf byPos tagE es

theorem twalkRun_perm (byPos tagE : ℕ → Bytes) : ∀ (evs : List REv) (G : TGen) (S S' : TW),
    twalkRun byPos tagE G S evs = some S' → (takenOf byPos tagE evs ++ S'.left).Perm S.left
  | [], G, S, S', h => by
    simp only [twalkRun, Option.some.injEq] at h; subst h; simp [takenOf]
  | e :: es, G, S, S', h => by
    simp only [twalkRun] at h
    obtain ⟨S1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have ih := twalkRun_perm byPos tagE es _ S1 S' h2
    cases e with
    | grp g kind qs =>
      simp only [twalkEv] at h1
      split_ifs at h1 with hm
      obtain rfl := Option.some.inj h1
      simp only [takenOf, List.cons_append]
      exact ((ih.cons _).trans (List.perm_cons_erase hm).symm)
    | look g j p =>
      simp only [twalkEv] at h1
      split_ifs at h1 with hm
      obtain rfl := Option.some.inj h1
      simp only [takenOf, List.cons_append]
      exact ((ih.cons _).trans (List.perm_cons_erase hm).symm)
    | free p =>
      simp only [twalkEv] at h1
      split_ifs at h1 with hm
      obtain rfl := Option.some.inj h1
      simp only [takenOf, List.cons_append]
      exact ((ih.cons _).trans (List.perm_cons_erase hm).symm)

theorem takenOf_perm (byPos tagE : ℕ → Bytes) : ∀ evs : List REv,
    (takenOf byPos tagE evs).Perm ((donePos evs).map byPos ++ (grpIds evs).map tagE)
  | [] => by simp [takenOf, donePos, grpIds]
  | .grp g _ _ :: es => by
    simp only [takenOf, donePos, grpIds, List.map_cons]
    exact ((takenOf_perm byPos tagE es).cons _).trans List.perm_middle.symm
  | .look _ _ p :: es => by
    simp only [takenOf, donePos, grpIds, List.map_cons, List.cons_append]
    exact (takenOf_perm byPos tagE es).cons _
  | .free p :: es => by
    simp only [takenOf, donePos, grpIds, List.map_cons, List.cons_append]
    exact (takenOf_perm byPos tagE es).cons _

theorem twalkRun_congr (b b' t t' : ℕ → Bytes) : ∀ (evs : List REv) (G : TGen) (S : TW),
    (∀ p ∈ donePos evs, b p = b' p) → (∀ g ∈ grpIds evs, t g = t' g) →
    twalkRun b t G S evs = twalkRun b' t' G S evs
  | [], G, S, _, _ => rfl
  | e :: es, G, S, hb, ht => by
    simp only [twalkRun]
    cases e with
    | grp g kind qs =>
      have hg : t g = t' g := ht g (by simp [grpIds])
      simp only [twalkEv, hg]
      split_ifs
      · simp only [Option.bind_some]
        exact twalkRun_congr b b' t t' es _ _ (fun p hp => hb p (by simpa [donePos] using hp))
          (fun g' hg' => ht g' (by simp [grpIds, hg']))
      · rfl
    | look g j p =>
      have hp : b p = b' p := hb p (by simp [donePos])
      simp only [twalkEv, hp]
      split_ifs
      · simp only [Option.bind_some]
        exact twalkRun_congr b b' t t' es _ _ (fun q hq => hb q (by simp [donePos, hq]))
          (fun g' hg' => ht g' (by simpa [grpIds] using hg'))
      · rfl
    | free p =>
      have hp : b p = b' p := hb p (by simp [donePos])
      simp only [twalkEv, hp]
      split_ifs
      · simp only [Option.bind_some]
        exact twalkRun_congr b b' t t' es _ _ (fun q hq => hb q (by simp [donePos, hq]))
          (fun g' hg' => ht g' (by simpa [grpIds] using hg'))
      · rfl

/-! ### The gates' items by name -/

theorem belowEnd_rev (h : ℕ) (v : TLabel → Bytes) :
    (belowEnd h).reverse.map v =
      (List.range h).flatMap fun i => [v (.gB i), v (.gH i), v (.gA i), v (.gT i)] := by
  simp [belowEnd, List.reverse_flatMap, List.map_flatMap]

theorem flat_blocks (v : TLabel → Bytes) : ∀ (rs : List PRead) (l : List ℕ),
    flat rs = l.flatMap (fun i => [v (.gB i), v (.gH i), v (.gA i), v (.gT i)]) →
    rs.map PRead.H = l.map fun i => v (.gH i)
  | [], [], _ => rfl
  | [], i :: l, h => by simp [flat] at h
  | r :: rs, [], h => by simp [flat] at h
  | r :: rs, i :: l, h => by
    simp only [flat, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    simp only [List.cons.injEq] at h1
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h1.2.1, flat_blocks v rs l h2⟩

/-! ### Claim 3 -/

/-- Every position is looked up once, and every group checked once. -/
def TLock.cover (L : TLock) : Bool :=
  decide ((donePos L.evs).Perm (List.range L.gates.length)) &&
    decide ((grpIds L.evs).Perm (List.range L.ngroups))

theorem idxOf_lt_of_mem {l : List Bytes} {x : Bytes} (h : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_iff.mpr h

theorem get_idxOf_self : ∀ {l : List Bytes} {x : Bytes}, x ∈ l → l[l.idxOf x]? = some x
  | [], x, h => by simp at h
  | a :: t, x, h => by
    by_cases hax : a = x
    · subst hax
      simp [List.idxOf_cons_self]
    · have hb : (a == x) = false := by simpa using hax
      have hx : x ∈ t := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hax
        · exact e
      simp [List.idxOf_cons, hb, get_idxOf_self hx]

theorem getD_idxOf {l : List Bytes} {x : Bytes} (h : x ∈ l) (f : Bytes → Bytes) :
    (l.map f).getD (l.idxOf x) [] = f x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, get_idxOf_self h]
  rfl

theorem idxOf_inj {l : List Bytes} {x y : Bytes} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have h1 := get_idxOf_self hx
  rw [h, get_idxOf_self hy] at h1
  exact (Option.some.inj h1).symm

/-- A list of positions, one for each of `range m`, each below `m` and all different, is an order
of `range m`. -/
theorem orders_of_injective (m : ℕ) (f : ℕ → ℕ) (hlt : ∀ i < m, f i < m)
    (hinj : ∀ i < m, ∀ j < m, f i = f j → i = j) : (List.range m).map f ∈ orders (List.range m) := by
  have hnd : ((List.range m).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj hij
    exact hinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) hij
  refine mem_orders _ _ (List.nodup_range) ?_
  have hsub : ((List.range m).map f).Subperm (List.range m) :=
    List.subperm_of_subset hnd (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hlt i (List.mem_range.mp hi)))
  exact hsub.perm_of_length_le (by simp)

/-- **Claim 3: a party with one spend, at the lock with tags over groups.** The pool's commitments
are the hashes of committed openings `opens`, all different. A spend showed the openings `shown`,
one for each position, and one tag for each group, `Y`. What the party has as tags is `Y` and
`SHA256` of each shown opening. If the lock accepts a witness, its gates' readings `rs` and its tags
`v (tag g)` fall in one of six cases: the first five are the hash events of A2, A5, A6 and A7, and
in the sixth the openings are the shown ones in some order, every tag is a shown tag, and that order
with that aim of the tags is accepted by the walk, so `tarrangements` counts it. -/
theorem tag_party (E : Env n Ty) (A : IArith) (rip sha : Bytes → Bytes)
    (hsplit : Hash160Contract E rip sha) (hA : IntContract E A) (hD : DigestLengthContract E rip)
    (hkeylen : KeyLengthContract E) (dig : Bytes → Ty → ZMod n) (L : TLock) (hL : L.ok = true)
    (hcov : L.cover = true) (h20 : ∀ c ∈ L.pool, c.length = 20) (hnd : L.pool.Nodup)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ) (hlen : LengthContract E)
    (opens shown Y : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ c ∈ L.pool, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hshown : shown.length = L.gates.length) (hY : Y.length = L.ngroups)
    (w : List Bytes) (hacc : TLockAccepts E A rip L w) :
    ∃ (v : TLabel → Bytes) (rs : List PRead) (sepEnd : ℕ),
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ rs.map PRead.H = (List.range L.gates.length).map
        (fun i => v (.gH i)) ∧
      ((∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown ∧ sha r.H ∉ Y) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown ∧ sha r.H ∈ Y) ∨
       (∃ g < L.ngroups, v (.tag g) ∉ Y ++ shown.map sha ∧
          ∃ y ∈ Y ++ shown.map sha, rip (v (.tag g)) = rip y) ∨
       (∃ g < L.ngroups, rip (v (.tag g)) ∈ L.pool ∧
          ∀ y ∈ Y ++ shown.map sha, rip y ≠ rip (v (.tag g))) ∨
       ((rs.map PRead.H).Perm shown ∧ (∀ g < L.ngroups, v (.tag g) ∈ Y) ∧
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          L.gates rs ∧
        ∃ σ ∈ orders (List.range shown.length), ∃ τ ∈ orders (List.range Y.length),
          twalk L.G0 L.pool.reverse L.evs (fun p => (shown.map E.hash160).getD (σ.getD p 0) [])
            (fun g => (Y.map rip).getD (τ.getD g 0) []) = true)) := by
  obtain ⟨v, last, S, rs, sepEnd, -, hwalk, hjoins, hfl, hgates, -⟩ :=
    tlock_sound E A rip hA hD L hL h20 (fun c hc => hkeylen.none_20 (h20 c hc)) hnd w hacc
  simp only [TLock.cover, Bool.and_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨hdp, hgp⟩ := hcov
  set h := L.gates.length with hh
  set b : ℕ → Bytes := fun p => E.hash160 (v (.gH p)) with hb
  set t : ℕ → Bytes := fun g => rip (v (.tag g)) with ht
  have hrsH : rs.map PRead.H = (List.range h).map fun i => v (.gH i) :=
    flat_blocks v rs (List.range h) (by rw [hfl, belowEnd_rev])
  -- the entries taken: the gates', the tags', with those left a rearrangement of the pool
  have hperm0 := twalkRun_perm b t L.evs L.G0 _ S hwalk
  have htk := takenOf_perm b t L.evs
  have hgE : ((donePos L.evs).map b ++ (grpIds L.evs).map t).Perm
      ((rs.map fun r => E.hash160 r.H) ++ (List.range L.ngroups).map t) := by
    have h1 : (rs.map fun r => E.hash160 r.H) = (List.range h).map b := by
      rw [show (rs.map fun r => E.hash160 r.H) = (rs.map PRead.H).map E.hash160 by simp, hrsH]
      simp [hb]
    rw [h1]
    exact (hdp.map b).append (hgp.map t)
  have hpermP : ((rs.map fun r => E.hash160 r.H) ++ ((List.range L.ngroups).map t ++ S.left)).Perm
      L.pool := by
    have := (((htk.trans hgE).append_right S.left).symm.trans hperm0).trans (List.reverse_perm _)
    simpa [List.append_assoc] using this
  have hall_nd := hpermP.nodup_iff.mpr hnd
  have hgp_nd : ((rs.map fun r => E.hash160 r.H) ++ (List.range L.ngroups).map t).Nodup := by
    rw [← List.append_assoc] at hall_nd
    exact hall_nd.sublist (List.sublist_append_left _ _)
  refine ⟨v, rs, sepEnd, hgates, hrsH, ?_⟩
  rcases pool_cases_core E dig L.bytes hdig hlen L.pool opens shown r0 τ0 hentries hparse hnd
      (by rw [hshown]) hpermP hgates with h1 | ⟨r, hr, hro, hrs⟩ | ⟨hrperm, hev⟩
  · exact Or.inl h1
  · by_cases hy : sha r.H ∈ Y
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hro, hrs, hy⟩))
    · exact Or.inr (Or.inl ⟨r, hr, hro, hrs, hy⟩)
  · right; right; right
    by_cases hT : ∀ g < L.ngroups, v (.tag g) ∈ Y ++ shown.map sha
    · right; right
      -- no tag is SHA256 of a shown opening: that opening stands at a gate, which took its entry
      have hYm : ∀ g < L.ngroups, v (.tag g) ∈ Y := by
        intro g hg
        rcases List.mem_append.mp (hT g hg) with hy | hs
        · exact hy
        · exfalso
          obtain ⟨O, hO, hOe⟩ := List.mem_map.mp hs
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hrperm.mem_iff.mpr hO)
          have hg1 : E.hash160 r.H ∈ rs.map fun r => E.hash160 r.H := List.mem_map_of_mem hr
          have hp : E.hash160 r.H ∈ (List.range L.ngroups).map t := by
            rw [hsplit]
            exact List.mem_map.mpr ⟨g, List.mem_range.mpr hg, by simp [ht, hOe]⟩
          exact List.disjoint_of_nodup_append hgp_nd hg1 hp
      -- the order of the shown openings at the positions, and the aim of the tags
      have hbnd : ((List.range h).map b).Nodup := by
        have h1 : (rs.map fun r => E.hash160 r.H) = (List.range h).map b := by
          rw [show (rs.map fun r => E.hash160 r.H) = (rs.map PRead.H).map E.hash160 by simp, hrsH]
          simp [hb]
        rw [← h1]
        exact hgp_nd.sublist (List.sublist_append_left _ _)
      have htnd : ((List.range L.ngroups).map t).Nodup :=
        hgp_nd.sublist (List.sublist_append_right _ _)
      have hHmem : ∀ p < h, v (.gH p) ∈ shown := by
        intro p hp
        apply hrperm.subset
        rw [hrsH]
        exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
      refine ⟨hrperm, hYm, hev, (List.range h).map (fun p => shown.idxOf (v (.gH p))), ?_,
        (List.range L.ngroups).map (fun g => Y.idxOf (v (.tag g))), ?_, ?_⟩
      · rw [hshown]
        refine orders_of_injective h _ (fun i hi => by
          rw [← hshown]; exact idxOf_lt_of_mem (hHmem i hi)) ?_
        intro i hi j hj hij
        have e : v (.gH i) = v (.gH j) := idxOf_inj (hHmem i hi) (hHmem j hj) hij
        have := (List.nodup_map_iff_inj_on List.nodup_range).mp hbnd
        exact this i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) (by simp [hb, e])
      · rw [hY]
        refine orders_of_injective L.ngroups _ (fun i hi => by
          rw [← hY]; exact idxOf_lt_of_mem (hYm i hi)) ?_
        intro i hi j hj hij
        have e : v (.tag i) = v (.tag j) := idxOf_inj (hYm i hi) (hYm j hj) hij
        have := (List.nodup_map_iff_inj_on List.nodup_range).mp htnd
        exact this i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) (by simp [ht, e])
      · -- the walk with the order and the aim is the walk with the entries read by name
        unfold twalk
        rw [twalkRun_congr _ b _ t L.evs L.G0 _ ?_ ?_, hwalk]
        · exact hjoins
        · intro p hp
          have hph : p < h := List.mem_range.mp (hdp.subset hp)
          have hσp : ((List.range h).map (fun p => shown.idxOf (v (.gH p)))).getD p 0 =
              shown.idxOf (v (.gH p)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hph]; rfl
          simp only [hb]
          rw [hσp]
          exact getD_idxOf (hHmem p hph) E.hash160
        · intro g hg
          have hgg : g < L.ngroups := List.mem_range.mp (hgp.subset hg)
          have hτg : ((List.range L.ngroups).map (fun g => Y.idxOf (v (.tag g)))).getD g 0 =
              Y.idxOf (v (.tag g)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hgg]; rfl
          simp only [ht]
          rw [hτg]
          exact getD_idxOf (hYm g hgg) rip
    · push_neg at hT
      obtain ⟨g, hg, htk'⟩ := hT
      have hpool : rip (v (.tag g)) ∈ L.pool :=
        hpermP.subset (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩)))
      by_cases hy : ∃ y ∈ Y ++ shown.map sha, rip (v (.tag g)) = rip y
      · exact Or.inl ⟨g, hg, htk', hy⟩
      · push_neg at hy
        exact Or.inr (Or.inl ⟨g, hg, hpool, fun y hy' h => hy y hy' h.symm⟩)

end Gate
