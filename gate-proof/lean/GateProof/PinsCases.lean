/-
Claims 2 and 3 of the lock with pins: what a party with one spend can show, and that the pins bind.

A spend showed `h` openings `shown` and `k` tags `Y`. A party that has them makes a witness for
another transaction. `pin_party` says what the witness can be, if the lock accepts it:

1. an opening is not a committed opening and has the hash of one: a second preimage of `HASH160`
   (A2, as before);
2. an opening is a committed opening that was not shown, and its tag was not shown either (A5, as
   before);
3. an opening is a committed opening that was not shown, and its tag was: the tag `SHA256(O)` and
   the commitment `HASH160(O)` gave the opening (**A6**, new);
4. a tag is no tag that the party has, neither in `Y` nor `SHA256` of a shown opening, and has the
   `RIPEMD160` of one that it has: a second preimage of `RIPEMD160` (**A7**, new);
5. a tag has as its `RIPEMD160` a commitment for which the party has neither the opening nor the tag:
   a preimage of `RIPEMD160` (**A7**);
6. or, **claims 1 and 3**, the openings are the shown ones in some order, each gate in the counted
   event for the opening it got; the tags are `k` different members of `Y`; and the order of the
   openings is one that `arrangements` counts: the walk of the picks takes it.

The assumptions A2, A5, A6 and A7 say that the cases 1 to 5 are unlikely. They are not proved here,
and nothing is proved about them; the theorem only names the cases. A6 and A7 are stated once, in
the README of `gate-proof` beside A2 and A5:

* **A6.** From the tag `SHA256(O)` and the commitment `HASH160(O)` of an opening that was not shown,
  no one finds `O`.
* **A7.** No one finds a byte string whose `RIPEMD160` is a commitment for which neither the opening
  nor the tag was shown, nor a second byte string with the `RIPEMD160` of one shown.

Case 6 needs contract 6 (`Hash160Contract`): a shown opening `O` at a gate has the entry
`HASH160(O) = RIPEMD160(SHA256(O))`, so its tag would open that same entry, which the gate took.
-/
import GateProof.PinsBytes
import GateProof.PinsCount

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- **The walk of claim 3 follows a run of the picks.** If `pinRun` on entries without repeats gives
the entries `σ.map G` for the gates and pin entries that are all in `T`, the walk takes `σ`. -/
theorem pinRun_pwalk {β : Type*} (k : ℕ) (T : List Bytes) (G : β → Bytes) :
    ∀ (ds : List ℕ) (σ : List β) (i : ℕ) (left ps l : List Bytes), left.Nodup →
      pinRun k i left ds = some (σ.map G, ps, l) → (∀ c ∈ ps, c ∈ T) →
      pwalk k T G i left σ = true
  | [], σ, i, left, ps, l, _, h, _ => by
    simp only [pinRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hσ, -, -⟩ := h
    rw [List.map_eq_nil_iff.mp hσ.symm]
    rfl
  | d :: ds, σ, i, left, ps, l, hnd, h, hT => by
    simp only [pinRun] at h
    cases he : left[d]? with
    | none => rw [he] at h; exact absurd h (by simp)
    | some e =>
      rw [he] at h
      dsimp only at h
      have hd : d < left.length := (List.getElem?_eq_some_iff.mp he).1
      have hed : left[d] = e := (List.getElem?_eq_some_iff.mp he).2
      have hmem : e ∈ left := hed ▸ List.getElem_mem hd
      have hidx : @List.idxOf Bytes instBEqOfDecidableEq e left = d := by
        rw [← hed]; exact List.idxOf_getElem hnd d hd
      by_cases hik : i < k
      · rw [if_pos hik] at h
        cases hc : (left.eraseIdx d)[d + i]? with
        | none => rw [hc] at h; exact absurd h (by simp)
        | some c =>
          rw [hc] at h
          obtain ⟨⟨g', p', r'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at hx
          obtain ⟨hσ, rfl, rfl⟩ := hx
          match σ, hσ with
          | x :: σ', hσ =>
            simp only [List.map_cons, List.cons.injEq] at hσ
            obtain ⟨hxe, hσ'⟩ := hσ
            have hcT : c ∈ T := hT c (by simp)
            simp only [pwalk, pstepW, ← hxe, hmem, if_true, hidx, if_pos hik, hc, hcT]
            exact pinRun_pwalk k T G ds σ' (i + 1) _ p' r'
              ((hnd.sublist (List.eraseIdx_sublist _ _)).sublist (List.eraseIdx_sublist _ _))
              (by rw [← hσ']; exact hrun) (fun c' hc' => hT c' (by simp [hc']))
      · rw [if_neg hik] at h
        obtain ⟨⟨g', p', r'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨hσ, rfl, rfl⟩ := hx
        match σ, hσ with
        | x :: σ', hσ =>
          simp only [List.map_cons, List.cons.injEq] at hσ
          obtain ⟨hxe, hσ'⟩ := hσ
          simp only [pwalk, pstepW, ← hxe, hmem, if_true, hidx, if_neg hik]
          exact pinRun_pwalk k T G ds σ' (i + 1) _ p' r' (hnd.sublist (List.eraseIdx_sublist _ _))
            (by rw [← hσ']; exact hrun) hT

theorem pmap_id' {α : Type*} {p : α → Prop} : ∀ (l : List α) (H : ∀ a ∈ l, p a)
    (f : ∀ a, p a → α), (∀ a h, f a h = a) → l.pmap f H = l
  | [], _, _, _ => rfl
  | a :: l, H, f, hf => by
    simp only [List.pmap, hf a, List.cons.injEq, true_and]
    exact pmap_id' l _ f hf

/-- The entry of shown opening `j`: its `HASH160`. -/
def shownEntry (E : Env n Ty) (shown : List Bytes) : Fin shown.length → Bytes :=
  fun j => E.hash160 shown[j]

/-- **Claims 2 and 3: a party with one spend, at the lock with pins.** The pool's commitments are
the hashes of committed openings `opens`, all different (`hnodup`). A spend showed the openings
`shown`, one for each gate, and the tags `Y`. `known` is what the party has as tags: `Y` and
`SHA256` of each shown opening. If the lock accepts a witness, its gates' readings `rs` and its
tags `tags` fall in one of six cases; the first five are the hash events that A2, A5, A6 and A7
make unlikely, and in the sixth the pins bind: the tags are `k` different members of `Y`, and the
order in which the shown openings stand at the gates is one that the walk of claim 3 takes, so
`arrangements` counts it. -/
theorem pin_party (E : Env n Ty) (rip sha : Bytes → Bytes) (hsplit : Hash160Contract E rip sha)
    (dig : Bytes → Ty → ZMod n) (L : PinLock) (hL : L.Valid)
    (hnum : ∀ c ∈ L.pool, E.numOf c = none) (hkey : ∀ c ∈ L.pool, E.parseKey c = none)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ) (hlen : LengthContract E)
    (opens shown Y : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ c ∈ L.pool, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hnodup : L.pool.Nodup) (hshown : shown.length = L.gates.length)
    (w : List Bytes) (hacc : PinLockAccepts E rip L w) :
    ∃ (rs : List PRead) (tags : List Bytes) (sepEnd : ℕ),
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ tags.length = L.k ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip).Nodup ∧
      ((∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown ∧ sha r.H ∉ Y) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown ∧ sha r.H ∈ Y) ∨
       (∃ t ∈ tags, t ∉ Y ++ shown.map sha ∧ ∃ y ∈ Y ++ shown.map sha, rip t = rip y) ∨
       (∃ t ∈ tags, rip t ∈ L.pool ∧ ∀ y ∈ Y ++ shown.map sha, rip y ≠ rip t) ∨
       ((rs.map PRead.H).Perm shown ∧ (∀ t ∈ tags, t ∈ Y) ∧ tags.Nodup ∧
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          L.gates rs ∧
        ((List.finRange shown.length).map (shownEntry E shown)).Nodup ∧
        ∃ σ ∈ orders (List.finRange shown.length),
          σ.map (shownEntry E shown) = rs.map (fun r => E.hash160 r.H) ∧
          pwalk L.k (Y.map rip) (shownEntry E shown) 0 L.pool.reverse σ = true)) := by
  obtain ⟨idx, tags, ds, rs, last, left, sepEnd, -, -, htags, -, hpr, hperm, hgates, -⟩ :=
    pinlock_sound E rip L hL hnum hkey w hacc
  have hperm' : ((rs.map fun r => E.hash160 r.H) ++ (tags.map rip ++ left)).Perm L.pool := by
    simpa [List.append_assoc] using hperm
  have hall_nd : ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Nodup :=
    hperm.nodup_iff.mpr hnodup
  have hgp_nd : ((rs.map fun r => E.hash160 r.H) ++ tags.map rip).Nodup :=
    hall_nd.sublist (List.sublist_append_left _ _)
  refine ⟨rs, tags, sepEnd, hgates, htags, hgp_nd, ?_⟩
  rcases pool_cases_core E dig L.bytes hdig hlen L.pool opens shown r0 τ0 hentries hparse hnodup
      hshown hperm' hgates with h1 | ⟨r, hr, hro, hrs⟩ | ⟨hrperm, hev⟩
  · exact Or.inl h1
  · by_cases hy : sha r.H ∈ Y
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hro, hrs, hy⟩))
    · exact Or.inr (Or.inl ⟨r, hr, hro, hrs, hy⟩)
  · right; right; right
    by_cases hT : ∀ t ∈ tags, t ∈ Y ++ shown.map sha
    · right; right
      -- no tag is SHA256 of a shown opening: that opening stands at a gate, which took its entry
      have hY : ∀ t ∈ tags, t ∈ Y := by
        intro t ht
        rcases List.mem_append.mp (hT t ht) with hy | hs
        · exact hy
        · exfalso
          obtain ⟨O, hO, rfl⟩ := List.mem_map.mp hs
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hrperm.mem_iff.mpr hO)
          have hg : E.hash160 r.H ∈ rs.map fun r => E.hash160 r.H := List.mem_map_of_mem hr
          have hp : E.hash160 r.H ∈ tags.map rip := by
            rw [hsplit]; exact List.mem_map_of_mem ht
          exact List.disjoint_of_nodup_append hgp_nd hg hp
      have htnd : tags.Nodup :=
        List.Nodup.of_map rip (hgp_nd.sublist (List.sublist_append_right _ _))
      have hrnd : (rs.map PRead.H).Nodup := by
        have := hgp_nd.sublist (List.sublist_append_left _ _)
        rw [show (rs.map fun r => E.hash160 r.H) = (rs.map PRead.H).map E.hash160 by simp] at this
        exact List.Nodup.of_map _ this
      -- the order in which the shown openings stand at the gates
      have hmem : ∀ x ∈ rs.map PRead.H, x ∈ shown := fun x hx => hrperm.subset hx
      let f : ∀ x, x ∈ shown → Fin shown.length := fun x hx =>
        ⟨(List.mem_iff_getElem.mp hx).choose, (List.mem_iff_getElem.mp hx).choose_spec.choose⟩
      have hf : ∀ x hx, shown[f x hx] = x := fun x hx =>
        (List.mem_iff_getElem.mp hx).choose_spec.choose_spec
      let σ : List (Fin shown.length) := (rs.map PRead.H).pmap f hmem
      have hσget : σ.map (fun j => shown[j]) = rs.map PRead.H := by
        simp only [σ, List.map_pmap]
        exact pmap_id' _ _ _ hf
      have hσG : σ.map (shownEntry E shown) = rs.map (fun r => E.hash160 r.H) := by
        have : σ.map (shownEntry E shown) = (σ.map fun j => shown[j]).map E.hash160 := by
          simp [shownEntry, Function.comp_def]
        rw [this, hσget]
        simp
      have hσnd : σ.Nodup := by
        refine List.Nodup.pmap (fun a ha b hb hab => ?_) hrnd
        rw [← hf a ha, ← hf b hb, hab]
      have hσlen : σ.length = shown.length := by
        simp only [σ, List.length_pmap]
        exact hrperm.length_eq
      have hσperm : σ.Perm (List.finRange shown.length) := by
        have hsub : σ.Subperm (List.finRange shown.length) :=
          List.subperm_of_subset hσnd (fun x _ => List.mem_finRange x)
        exact hsub.perm_of_length_le (by rw [List.length_finRange, hσlen])
      have hGnd : ((List.finRange shown.length).map (shownEntry E shown)).Nodup := by
        have := (hσperm.map (shownEntry E shown)).nodup_iff.mp (by
          rw [hσG]; exact hgp_nd.sublist (List.sublist_append_left _ _))
        exact this
      refine ⟨hrperm, hY, htnd, hev, hGnd, σ, mem_orders _ σ (List.nodup_finRange _) hσperm, hσG, ?_⟩
      refine pinRun_pwalk L.k (Y.map rip) (shownEntry E shown) ds σ 0 L.pool.reverse (tags.map rip)
        left (List.nodup_reverse.mpr hnodup) (by rw [hσG]; exact hpr) ?_
      intro c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact List.mem_map_of_mem (hY t ht)
    · push_neg at hT
      obtain ⟨t, ht, htk⟩ := hT
      have hpool : rip t ∈ L.pool :=
        hperm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht)))
      by_cases hy : ∃ y ∈ Y ++ shown.map sha, rip t = rip y
      · exact Or.inl ⟨t, ht, htk, hy⟩
      · push_neg at hy
        exact Or.inr (Or.inl ⟨t, ht, hpool, fun y hy' h => hy y hy' h.symm⟩)

end Gate
