/-
The P2WSH lock without a clamp: the chain of `ChainScript.lean` as `qsb2/p2wsh.py` builds it with
`script_of(coms, pub, limits, clamp=False)` (branch `pqai-btc-main`).

    <C_n> ... <C_1>                                   the pool, C_1 on top
    for each gate i = 0 .. h - 1:
        <n + 3 i> OP_ROLL OP_ROLL                     the index, then the item it names
        <n + 3 i + 1> OP_PICK OP_HASH160 OP_EQUALVERIFY      against the gate's opening
    OP_2DROP ... (OP_DROP)                            n - h items
    the h gates of the chain, none with a separator in front
    <key> OP_CHECKSIG

No pick has `OP_MIN`. The layout differs from `CPoolLock` in one more way: the builder puts each
gate's index next to that gate's items, not all indexes on top. The witness, top first, is
`idx_0 B_0 H_0 A_0 T_0 idx_1 B_1 ... T_(h-1) last`. So pick `i` fetches its index from depth
`n + 3 i`, which lies under the pool. In `CPoolLock` it fetches from the depth that the script
counts as the pool's bottom.

That difference matters for an index below the pool. `outOfPool_next_fails` says that in the
layout of `CPoolLock` the next pick then reads a commitment as its index and fails. Here it does
not: the pool is one entry longer than the script counts, but every fetch reads under the pool, so
the next picks read the spender's items. The argument that holds for this layout is the one of the
builder's docstring, a count:

* `npick_keep`, `npicks_keep`: a pick takes its index and one more item off the stack and leaves
  the rest in order. The index is no commitment, since a commitment is no number. So a pick takes at
  most one commitment, and what is left of the pool stays on top, in order.
* `npicks_from_any`: either every pick took a commitment, and then the picks are as in
  `poolPicks_from_any` with each index and each opening at its place in the witness; or some pick
  took an item from under the pool, and then at least `n - h + 1` commitments are on top after the
  picks.
* `nfirst_gate_fails`: a commitment on top when the gates start ends the run in the first gate:
  the gate checks its `T` under the key `B`, the top item, and a commitment does not parse as a key
  (`KeyLengthContract`, contract 5 of `Contracts.lean`: a key has 33 or 65 bytes, a commitment 20).
* `nlast_below_fails`: steps 3 and 4 of the argument alone. A last pick below the pool, the drops,
  and the run ends in the first gate, for every witness.
* `npoollock_sound`: **the lock without a clamp, from any witness**, the statement of
  `cpoollock_sound` with the indexes in the builder's places. `npoollock_sound_contracts`: under
  contracts 4 and 5 for commitments of 20 bytes.
* `npool_cases`, `npoollock_chain_codes`: the cases for a party with one spend, and the `h + 1`
  script codes of a chain, as `cpool_cases` and `cpoollock_chain_codes`. With them
  `chance_chain_forced` and `chain_party_le` of `Chain.lean` apply as they do to chain ten.
* `npool_bytes_sound`, `npool_bytes_chain`: the lock given as bytes that the parser reads as its
  script. `ChainNoClamp*.lean` are such bytes, the levels of `p2wsh.py`.
-/
import GateProof.ChainScript

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The picks in the builder's layout -/

/-- `r` picks without a clamp, the first fetching its index from depth `a`: `<a> OP_ROLL OP_ROLL
<a + 1> OP_PICK OP_HASH160 OP_EQUALVERIFY`, then the next from `a + 3`. -/
def npicks : ℕ → ℕ → List Op
  | _, 0 => []
  | a, r + 1 => poolPickU a (a + 1) ++ npicks (a + 3) r

/-- The witness without the index in front of each of `r` groups of five. -/
def unIdx : ℕ → List Bytes → List Bytes
  | 0, w => w
  | r + 1, w => (w.drop 1).take 4 ++ unIdx r (w.drop 5)

/-- The items of the gates with an index in front of each, as the builder lays them out, the first
gate's on top: `idx_0 B_0 H_0 A_0 T_0 idx_1 ...`. -/
def iflat : List Bytes → List PRead → List Bytes
  | a :: ix, r :: rs => a :: r.B :: r.H :: r.A :: r.T :: iflat ix rs
  | _, _ => []

theorem unIdx_nil : ∀ r, unIdx r [] = []
  | 0 => rfl
  | r + 1 => by simp [unIdx, unIdx_nil r]

/-- `(P ++ Y).eraseIdx j`, by where `j` falls. -/
theorem eraseIdx_app (P Y : List Bytes) (j : ℕ) :
    (j < P.length ∧ (P ++ Y).eraseIdx j = P.eraseIdx j ++ Y) ∨
    (P.length ≤ j ∧ (P ++ Y).eraseIdx j = P ++ Y.eraseIdx (j - P.length)) := by
  by_cases hj : j < P.length
  · exact Or.inl ⟨hj, List.eraseIdx_append_of_lt_length hj _⟩
  · exact Or.inr ⟨by omega, List.eraseIdx_append_of_length_le (by omega) _⟩

/-- **A pick takes at most one entry of what lies on top, and leaves the rest in order.** On a
stack `P ++ Y` whose top part `P` holds no number, a pick without a clamp, from any depths, leaves
`P` or `P` less one entry on top. Its index is no entry of `P`: an entry of `P` is no number. -/
theorem npick_keep (E : Env n Ty) (a d : ℕ) (ha : a < 2 ^ 31) (hd : d < 2 ^ 31)
    (P Y : List Bytes) (hP : ∀ c ∈ P, E.numOf c = none) (sep : ℕ) (st' : State)
    (h : run E (poolPickU a d) ⟨P ++ Y, sep⟩ = some st') :
    ∃ P' Y', P'.Sublist P ∧ P.length ≤ P'.length + 1 ∧ st' = ⟨P' ++ Y', sep⟩ := by
  unfold poolPickU at h
  rw [run_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, rfl⟩ := fetch_from_any E a ha _ sep st1 h1
  rw [run_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ka, c, hka, hc, rfl⟩ := plainRoll_from_any E x _ sep st2 h3
  obtain ⟨H, -, -, rfl⟩ := test_from_any E d hd c _ sep st' h4
  rcases eraseIdx_app P Y a with ⟨hlt, -⟩ | ⟨hle, he⟩
  · exfalso
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hx
    obtain rfl := Option.some.inj hx
    rw [hP _ (List.getElem_mem hlt)] at hka
    exact absurd hka (by simp)
  · rw [he]
    rcases eraseIdx_app P (Y.eraseIdx (a - P.length)) ka with ⟨hlt2, he2⟩ | ⟨-, he2⟩
    · refine ⟨P.eraseIdx ka, (Y.eraseIdx (a - P.length)), List.eraseIdx_sublist _ _, ?_,
        by rw [he2]⟩
      rw [List.length_eraseIdx, if_pos hlt2]
      omega
    · exact ⟨P, _, List.Sublist.refl _, by omega, by rw [he2]⟩

/-- **The picks, the same count.** `r` picks leave at least `P.length - r` entries of `P` on top,
in order. -/
theorem npicks_keep (E : Env n Ty) :
    ∀ (r a : ℕ) (P Y : List Bytes) (sep : ℕ) (st' : State), a + 3 * r < 2 ^ 31 →
      (∀ c ∈ P, E.numOf c = none) → run E (npicks a r) ⟨P ++ Y, sep⟩ = some st' →
      ∃ P' Y', P'.Sublist P ∧ P.length ≤ P'.length + r ∧ st' = ⟨P' ++ Y', sep⟩
  | 0, a, P, Y, sep, st', _, _, h => by
    simp only [npicks, run, Option.some.injEq] at h
    exact ⟨P, Y, List.Sublist.refl _, by omega, h.symm⟩
  | r + 1, a, P, Y, sep, st', hb, hP, h => by
    simp only [npicks] at h
    rw [run_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨P1, Y1, hs1, hl1, rfl⟩ := npick_keep E a (a + 1) (by omega) (by omega) P Y hP sep st1 h1
    obtain ⟨P2, Y2, hs2, hl2, rfl⟩ := npicks_keep E r (a + 3) P1 Y1 sep st' (by omega)
      (fun c hc => hP c (hs1.subset hc)) h2
    exact ⟨P2, Y2, hs2.trans hs1, by omega, rfl⟩

/-- **One pick, in the builder's layout.** The pool of `m` entries is on top, then `D`, the items of
the gates already picked for, then `R`, which starts with this gate's index. The index is a number
`k`. If `k < m`, the entry at `k` is taken out of the pool and the item at depth `a + 1`, the second
item of `R` after the index, hashes to it. If not, an item from under the pool was taken out and
the pool is whole on top. -/
theorem npick_from_any (E : Env n Ty) (a m : ℕ) (ha : a + 1 < 2 ^ 31) (pool D R : List Bytes)
    (hlen : pool.length = m) (hD : a = m + D.length) (sep : ℕ) (st' : State)
    (h : run E (poolPickU a (a + 1)) ⟨pool ++ (D ++ R), sep⟩ = some st') :
    ∃ x R1 k, R = x :: R1 ∧ E.numOf x = some k ∧
      ((k < m ∧ ∃ c H, pool[k]? = some c ∧ R1[1]? = some H ∧ E.hash160 H = c ∧
          st' = ⟨pool.eraseIdx k ++ (D ++ R1), sep⟩) ∨
       (m ≤ k ∧ ∃ Y, st' = ⟨pool ++ Y, sep⟩)) := by
  unfold poolPickU at h
  rw [run_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, rfl⟩ := fetch_from_any E a (by omega) _ sep st1 h1
  rw [run_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨k, c, hk, hc, rfl⟩ := plainRoll_from_any E x _ sep st2 h3
  obtain ⟨H, hH, hhash, rfl⟩ := test_from_any E (a + 1) (by omega) c _ sep st' h4
  have hpd : (pool ++ D).length = a := by simp [hlen, hD]
  have hR : ∃ R1, R = x :: R1 := by
    cases R with
    | nil =>
      rw [← List.append_assoc, List.append_nil, List.getElem?_eq_none (by omega)] at hx
      exact absurd hx (by simp)
    | cons x' R1 =>
      rw [← List.append_assoc, List.getElem?_append_right (by omega), hpd, Nat.sub_self] at hx
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      exact ⟨R1, by rw [hx]⟩
  obtain ⟨R1, rfl⟩ := hR
  have herase : (pool ++ (D ++ x :: R1)).eraseIdx a = pool ++ (D ++ R1) := by
    rw [← List.append_assoc, List.eraseIdx_append_of_length_le (by omega), hpd, Nat.sub_self]
    simp
  rw [herase] at hc hH ⊢
  refine ⟨x, R1, k, rfl, hk, ?_⟩
  by_cases hkm : k < m
  · left
    have hc' : pool[k]? = some c := by rwa [List.getElem?_append_left (by omega)] at hc
    have he2 : (pool ++ (D ++ R1)).eraseIdx k = pool.eraseIdx k ++ (D ++ R1) :=
      List.eraseIdx_append_of_lt_length (by omega) _
    rw [he2] at hH ⊢
    have hlen2 : (c :: pool.eraseIdx k ++ D).length = a := by
      rw [List.length_append, List.length_cons, List.length_eraseIdx, if_pos (by omega)]
      omega
    have hH' : R1[1]? = some H := by
      rw [← List.cons_append, ← List.append_assoc, List.getElem?_append_right (by omega), hlen2,
        show a + 1 - a = 1 by omega] at hH
      exact hH
    exact ⟨hkm, c, H, hc', hH', hhash, rfl⟩
  · right
    refine ⟨by omega, (D ++ R1).eraseIdx (k - m), ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega), hlen]

/-- **All picks, in the builder's layout, from any stack that starts with the pool.** Either every
pick took an entry of the pool: then the entries taken and the entries left are together the pool,
the item that pick `i` tests is the third of group `i` of `R`, and the stack is what was left of the
pool, `D`, and `R` without the index in front of each group. Or some pick took an item from under
the pool: then at least `m + 1 - r` entries of the pool are on top, in order. -/
theorem npicks_from_any (E : Env n Ty) :
    ∀ (r a m : ℕ) (pool D R : List Bytes) (sep : ℕ) (st' : State),
      (∀ c ∈ pool, E.numOf c = none) → pool.length = m → a = m + D.length →
      a + 3 * r < 2 ^ 31 →
      run E (npicks a r) ⟨pool ++ (D ++ R), sep⟩ = some st' →
      (∃ taken left, taken.length = r ∧ (taken ++ left).Perm pool ∧
        (∀ i, i < r → ∃ H, R[5 * i + 2]? = some H ∧ taken[i]? = some (E.hash160 H)) ∧
        st' = ⟨left ++ (D ++ unIdx r R), sep⟩) ∨
      (∃ P Y, P.Sublist pool ∧ m + 1 ≤ P.length + r ∧ st' = ⟨P ++ Y, sep⟩)
  | 0, a, m, pool, D, R, sep, st', _, _, _, _, h => by
    simp only [npicks, run, Option.some.injEq] at h
    exact Or.inl ⟨[], pool, rfl, by simp, by simp, by rw [← h]; rfl⟩
  | r + 1, a, m, pool, D, R, sep, st', hnum, hlen, hD, hb, h => by
    simp only [npicks] at h
    rw [run_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, R1, k, rfl, -, hcase⟩ :=
      npick_from_any E a m (by omega) pool D R hlen hD sep st1 h1
    rcases hcase with ⟨hkm, c, H, hc, hH, hhash, rfl⟩ | ⟨-, Y, rfl⟩
    · have hk' : k < pool.length := by omega
      have hck : pool[k] = c := by
        have := List.getElem?_eq_getElem hk'
        rw [hc] at this
        exact (Option.some.inj this).symm
      have hp : (c :: pool.eraseIdx k).Perm pool := by
        rw [← hck]
        exact List.getElem_cons_eraseIdx_perm hk'
      have hlen' : (pool.eraseIdx k).length = m - 1 := by
        rw [List.length_eraseIdx, if_pos hk']
        omega
      cases r with
      | zero =>
        simp only [npicks, run, Option.some.injEq] at h2
        subst h2
        refine Or.inl ⟨[c], pool.eraseIdx k, rfl, hp, ?_, ?_⟩
        · intro i hi
          obtain rfl : i = 0 := by omega
          exact ⟨H, by simpa using hH, by simp [hhash]⟩
        · simp [unIdx]
      | succ r =>
        by_cases hR1 : 4 ≤ R1.length
        · have hst : pool.eraseIdx k ++ (D ++ R1) =
              pool.eraseIdx k ++ ((D ++ R1.take 4) ++ R1.drop 4) := by
            rw [List.append_assoc, List.take_append_drop]
          rw [hst] at h2
          have hD' : a + 3 = (m - 1) + (D ++ R1.take 4).length := by
            simp only [List.length_append, List.length_take]
            omega
          rcases npicks_from_any E (r + 1) (a + 3) (m - 1) (pool.eraseIdx k) (D ++ R1.take 4)
              (R1.drop 4) sep st' (fun c' hc' => hnum c' (List.mem_of_mem_eraseIdx hc')) hlen'
              hD' (by omega) h2 with
            ⟨taken, left, htl, hperm, hall, rfl⟩ | ⟨P, Y, hsub, hPl, rfl⟩
          · refine Or.inl ⟨c :: taken, left, by simp [htl], (List.Perm.cons c hperm).trans hp,
              ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => exact ⟨H, by simpa using hH, by simp [hhash]⟩
              | succ i =>
                obtain ⟨H', hH', ht⟩ := hall i (by omega)
                refine ⟨H', ?_, by simpa using ht⟩
                rw [List.getElem?_drop] at hH'
                have e : 5 * (i + 1) + 2 = (4 + (5 * i + 2)) + 1 := by omega
                rw [e, List.getElem?_cons_succ]
                exact hH'
            · simp [unIdx, List.append_assoc]
          · exact Or.inr ⟨P, Y, hsub.trans (List.eraseIdx_sublist _ _), by omega, rfl⟩
        · exfalso
          simp only [npicks] at h2
          rw [run_append] at h2
          obtain ⟨st3, h3, -⟩ := Option.bind_eq_some_iff.mp h2
          unfold poolPickU at h3
          rw [run_append] at h3
          obtain ⟨st4, h4, -⟩ := Option.bind_eq_some_iff.mp h3
          obtain ⟨y, hy, -⟩ := fetch_from_any E (a + 3) (by omega) _ sep st4 h4
          have hl : (pool.eraseIdx k ++ (D ++ R1)).length ≤ a + 3 := by
            simp only [List.length_append, hlen']
            omega
          rw [List.getElem?_eq_none hl] at hy
          exact absurd hy (by simp)
    · obtain ⟨P, Y', hsub, hPl, rfl⟩ :=
        npicks_keep E r (a + 3) pool Y sep st' (by omega) hnum h2
      exact Or.inr ⟨P, Y', hsub, by omega, rfl⟩

/-- **The witness, rebuilt.** If the witness without its indexes is the gates' items and a rest,
then the witness is the gates' items with an index in front of each, and the rest. -/
theorem unIdx_rebuild : ∀ (rs : List PRead) (w t : List Bytes),
    unIdx rs.length w = flat rs ++ t → ∃ idx, idx.length = rs.length ∧ w = iflat idx rs ++ t
  | [], w, t, h => ⟨[], rfl, by simpa [unIdx, iflat] using h⟩
  | r :: rs, w, t, h => by
    match w, h with
    | a :: b :: c :: d :: e :: w', h =>
      simp only [List.length_cons, unIdx, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, flat, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, h'⟩ := h
      obtain ⟨idx, hl, rfl⟩ := unIdx_rebuild rs w' t (by simpa [flat] using h')
      exact ⟨a :: idx, by simp [hl], by simp [iflat]⟩
    | [], h => simp [unIdx_nil, flat] at h
    | [_], h => simp [unIdx, unIdx_nil, flat] at h
    | [_, _], h => simp [unIdx, unIdx_nil, flat] at h
    | [_, _, _], h => simp [unIdx, unIdx_nil, flat] at h
    | [_, _, _, _], h => simp [unIdx, unIdx_nil, flat] at h

/-- The opening of gate `i` is item `5 i + 2` of the witness, counted from the top. -/
theorem iflat_H : ∀ (idx : List Bytes) (rs : List PRead) (i : ℕ) (r : PRead) (t : List Bytes),
    idx.length = rs.length → rs[i]? = some r → (iflat idx rs ++ t)[5 * i + 2]? = some r.H
  | [], [], i, r, t, _, h => by simp at h
  | a :: idx, r0 :: rs, 0, r, t, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [iflat]
  | a :: idx, r0 :: rs, i + 1, r, t, hl, h => by
    simp only [List.getElem?_cons_succ] at h
    have e : 5 * (i + 1) + 2 = (5 * i + 2) + 1 + 1 + 1 + 1 + 1 := by omega
    rw [e]
    simpa [iflat] using iflat_H idx rs i r t (by simpa using hl) h
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-! ### A commitment on top ends the run in the first gate -/

/-- **The first gate fails on a commitment.** When the gates start with an item `C` on top that is
no key, the first gate ends the run, for every stack under it: the gate's second check takes its
key `B` from the top (`front_from_any`), and `CheckSig` asks `parseKey B = some Q`. -/
theorem nfirst_gate_fails (E : Env n Ty) (gs : List PGate) (hgs : gs ≠ [])
    (hcaps : ∀ g ∈ gs, g.cap < 2 ^ 31) (C : Bytes) (hC : E.parseKey C = none)
    (S alt : List Bytes) (sep off : ℕ) :
    xrun E (pgatesProg gs) off ⟨C :: S, alt, sep⟩ = none := by
  cases hrun : xrun E (pgatesProg gs) off ⟨C :: S, alt, sep⟩ with
  | none => rfl
  | some st' =>
    exfalso
    obtain ⟨rs, rest, hstack, hgates, -⟩ := pgates_sound E gs off _ st' hcaps hrun
    cases hgates with
    | nil => exact hgs rfl
    | @cons _ _ g gs' r rs' _ hok _ =>
      simp only [flat, List.flatMap_cons, List.cons_append, List.cons.injEq] at hstack
      obtain ⟨hCB, -⟩ := hstack
      obtain ⟨_, _, _, Q, -, hQ, -⟩ := hok.2.2.2.1.2
      rw [← hCB, hC] at hQ
      exact absurd hQ (by simp)

/-- **Steps 3 and 4: a last pick below the pool ends the run in the first gate.** At the last pick
the pool has `m` entries, none of them a number and none a key, and the index names a place `k` at
or below the pool's bottom. If the pick's own test passes, the pool is still whole (`npick_from_any`).
The drops take `m - 1` items, so one commitment is on top when the gates start, and the first gate
fails (`nfirst_gate_fails`). This holds for every witness and every script after the gates. -/
theorem nlast_below_fails (E : Env n Ty) (a m : ℕ) (ha : a + 1 < 2 ^ 31) (hm : 1 ≤ m)
    (pool D R : List Bytes) (hlen : pool.length = m) (hD : a = m + D.length)
    (hkey : ∀ c ∈ pool, E.parseKey c = none) (x : Bytes) (R1 : List Bytes) (hR : R = x :: R1)
    (k : ℕ) (hk : E.numOf x = some k) (hout : m ≤ k)
    (gs : List PGate) (hgs : gs ≠ []) (hcaps : ∀ g ∈ gs, g.cap < 2 ^ 31) (rest : Prog)
    (alt : List Bytes) (sep off : ℕ) :
    xrun E (opsProg ((poolPickU a (a + 1) ++ dropOps (m - 1)).map XOp.base) ++
      (pgatesProg gs ++ rest)) off ⟨pool ++ (D ++ R), alt, sep⟩ = none := by
  rw [xrun_append, xrun_opsProg, xrunOps_base, run_append]
  dsimp only
  cases h1 : run E (poolPickU a (a + 1)) ⟨pool ++ (D ++ R), sep⟩ with
  | none => rfl
  | some st1 =>
    obtain ⟨x', R1', k', hR', hk', hcase⟩ := npick_from_any E a m ha pool D R hlen hD sep st1 h1
    rw [hR] at hR'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hR'
    rw [hk] at hk'
    obtain rfl := Option.some.inj hk'
    rcases hcase with ⟨hlt, -⟩ | ⟨-, Y, rfl⟩
    · omega
    · obtain ⟨C, hCd⟩ : ∃ C, pool.drop (m - 1) = [C] := by
        apply List.length_eq_one_iff.mp
        rw [List.length_drop]
        omega
      have hCmem : C ∈ pool := List.mem_of_mem_drop (by rw [hCd]; simp)
      have hl : (pool.take (m - 1)).length = m - 1 := by
        rw [List.length_take]
        omega
      have hsplit : pool ++ Y = pool.take (m - 1) ++ (C :: Y) := by
        rw [← List.singleton_append, ← hCd, ← List.append_assoc, List.take_append_drop]
      have hdrop := run_dropOps E (pool.take (m - 1)) (C :: Y) sep
      rw [hl, ← hsplit] at hdrop
      simp only [Option.bind_some, hdrop, Option.map_some]
      rw [xrun_append, nfirst_gate_fails E gs hgs hcaps C (hkey C hCmem)]
      rfl

/-! ### The lock without a clamp -/

/-- The lock of `p2wsh.py` without a clamp: its pool in the order in which the script pushes it,
`C_n` first and `C_1` last, its gates and the fresh key. -/
structure NPoolLock where
  pool : List Bytes
  gates : List PGate
  fresh : Bytes

/-- The pushes, the picks and the drops. -/
def NPoolLock.prefixOps (L : NPoolLock) : List Op :=
  L.pool.map Op.push ++ (npicks L.pool.length L.gates.length ++
    dropOps (L.pool.length - L.gates.length))

/-- The script of the lock. -/
def NPoolLock.prog (L : NPoolLock) : Prog :=
  opsProg (L.prefixOps.map XOp.base) ++
    (pgatesProg L.gates ++ opsProg ((tailOps Pad.none L.fresh).map XOp.base))

def NPoolLock.bytes (L : NPoolLock) : Bytes := L.prog.bytes

/-- The byte at which the first gate starts. -/
def NPoolLock.gatesOff (L : NPoolLock) : ℕ := (opsProg (L.prefixOps.map XOp.base)).bytes.length

/-- There are at most as many gates as commitments, and the numbers of the script are below
2^31. -/
def NPoolLock.Valid (L : NPoolLock) : Prop :=
  L.gates.length ≤ L.pool.length ∧ L.pool.length + 3 * L.gates.length < 2 ^ 31 ∧
    ∀ g ∈ L.gates, g.cap < 2 ^ 31

def NPoolLockAccepts (E : Env n Ty) (L : NPoolLock) (stack : List Bytes) : Prop :=
  ∃ x alt sep, xrun E L.prog 0 ⟨stack, [], 0⟩ = some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- **The lock without a clamp, from any witness.** No commitment reads as a number (`hnum`) and
none parses as a key (`hkey`). If the lock accepts a witness stack, it is the gates' items with an
index in front of each, and one last item. The hashes of the gates' openings with some rest are a
rearrangement of the pool. Every gate's conditions hold and the last item verifies under the fresh
key. This is the statement of `cpoollock_sound`, with the indexes where the builder puts them. -/
theorem npoollock_sound (E : Env n Ty) (L : NPoolLock) (hL : L.Valid)
    (hnum : ∀ c ∈ L.pool, E.numOf c = none) (hkey : ∀ c ∈ L.pool, E.parseKey c = none)
    (w : List Bytes) (hacc : NPoolLockAccepts E L w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧ idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨hgP, hnumb, hcaps⟩ := hL
  obtain ⟨x, alt, sep, hrun, hx⟩ := hacc
  unfold NPoolLock.prog at hrun
  rw [xrun_append, xrun_opsProg, xrunOps_base] at hrun
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp h1
  unfold NPoolLock.prefixOps at hs1
  rw [run_append, run_pushes, Option.bind_some, run_append] at hs1
  obtain ⟨s2, hp, hd⟩ := Option.bind_eq_some_iff.mp hs1
  have hp' : run E (npicks L.pool.length L.gates.length)
      ⟨L.pool.reverse ++ ([] ++ w), 0⟩ = some s2 := by simpa using hp
  rcases npicks_from_any E L.gates.length L.pool.length L.pool.length L.pool.reverse [] w 0 s2
      (fun c hc => hnum c (List.mem_reverse.mp hc)) (by simp) (by simp) (by omega) hp' with
    ⟨taken, left, htl, hperm, hall, rfl⟩ | ⟨P, Y, hsub, hPl, rfl⟩
  · -- every pick took a commitment
    have hleft : left.length = L.pool.length - L.gates.length := by
      have := hperm.length_eq
      simp only [List.length_append, List.length_reverse] at this
      omega
    simp only [List.nil_append] at hd
    rw [← hleft, run_dropOps] at hd
    obtain rfl := Option.some.inj hd
    rw [xrun_append] at h2
    obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rs, rest, hstack, hgates, hst2⟩ := pgates_sound E L.gates _ _ st2 hcaps h3
    simp only [Nat.zero_add] at hstack hgates
    rw [xrun_opsProg, xrunOps_base] at h4
    obtain ⟨s5, hs5, h5⟩ := Option.map_eq_some_iff.mp h4
    obtain ⟨s5stack, s5sep⟩ := s5
    simp only [XState.mk.injEq] at h5
    obtain ⟨rfl, -, rfl⟩ := h5
    obtain ⟨last, hlast, hcheck⟩ := tail_from_any E Pad.none L.fresh st2.stack st2.sep x _ hs5 hx
    have hrest : rest = [last] := by
      rw [hst2] at hlast
      exact hlast
    subst hrest
    have hlen := hgates.length
    obtain ⟨idx, hidx, hw⟩ := unIdx_rebuild rs w [last] (by rw [hlen]; exact hstack)
    have htaken : taken = rs.map fun r => E.hash160 r.H := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < L.gates.length
      · obtain ⟨H, hH, ht⟩ := hall i hi
        have hri : i < rs.length := by omega
        have hr := List.getElem?_eq_getElem hri
        have hH' := iflat_H idx rs i rs[i] [last] hidx hr
        rw [← hw, hH] at hH'
        obtain rfl := Option.some.inj hH'
        rw [ht, List.getElem?_map, hr]
        rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    refine ⟨idx, left, rs, last, st2.sep, hw, by omega, ?_, hgates, hcheck⟩
    rw [← htaken]
    exact hperm.trans (List.reverse_perm _)
  · -- some pick took an item from under the pool: a commitment is left on top after the drops
    exfalso
    have hPle : P.length ≤ L.pool.length := by
      have := hsub.length_le
      simpa using this
    obtain ⟨g0, gs, hgs⟩ : ∃ g0 gs, L.gates = g0 :: gs := by
      cases h : L.gates with
      | nil => rw [h] at hPl; simp at hPl; omega
      | cons g0 gs => exact ⟨g0, gs, rfl⟩
    obtain ⟨C, P2, hCd⟩ : ∃ C P2, P.drop (L.pool.length - L.gates.length) = C :: P2 := by
      cases h : P.drop (L.pool.length - L.gates.length) with
      | nil =>
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      | cons C P2 => exact ⟨C, P2, rfl⟩
    have hCmem : C ∈ L.pool := by
      have : C ∈ P := List.mem_of_mem_drop (by rw [hCd]; simp)
      exact List.mem_reverse.mp (hsub.subset this)
    have hl : (P.take (L.pool.length - L.gates.length)).length =
        L.pool.length - L.gates.length := by
      rw [List.length_take]
      omega
    have hsplit : P ++ Y = P.take (L.pool.length - L.gates.length) ++ (C :: (P2 ++ Y)) := by
      rw [← List.cons_append, ← hCd, ← List.append_assoc, List.take_append_drop]
    have hdrop := run_dropOps E (P.take (L.pool.length - L.gates.length)) (C :: (P2 ++ Y)) 0
    rw [hl, ← hsplit] at hdrop
    rw [hdrop] at hd
    obtain rfl := Option.some.inj hd
    rw [xrun_append] at h2
    rw [nfirst_gate_fails E L.gates (by rw [hgs]; simp) hcaps C (hkey C hCmem)] at h2
    exact absurd h2 (by simp)

/-- **The same under contracts 4 and 5.** Every commitment of the script has 20 bytes: so it is no
number (contract 4, `LongNumberContract`) and no key (contract 5, `KeyLengthContract`). -/
theorem npoollock_sound_contracts (E : Env n Ty) (hlong : LongNumberContract E)
    (hkeylen : KeyLengthContract E) (L : NPoolLock) (hL : L.Valid)
    (h20 : ∀ c ∈ L.pool, c.length = 20) (w : List Bytes) (hacc : NPoolLockAccepts E L w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧ idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh :=
  npoollock_sound E L hL (fun c hc => hlong c (by rw [h20 c hc]; omega))
    (fun c hc => hkeylen.none_20 (h20 c hc)) w hacc

/-- **A party with one spend, at the lock without a clamp.** The three cases of `pool_cases`. -/
theorem npool_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (L : NPoolLock) (hL : L.Valid)
    (hnum : ∀ c ∈ L.pool, E.numOf c = none) (hkey : ∀ c ∈ L.pool, E.parseKey c = none)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (opens shown : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ c ∈ L.pool, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hnodup : L.pool.Nodup) (hshown : shown.length = L.gates.length)
    (w : List Bytes) (hacc : NPoolLockAccepts E L w) :
    ∃ rs sepEnd, PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧
      ((∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown) ∨
       ((rs.map PRead.H).Perm shown ∧
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          L.gates rs)) := by
  obtain ⟨idx, left, rs, last, sepEnd, -, -, hperm, hgates, -⟩ :=
    npoollock_sound E L hL hnum hkey w hacc
  exact ⟨rs, sepEnd, hgates, pool_cases_core E dig L.bytes hdig hlen _ opens shown r0 τ0
    hentries hparse hnodup hshown hperm hgates⟩

/-- **The script codes of a chain in the lock without a clamp.** -/
theorem npoollock_chain_codes (E : Env n Ty) (L : NPoolLock)
    (hno : ∀ g ∈ L.gates, g.first = false) {rs : List PRead} {sepEnd : ℕ}
    (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ L.bytes.length) ∧
      ((chainPlaces 0 rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  refine chain_codes_of_run E L.bytes hno ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [NPoolLock.bytes, NPoolLock.prog, NPoolLock.gatesOff, Prog.bytes_append]
  omega

/-! ### The lock given as bytes -/

/-- **The lock without a clamp, given as bytes.** The parser reads the bytes `b` as the script of
`L`. Then `b` is that script, and every witness that the script read from `b` accepts is as
`npoollock_sound` says, under contract 3's companion `NumberBytes`, contracts 4 and 5, and the
first three contracts as every statement about a script. -/
theorem npool_bytes_sound (E : Env n Ty) (hnumb : NumberBytes E) (hlong : LongNumberContract E)
    (hkeylen : KeyLengthContract E) (L : NPoolLock) (b : Bytes) (hparse : parse b = some L.prog.norm)
    (hL : L.Valid) (h20 : ∀ c ∈ L.pool, c.length = 20) (w : List Bytes)
    (hacc : BytesAccept E b w) :
    L.bytes = b ∧ ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧
      idx.length = L.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨P, hP, x, alt, sep, hrun, hx⟩ := hacc
  rw [hparse] at hP
  obtain rfl := Option.some.inj hP
  refine ⟨parse_eq_norm_bytes hparse,
    npoollock_sound_contracts E hlong hkeylen L hL h20 w ⟨x, alt, sep, ?_, hx⟩⟩
  rw [← xrun_norm E hnumb L.prog 0]
  exact hrun

/-- **The same for a chain, with its places.** No gate has a separator in front. Then also the
`g + 1` script codes of the run are pairwise different, and gate `i` takes the places `i` and
`i + 1`. -/
theorem npool_bytes_chain (E : Env n Ty) (hnumb : NumberBytes E) (hlong : LongNumberContract E)
    (hkeylen : KeyLengthContract E) (L : NPoolLock) (b : Bytes) (hparse : parse b = some L.prog.norm)
    (hL : L.Valid) (h20 : ∀ c ∈ L.pool, c.length = 20) (hno : ∀ g ∈ L.gates, g.first = false)
    (w : List Bytes) (hacc : BytesAccept E b w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧
      idx.length = L.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh ∧
      ((chainPlaces 0 rs).map fun p => b.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) := by
  obtain ⟨hb, idx, left, rs, last, sepEnd, hw, hidx, hperm, hgates, hcheck⟩ :=
    npool_bytes_sound E hnumb hlong hkeylen L b hparse hL h20 w hacc
  obtain ⟨-, -, hcodes⟩ := npoollock_chain_codes E L hno hgates
  rw [hb] at hcodes
  exact ⟨idx, left, rs, last, sepEnd, hw, hidx, hperm, hgates, hcheck, hcodes,
    hgates.chain_at hno⟩

end Gate
