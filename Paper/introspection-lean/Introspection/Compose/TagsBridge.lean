import Introspection.Compose.PoolBasic
import Introspection.PQSB.TagsPool

/-! The lock with tags (`Script.tagsLock`, `qsb2/p2wsh_tags.py`) as a `PoolLock` (`tagsPool`),
    its reading, its witness and the signer's count, with the facts that `PoolLock` asks for.

    * `tagsExtAll`: the base signature that a witness holds (without the co-signature): the
      entries that the rule takes, replayed on the numbers of the witness (`tagRun` on `wnum`),
      as a selection (positions at depth 0, the groups' tags at depth 1, `segwitSel`), position
      `i`'s opening (item `5i + 2`) and group `j`'s tag (item `5h + c - 1 - j`).
    * `tagNums`: the numbers of the positions for the entries `es` (by position) and `ts` (by
      group): replay of the events, position `p`'s number the rank of `es[p]` in the pool before
      its lookup plus the numbers above the pool (`p2wsh_tags.run`'s `w`).
    * `tagsItems`: witness items in the layout of `TagLock.witness`, top first: for position `i`
      the number, `B`, the opening, `A`, `T`, then the tags, group `c - 1` first.
    * `tagsPool hE L h c pub lims aim`: the pool lock, with the signer's tags `aim` (any choice
      that the rule accepts, `p2wsh_tags.solve_tags` among them).
    * `tagPairCount L h c G Tg`: what `p2wsh_tags.arrangements` counts and the signer caps
      (`TagLock.witness` refuses a spend above the level's cap): the pairs of an order of the
      openings `G` and an aim of distinct tags among `Tg` that the rule accepts.

    The facts: `tags_impl_pool` (`Impl`, from `Script.tags_impl` and `tagRun_congr`),
    `tags_aimOk`, `tags_reads` (the rule replayed on `tagNums` takes `es` and `ts` back, since
    every position is looked up once), `tags_pads`, `tags_orderCount_le` (an order has its
    pair, so orders are at most pairs). -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain

/-- The base signature that a witness of the lock with tags holds. -/
def tagsExtAll {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (h c : ℕ) (g : Script.Stack) :
    (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes) :=
  let r := (Script.tagRun (Script.wnum g) L.plan (List.finRange E)).getD ([], [], [])
  (segwitSel hE h c r.1 r.2.1, fun i =>
    if (i : ℕ) < h then g.getD (5 * i + 2) Script.empty
    else g.getD (5 * h + (c - 1 - (i - h))) Script.empty)

/-- The numbers of the lookups of the steps from the pool `pool`, for the entries `es` (by
    position) and `ts` (by group), `d` for a missing one. -/
def tagNumsAux {α : Type} [DecidableEq α] (es ts : List α) (d : α) :
    List Script.TStep → List α → List (ℕ × ℤ)
  | [], _ => []
  | .tag g _ _ _ :: sts, pool => tagNumsAux es ts d sts (pool.erase (ts.getD g d))
  | .look p a :: sts, pool =>
    (p, ((pool.idxOf (es.getD p d) + a : ℕ) : ℤ)) ::
      tagNumsAux es ts d sts (pool.erase (es.getD p d))
  | .free p a :: sts, pool =>
    (p, ((pool.idxOf (es.getD p d) + a : ℕ) : ℤ)) ::
      tagNumsAux es ts d sts (pool.erase (es.getD p d))

/-- The number of position `i` for the entries `es` and `ts`. -/
def tagNums {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (es ts : List (Fin E)) (i : ℕ) : ℤ :=
  ((tagNumsAux es ts ⟨0, hE⟩ L.plan (List.finRange E)).lookup i).getD 0

/-- Witness items in the layout of the lock with tags, top first: for position `i` the number
    item `idx i`, `B`, the opening `op i`, `A`, `T` (`bat i`), then the tags `op (h + j)`, group
    `c - 1` first. -/
def tagsItems (h c : ℕ) (idx op : ℕ → Bytes) (bat : ℕ → Bytes × Bytes × Bytes) :
    Script.Stack :=
  (List.range h).flatMap (fun i => [idx i, (bat i).1, op i, (bat i).2.1, (bat i).2.2]) ++
    (List.range c).reverse.map fun j => op (h + j)

/-- The lock with tags as a pool lock, with the signer's tags `aim`. -/
def tagsPool {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (h c : ℕ) (pub : Bytes)
    (lims : List ℕ) (aim : List (Fin E) → Option (List (Fin E))) : PoolLock E h c where
  lock p := Script.tagsLock p pub lims L
  g0 := Script.tagsGatePc E L
  item i := 5 * i
  rule es ts := ∃ v pool, Script.tagRun v L.plan (List.finRange E) = some (es, ts, pool)
  aim := aim
  ext := tagsExtAll hE L h c
  fill n s bat :=
    tagsItems h c (fun i => Script.encode (tagNums hE L
      (List.ofFn fun j : Fin h => (n (Fin.castAdd c j)).1)
      (List.ofFn fun j : Fin c => (n (Fin.natAdd h j)).1) i)) (segwitOps s) bat
  pad s := tagsItems h c (fun _ => Script.empty) (segwitOps s)
    fun _ => (Script.empty, Script.empty, Script.empty)

/-- The pairs of an order of the openings `G` and an aim of distinct tags among `Tg` that the
    rule accepts (`p2wsh_tags.arrangements`). -/
noncomputable def tagPairCount {E : ℕ} (L : Script.TagLayout) (h c : ℕ)
    (G Tg : Finset (Fin E)) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : (Fin h → Fin E) × (Fin c → Fin E) =>
    Function.Injective x.1 ∧ Finset.univ.image x.1 = G ∧ Function.Injective x.2 ∧
      (∀ j, x.2 j ∈ Tg) ∧ ∃ v pool, Script.tagRun v L.plan (List.finRange E) =
        some (List.ofFn x.1, List.ofFn x.2, pool)).card

/-- The signer's tags are accepted by the rule. -/
def TagsAimOk {E : ℕ} (L : Script.TagLayout) (h : ℕ)
    (aim : List (Fin E) → Option (List (Fin E))) : Prop :=
  ∀ (es : Fin h → Fin E) ts, aim (List.ofFn es) = some ts →
    ∃ v pool, Script.tagRun v L.plan (List.finRange E) = some (List.ofFn es, ts, pool)

/-! ## The facts -/

/-- The positions that the steps of a layout with `L.Ok` read are positions of the layout. -/
private theorem reads_lt {L : Script.TagLayout} (hL : L.Ok) :
    ∀ st ∈ L.plan, ∀ q ∈ st.reads, q < L.h := by
  have h2 := hL.2
  simp only [List.all_eq_true, decide_eq_true_eq] at h2
  exact h2

/-- The groups of `tagsItems`, five items for each position. -/
private theorem tagsItems_flat_length (h : ℕ) (f : ℕ → Script.Stack)
    (hf : ∀ i, (f i).length = 5) : ((List.range h).flatMap f).length = 5 * h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      hf]
    omega

/-- Item `5 i + k` of `tagsItems` is item `k` of position `i`'s group. -/
private theorem tagsItems_getD {h c : ℕ} (idx op : ℕ → Bytes) (bat : ℕ → Bytes × Bytes × Bytes)
    {i k : ℕ} (hi : i < h) (hk : k < 5) :
    (tagsItems h c idx op bat).getD (5 * i + k) Script.empty =
      [idx i, (bat i).1, op i, (bat i).2.1, (bat i).2.2].getD k Script.empty := by
  have hg := getD_flatMap_grp (c := 0)
    (fun i => [idx i, (bat i).1, op i, (bat i).2.1, (bat i).2.2]) (fun _ => by simp) hi
    (k := k) (by simpa using hk)
  simp only [Script.grp, Nat.min_zero, Nat.add_zero] at hg
  rw [tagsItems, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
    rw [tagsItems_flat_length h _ fun _ => rfl]; omega), ← List.getD_eq_getElem?_getD, hg]

/-- Item `5 h + (c - 1 - j)` of `tagsItems` is group `j`'s tag. -/
private theorem tagsItems_tag {h c : ℕ} (idx op : ℕ → Bytes) (bat : ℕ → Bytes × Bytes × Bytes)
    {j : ℕ} (hj : j < c) :
    (tagsItems h c idx op bat).getD (5 * h + (c - 1 - j)) Script.empty = op (h + j) := by
  rw [tagsItems, List.getD_eq_getElem?_getD, List.getElem?_append_right (by
    rw [tagsItems_flat_length h _ fun _ => rfl]; omega), tagsItems_flat_length h _ fun _ => rfl,
    Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_reverse (by rw [List.length_range]; omega), List.length_range,
    show c - 1 - (c - 1 - j) = j by omega, List.getElem?_range hj]
  rfl

/-- `tagsExtAll` reads back the openings and the tags of `tagsItems`. -/
private theorem tagsExtAll_items_snd {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) {h c : ℕ}
    (idx : ℕ → Bytes) (s : Fin (h + c) → Bytes) (bat : ℕ → Bytes × Bytes × Bytes) :
    (tagsExtAll hE L h c (tagsItems h c idx (segwitOps s) bat)).2 = s := by
  funext i
  simp only [tagsExtAll]
  split_ifs with hi
  · rw [tagsItems_getD idx _ bat hi (by norm_num)]
    simp [segwitOps]
  · rw [tagsItems_tag idx _ bat (show (i : ℕ) - h < c by omega), Nat.add_sub_cancel' (by omega)]
    simp [segwitOps]

/-- The number of position `q < h` in `tagsItems`. -/
private theorem wnum_tagsItems {h c : ℕ} (idx op : ℕ → Bytes)
    (bat : ℕ → Bytes × Bytes × Bytes) {q : ℕ} (hq : q < h) :
    Script.wnum (tagsItems h c idx op bat) q = (Script.decode (idx q)).getD 0 := by
  rw [Script.wnum, ← Nat.add_zero (5 * q), tagsItems_getD idx op bat hq (by norm_num)]
  rfl

/-- The fetches leave the positions and groups done. -/
private theorem fetchState_pos_grp : ∀ (qs : List ℕ) (σ : Script.TState),
    (Script.fetchState qs σ).pos = σ.pos ∧ (Script.fetchState qs σ).grp = σ.grp
  | [], _ => ⟨rfl, rfl⟩
  | _ :: qs, _ => fetchState_pos_grp qs _

/-- A list of length `c` read at `0, ..., c - 1`. -/
private theorem ofFn_getD {α : Type} {c : ℕ} (l : List α) (hl : l.length = c) (d : α) :
    List.ofFn (fun j : Fin c => l.getD j d) = l := by
  subst hl
  refine List.ext_getElem (by simp) fun k _ _ => ?_
  simp [List.getD_eq_getElem?_getD]

/-- The replay of `tagNumsAux` on the entries `es`, `ts` that a run of the rule on the numbers
    `v` takes from a pool of distinct entries, for steps with `okFrom` from `σ`: every position
    from `σ.pos` on has a number in the replay, `v`'s, a natural below `N + 5h + c`. -/
private theorem tagNumsAux_lookup {α : Type} [DecidableEq α] {h c : ℕ} (v : ℕ → ℤ)
    (es ts : List α) (d : α) (N : ℕ) :
    ∀ (sts : List Script.TStep) (σ : Script.TState) (pool es' ts' rest : List α),
      Script.okFrom h c sts σ = true → Script.tagRun v sts pool = some (es', ts', rest) →
      pool.Nodup → pool.length ≤ N → es.drop σ.pos = es' → ts.drop σ.grp = ts' →
      ∀ q, σ.pos ≤ q → q < h → ∃ m : ℕ,
        (tagNumsAux es ts d sts pool).lookup q = some (m : ℤ) ∧ m < N + 5 * h + c ∧ v q = m
  | [], σ, _, _, _, _, hok, _, _, _, _, _, q, hq, hqh => by
    simp only [Script.okFrom, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨-, hp⟩, -⟩, -⟩ := hok
    omega
  | .tag g qs j a :: sts, σ, pool, es', ts', rest, hok, hrun, hnd, hlen, hes, hts, q, hq, hqh => by
    simp only [Script.okFrom, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨-, hst⟩, hrest⟩ := hok
    have hg : g = σ.grp := by
      simp only [Script.stepOk, Bool.and_eq_true, beq_iff_eq] at hst
      exact hst.1.1.1.1.1
    simp only [Script.tagRun] at hrun
    obtain ⟨⟨x, pool'⟩, htake, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨es'', ts'', rest'⟩, hrun', heq⟩ := Option.map_eq_some_iff.mp hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨r, -, hr, hx, hpool⟩ := Script.takeAt_eq_some.mp htake
    have hxt : ts.getD g d = x := by
      have h0 : (ts.drop σ.grp)[0]? = some x := by rw [hts]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      rw [List.getD_eq_getElem?_getD, hg, h0, Option.getD_some]
    have her : pool.erase x = pool' := by rw [← hx, hnd.erase_getElem r hr, hpool]
    obtain ⟨hfp, hfg⟩ := fetchState_pos_grp qs σ
    have ih := tagNumsAux_lookup v es ts d N sts (σ.next (.tag g qs j a)) pool' es'' ts'' rest'
      hrest hrun' (her ▸ hnd.erase x) (her ▸ List.length_erase_le.trans hlen)
      (by show es.drop (Script.fetchState qs σ).pos = es''; rw [hfp]; exact hes)
      (by
        show ts.drop ((Script.fetchState qs σ).grp + 1) = ts''
        rw [hfg, ← List.tail_drop, hts]
        rfl)
      q (by show (Script.fetchState qs σ).pos ≤ q; omega) hqh
    simp only [tagNumsAux, hxt, her]
    exact ih
  | .look p a :: sts, σ, pool, es', ts', rest, hok, hrun, hnd, hlen, hes, hts, q, hq, hqh => by
    simp only [Script.okFrom, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hst⟩, hrest⟩ := hok
    simp only [Script.stepOk, Bool.and_eq_true, beq_iff_eq] at hst
    obtain ⟨⟨⟨hp, -⟩, ha⟩, -⟩ := hst
    simp only [Script.tagRun] at hrun
    obtain ⟨⟨x, pool'⟩, htake, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨es'', ts'', rest'⟩, hrun', heq⟩ := Option.map_eq_some_iff.mp hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨r, hvr, hr, hx, hpool⟩ := Script.takeAt_eq_some.mp htake
    have hxe : es.getD p d = x := by
      have h0 : (es.drop σ.pos)[0]? = some x := by rw [hes]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      rw [List.getD_eq_getElem?_getD, hp, h0, Option.getD_some]
    have hix : List.idxOf x pool = r := by rw [← hx]; exact hnd.idxOf_getElem r hr
    have her : pool.erase x = pool' := by rw [← hx, hnd.erase_getElem r hr, hpool]
    simp only [tagNumsAux, hxe, hix, her]
    by_cases hqp : q = p
    · subst hqp
      exact ⟨r + a, by simp, by omega, by push_cast; omega⟩
    · obtain ⟨m, hm, hmN, hvm⟩ := tagNumsAux_lookup v es ts d N sts _ pool' _ _ _ hrest hrun'
        (her ▸ hnd.erase x) (her ▸ List.length_erase_le.trans hlen)
        (by show es.drop (σ.pos + 1) = es''; rw [← List.tail_drop, hes]; rfl) hts q
        (by show σ.pos + 1 ≤ q; omega) hqh
      have hb : (q == p) = false := by simpa using hqp
      refine ⟨m, ?_, hmN, hvm⟩
      rw [List.lookup_cons, hb]
      exact hm
  | .free p a :: sts, σ, pool, es', ts', rest, hok, hrun, hnd, hlen, hes, hts, q, hq, hqh => by
    simp only [Script.okFrom, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hst⟩, hrest⟩ := hok
    simp only [Script.stepOk, Bool.and_eq_true, beq_iff_eq] at hst
    obtain ⟨⟨⟨⟨hp, -⟩, -⟩, ha⟩, -⟩ := hst
    simp only [Script.tagRun] at hrun
    obtain ⟨⟨x, pool'⟩, htake, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨es'', ts'', rest'⟩, hrun', heq⟩ := Option.map_eq_some_iff.mp hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨r, hvr, hr, hx, hpool⟩ := Script.takeAt_eq_some.mp htake
    have hxe : es.getD p d = x := by
      have h0 : (es.drop σ.pos)[0]? = some x := by rw [hes]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      rw [List.getD_eq_getElem?_getD, hp, h0, Option.getD_some]
    have hix : List.idxOf x pool = r := by rw [← hx]; exact hnd.idxOf_getElem r hr
    have her : pool.erase x = pool' := by rw [← hx, hnd.erase_getElem r hr, hpool]
    simp only [tagNumsAux, hxe, hix, her]
    by_cases hqp : q = p
    · subst hqp
      exact ⟨r + a, by simp, by omega, by push_cast; omega⟩
    · obtain ⟨m, hm, hmN, hvm⟩ := tagNumsAux_lookup v es ts d N sts _ pool' _ _ _ hrest hrun'
        (her ▸ hnd.erase x) (her ▸ List.length_erase_le.trans hlen)
        (by show es.drop (σ.pos + 1) = es''; rw [← List.tail_drop, hes]; rfl) hts q
        (by show σ.pos + 1 ≤ q; omega) hqh
      have hb : (q == p) = false := by simpa using hqp
      refine ⟨m, ?_, hmN, hvm⟩
      rw [List.lookup_cons, hb]
      exact hm

theorem tags_impl_pool {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (hL : L.Ok) (h c : ℕ)
    (hLh : L.h = h) (hLc : L.c = c) (hh : 0 < h) (hn : h + c ≤ E)
    (hD : E + 5 * h + c + 2 < 256 ^ 3) (pub : Bytes) (lims : List ℕ) (hl : lims.length = h)
    (aim : List (Fin E) → Option (List (Fin E))) :
    (tagsPool hE L h c pub lims aim).Impl hE lims := by
  subst hLh hLc
  intro env hkey p hp g cs hacc
  obtain ⟨hlen, es, ts, pool, hes, hts, hnd, hrule, hop, htag, hgate, -⟩ :=
    Script.tags_impl env hkey p hp pub lims L hL hl hh hn hD (g ++ [cs]) hacc
  have hgl : g.length = 5 * L.h + L.c := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hget : ∀ k, k < 5 * L.h + L.c →
      (g ++ [cs]).getD k Script.empty = g.getD k Script.empty := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have hr : Script.tagRun (Script.wnum g) L.plan (List.finRange E) = some (es, ts, pool) := by
    rw [← hrule]
    refine Script.tagRun_congr _ _ fun st hst q hq => ?_
    have := reads_lt hL st hst q hq
    rw [Script.wnum, Script.wnum, hget (5 * q) (by omega)]
  have hd : ∀ (l : List (Fin E)) (i : ℕ) (hi : i < l.length), l.getD i ⟨0, hE⟩ = l[i] :=
    fun l i hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  dsimp only [tagsPool]
  refine ⟨hgl, es, ts, hes, hts, hnd, ⟨_, pool, hrule⟩, by simp only [tagsExtAll, hr,
    Option.getD_some], fun i => ?_, fun j => ?_, fun i hi => ?_⟩
  · simp only [tagsExtAll, Fin.val_castAdd, i.isLt, ↓reduceIte, true_and]
    rw [← hget (5 * i + 2) (by omega), hd es i (by omega)]
    exact hop i (by omega)
  · simp only [tagsExtAll, Fin.val_natAdd, Nat.add_sub_cancel_left,
      show ¬ (L.h + (j : ℕ) < L.h) by omega, ↓reduceIte]
    rw [← hget (5 * L.h + (L.c - 1 - j)) (by omega), hd ts j (by omega)]
    exact htag j (by omega)
  · have := hgate i hi
    rw [hget (5 * i + 1) (by omega), hget (5 * i + 2) (by omega), hget (5 * i + 3) (by omega),
      hget (5 * i + 4) (by omega)] at this
    exact this

theorem tags_aimOk {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (h c : ℕ) (hLc : L.c = c)
    (pub : Bytes) (lims : List ℕ) (aim : List (Fin E) → Option (List (Fin E)))
    (haim : TagsAimOk L h aim) : (tagsPool hE L h c pub lims aim).AimOk := by
  intro es ts hts
  obtain ⟨v, pool, hv⟩ := haim es ts hts
  exact ⟨by rw [← hLc]; exact (Script.tagRun_length v L.plan _ _ _ _ hv).2, v, pool, hv⟩

theorem tags_reads {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (hL : L.Ok) (h c : ℕ)
    (hLh : L.h = h) (hLc : L.c = c) (hE3 : E + 5 * h + c < 256 ^ 3) (pub : Bytes)
    (lims : List ℕ) (aim : List (Fin E) → Option (List (Fin E))) (haim : TagsAimOk L h aim) :
    (tagsPool hE L h c pub lims aim).Reads hE := by
  subst hLh hLc
  intro es ts hts s bat
  obtain ⟨v, pool, hv⟩ := haim es ts hts
  have htl : ts.length = L.c := (Script.tagRun_length v L.plan _ _ _ _ hv).2
  have h1 : (List.ofFn fun j : Fin L.h =>
      (segwitSel hE L.h L.c (List.ofFn es) ts (Fin.castAdd L.c j)).1) = List.ofFn es := by
    refine congrArg List.ofFn (funext fun j => ?_)
    simp [segwitSel, List.getD_eq_getElem?_getD]
  have h2 : (List.ofFn fun j : Fin L.c =>
      (segwitSel hE L.h L.c (List.ofFn es) ts (Fin.natAdd L.h j)).1) = ts := by
    rw [← ofFn_getD ts htl ⟨0, hE⟩]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp [segwitSel]
  dsimp only [tagsPool]
  rw [h1, h2]
  have hr : Script.tagRun (Script.wnum (tagsItems L.h L.c
      (fun i => Script.encode (tagNums hE L (List.ofFn es) ts i)) (segwitOps s) bat)) L.plan
      (List.finRange E) = some (List.ofFn es, ts, pool) := by
    rw [← hv]
    refine Script.tagRun_congr _ _ fun st hst q hq => ?_
    have hqh := reads_lt hL st hst q hq
    obtain ⟨m, hm, hmE, hvm⟩ := tagNumsAux_lookup v (List.ofFn es) ts ⟨0, hE⟩ E L.plan L.start
      _ _ _ _ hL.1 hv (List.nodup_finRange E) (by simp) List.drop_zero List.drop_zero q
      (Nat.zero_le q) hqh
    rw [wnum_tagsItems _ _ _ hqh, tagNums, hm, Option.getD_some,
      Script.decode_encode_nat (by omega), Option.getD_some, hvm]
  refine Prod.ext ?_ (tagsExtAll_items_snd hE L _ s bat)
  simp only [tagsExtAll, hr, Option.getD_some]

theorem tags_pads {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (hL : L.Ok) (h c : ℕ)
    (hLh : L.h = h) (pub : Bytes) (lims : List ℕ) (aim : List (Fin E) → Option (List (Fin E))) :
    (tagsPool hE L h c pub lims aim).Pads := by
  subst hLh
  intro s
  dsimp only [tagsPool]
  refine Prod.ext ?_ (tagsExtAll_items_snd hE L _ s _)
  have hr : Script.tagRun (Script.wnum (tagsItems L.h c (fun _ => Script.empty) (segwitOps s)
      fun _ => (Script.empty, Script.empty, Script.empty))) L.plan (List.finRange E) =
      Script.tagRun (Script.wnum []) L.plan (List.finRange E) :=
    Script.tagRun_congr _ _ fun st hst q hq => by
      rw [wnum_tagsItems _ _ _ (reads_lt hL st hst q hq)]
      simp [Script.wnum]
  simp only [tagsExtAll, hr]

theorem tags_orderCount_le {E : ℕ} (hE : 0 < E) (L : Script.TagLayout) (h c : ℕ)
    (hLc : L.c = c) (pub : Bytes) (lims : List ℕ) (aim : List (Fin E) → Option (List (Fin E)))
    (G Tg : Finset (Fin E)) :
    orderCount (tagsPool hE L h c pub lims aim) G Tg ≤ tagPairCount L h c G Tg := by
  classical
  subst hLc
  unfold orderCount tagPairCount
  refine Finset.card_le_card_of_injOn (fun f => (f, if hx : ∃ ts,
      (tagsPool hE L h L.c pub lims aim).rule (List.ofFn f) ts ∧ ∀ t ∈ ts, t ∈ Tg
    then fun j => hx.choose.getD j ⟨0, hE⟩ else fun _ => ⟨0, hE⟩)) (fun f hf => ?_)
    fun _ _ _ _ heq => congrArg Prod.fst heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  obtain ⟨hinj, himg, hx⟩ := hf
  rw [dite_eq_left hx]
  obtain ⟨⟨v, pool, hv⟩, hTg⟩ := hx.choose_spec
  have htl : hx.choose.length = L.c := (Script.tagRun_length v L.plan _ _ _ _ hv).2
  have hnd : (List.ofFn f ++ hx.choose ++ pool).Nodup :=
    (Script.tagRun_perm v L.plan _ _ _ _ hv).nodup_iff.mpr (List.nodup_finRange E)
  have hof := ofFn_getD hx.choose htl ⟨0, hE⟩
  refine ⟨hinj, himg, ?_, fun j => hTg _ ?_, v, pool, by rw [hof]; exact hv⟩
  · rw [← List.nodup_ofFn, hof]
    exact List.Nodup.sublist (List.sublist_append_right (List.ofFn f) _)
      (List.Nodup.sublist (List.sublist_append_left _ pool) hnd)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _

end Introspection.PQSB
