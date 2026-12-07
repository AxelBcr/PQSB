import Introspection.Compose.Basic
import Introspection.PQSB.ScriptPool

/-! The selection argument for every component of PQSB-segwit (`SegwitBridge`), from the pool
    rule (`Script.segwit_impl`), under Core's key rule; and the witness that the Favilla KEY
    writes, which the same reading gives back.

    * `segwitEntries`: the gate entries that the index items of a witness select, the pool rule
      replayed on their ranks.
    * `segwitSel`: the selection of a spend from its gate entries and its pins' entries, the
      positions at depth 0 (openings), the pins at depth 1 (tags).
    * `segwitExtAll`: the base signature that a witness holds: position `i`'s opening is item
      `grp c i + 2` at the entry that `segwitEntries` gives, pin `j`'s tag is item `grp c j + 5`
      at the entry that the pool rule takes for it (`poolRun`).
    * `segwit_bridge`: `SegwitBridge (fun env => Script.KeyLen env.sigOk) E h c (segwitExtAll ..)`
      when `0 < h`, `c ≤ h`, `h + c ≤ E` and `E + 3h + 1 < 256^3`, the side conditions of
      `segwit_impl`.
    * `segwitItems`: witness items in the layout of the lock (`p2wsh.Lock.witness`,
      `p2wsh_pins.script_of`, `pqv.c` line 514); `segwitFill`: those that the KEY writes for a
      selection, the index items the ranks of the gate entries in the pools that the pool rule
      leaves, the gate items `B`, `A`, `T` any function `gate` of the public data and the
      openings; `segwitOrderSel`: the phone's selection, an order of gate entries that the pool
      rule accepts.
    * `segwitFill_read`: `segwitExtAll` reads back what `segwitFill` writes at every selection
      of `segwitOrderSel`. `segwitExtAll_pad`: it reads back the openings of `segwitPad` (empty
      index items) at one fixed selection, whatever the layout.

    Proof of `segwit_bridge`. `segwit_impl` gives the length of the witness and `Opened`: the
    ranks of the index items replay to the entries `es` (`segwitEntries_eq`), the pins' entries
    are those that `poolRun` returns, and the hash checks are the walks of the chain, HASH160
    from depth 0 (`walk_segwit`) and RIPEMD160 from depth 1. The items read lie above the
    co-signature. -/
namespace Introspection.PQSB
open Introspection.Malleable Introspection.Malleable.Chain

/-- The gate entries of positions `0, ..., i - 1` that the witness items `g` select: the index
    item of position `j` is a rank in the pool that the pool rule leaves after the entries of
    the positions before it. -/
def segwitEntries (n c : ℕ) (g : Script.Stack) : ℕ → List (Fin n)
  | 0 => []
  | i + 1 =>
    let es := segwitEntries n c g i
    let d := ((Script.decode (g.getD (Script.grp c i) Script.empty)).getD 0).toNat
    es ++ ((Script.poolAfter c es)[d]?).toList

/-- The selection with the gate entries `es` and the pins' entries `ts`: component `i < h` is
    position `i`'s entry at depth 0 (its opening), component `h + j` is pin `j`'s entry at
    depth 1 (its tag). -/
def segwitSel {E : ℕ} (hE : 0 < E) (h c : ℕ) (es ts : List (Fin E)) : Fin (h + c) → Sel E :=
  fun i => if (i : ℕ) < h then (es.getD i ⟨0, hE⟩, 0) else (ts.getD (i - h) ⟨0, hE⟩, 1)

/-- The base signature that the witness items `g` (without the co-signature) hold: the
    selection of the entries that the index items select and of the pins' entries that the
    pool rule takes for them; component `i < h` is position `i`'s opening (item `grp c i + 2`),
    component `h + j` is pin `j`'s tag (item `grp c j + 5`). -/
def segwitExtAll {E : ℕ} (hE : 0 < E) (h c : ℕ) (g : Script.Stack) :
    (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes) :=
  let es := segwitEntries E c g h
  (segwitSel hE h c es (((Script.poolRun c 0 (List.finRange E) es).map Prod.fst).getD []),
    fun i => if (i : ℕ) < h then g.getD (Script.grp c i + 2) Script.empty
      else g.getD (Script.grp c (i - h) + 5) Script.empty)

/-- Index items whose ranks select the entries `es`, in the pools that the pool rule leaves,
    replay to `es`. -/
theorem segwitEntries_eq {n c : ℕ} (g : Script.Stack) (es : List (Fin n))
    (hr : ∀ i (hi : i < es.length), ∃ d : ℕ,
      Script.decode (g.getD (Script.grp c i) Script.empty) = some (d : ℤ) ∧
        (Script.poolAfter c (es.take i))[d]? = some es[i]) :
    segwitEntries n c g es.length = es := by
  suffices h : ∀ i ≤ es.length, segwitEntries n c g i = es.take i by
    simpa using h _ le_rfl
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨d, hd, hpd⟩ := hr i (by omega)
    simp only [segwitEntries, ih (by omega), hd, Option.getD_some, Int.toNat_natCast, hpd,
      Option.toList_some]
    exact (List.take_succ_eq_append_getElem (by omega)).symm

/-- **The selection argument for every component of PQSB-segwit**, from the pool rule: under
    Core's key rule, every witness that the lock accepts gives through `segwitExtAll` a valid
    opening of each of its `h + c` components (the openings of the positions and the tags of
    the pins). -/
theorem segwit_bridge {E h c : ℕ} (hE : 0 < E) (hh : 0 < h) (hc : c ≤ h) (hn : h + c ≤ E)
    (hD : E + 3 * h + 1 < 256 ^ 3) :
    SegwitBridge (fun env => Script.KeyLen env.sigOk) E h c (segwitExtAll hE h c) := by
  intro env hkey p pub lims hl hp g cs hacc
  subst hl
  obtain ⟨hlen, es, ts, pool, hes, hts, -, hpr, ⟨hrank, hsig, htag⟩, -⟩ :=
    Script.segwit_impl env hkey p hp pub lims hh hc hn hD _ hacc
  have hgl : g.length = 5 * lims.length + c := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hget : ∀ k, k < 5 * lims.length + c →
      (g ++ [cs]).getD k Script.empty = g.getD k Script.empty := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have hent : segwitEntries E c g lims.length = es := by
    rw [← hes]
    refine segwitEntries_eq g es fun i hi => ?_
    rw [← hget _ (by simp only [Script.grp]; omega)]
    exact hrank i hi
  have hts' : ((Script.poolRun c 0 (List.finRange E) es).map Prod.fst).getD [] = ts := by
    rw [hpr]
    rfl
  intro i
  simp only [segwitExtAll, segwitSel, hent, hts']
  split_ifs with hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← hget _ (by simp only [Script.grp]; omega)]
    refine ⟨by simp [segwitLen], ?_⟩
    rw [show segwitLen es[(i : ℕ)] - 0 = 2 from rfl, walk_segwit]
    exact hsig i (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← hget _ (by simp only [Script.grp]; omega)]
    refine ⟨by simp [segwitLen], ?_⟩
    have h1 := htag (i - lims.length) (by omega)
    simpa [walk, enc, dec, segwitTag, segwitLen, Script.ripemd160] using h1

/-! ## The witness that the KEY writes -/

/-- Witness items in the layout of `segwitLock`, top first: for position `i`, the index item
    `idx i`, `B`, the opening `op i`, `A`, `T` (`bat i`), and for a pin (`i < c`) the tag
    `op (h + i)`. -/
def segwitItems (h c : ℕ) (idx op : ℕ → Bytes) (bat : ℕ → Bytes × Bytes × Bytes) :
    Script.Stack :=
  (List.range h).flatMap fun i =>
    [idx i, (bat i).1, op i, (bat i).2.1, (bat i).2.2] ++ if i < c then [op (h + i)] else []

/-- Item `k` of group `i`, in groups of `5` items and one more for `i < c`: item `grp c i + k`
    of the whole. -/
theorem getD_flatMap_grp {c : ℕ} (f : ℕ → Script.Stack)
    (hf : ∀ i, (f i).length = 5 + if i < c then 1 else 0) {h i k : ℕ} (hi : i < h)
    (hk : k < 5 + if i < c then 1 else 0) :
    ((List.range h).flatMap f).getD (Script.grp c i + k) Script.empty =
      (f i).getD k Script.empty := by
  have hlen : ∀ j, ((List.range j).flatMap f).length = Script.grp c j := by
    intro j
    induction j with
    | zero => simp [Script.grp]
    | succ j ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        hf]
      by_cases hj : j < c <;> simp only [hj, ↓reduceIte, Script.grp] <;> omega
  have hk' : Script.grp c i + k < Script.grp c (i + 1) := by
    by_cases hic : i < c <;> simp only [hic, ↓reduceIte] at hk <;> simp only [Script.grp] <;>
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  clear hi
  induction m with
  | zero =>
    rw [Nat.add_zero, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  | succ m ih =>
    rw [show i + (m + 1) + 1 = i + m + 1 + 1 by omega, List.range_succ, List.flatMap_append,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by
        rw [hlen]; simp only [Script.grp] at hk' ⊢; omega),
      ← List.getD_eq_getElem?_getD, ih]

/-- Item `grp c i + k` of `segwitItems` is item `k` of position `i`'s group. -/
theorem segwitItems_getD {h c : ℕ} (idx op : ℕ → Bytes) (bat : ℕ → Bytes × Bytes × Bytes)
    {i k : ℕ} (hi : i < h) (hk : k < 5 + if i < c then 1 else 0) :
    (segwitItems h c idx op bat).getD (Script.grp c i + k) Script.empty =
      ([idx i, (bat i).1, op i, (bat i).2.1, (bat i).2.2] ++
        if i < c then [op (h + i)] else []).getD k Script.empty :=
  getD_flatMap_grp _ (fun j => by by_cases hj : j < c <;> simp [hj]) hi hk

/-- The index item of position `i`. -/
theorem segwitItems_idx {h c : ℕ} (idx op : ℕ → Bytes) (bat : ℕ → Bytes × Bytes × Bytes)
    {i : ℕ} (hi : i < h) :
    (segwitItems h c idx op bat).getD (Script.grp c i) Script.empty = idx i := by
  rw [← Nat.add_zero (Script.grp c i), segwitItems_getD idx op bat hi (by split <;> omega)]
  rfl

/-- `segwitExtAll` reads back the openings `op` of witness items in the layout of the lock. -/
theorem segwitExtAll_items_snd {E h c : ℕ} (hE : 0 < E) (hc : c ≤ h) (idx op : ℕ → Bytes)
    (bat : ℕ → Bytes × Bytes × Bytes) :
    (segwitExtAll hE h c (segwitItems h c idx op bat)).2 = fun i : Fin (h + c) => op i := by
  funext i
  simp only [segwitExtAll]
  split_ifs with hi
  · rw [segwitItems_getD idx op bat hi (by split <;> omega)]
    rfl
  · have hj : (i : ℕ) - h < c := by omega
    rw [segwitItems_getD idx op bat (show (i : ℕ) - h < h by omega) (k := 5) (by simp [hj])]
    simp only [hj, ↓reduceIte]
    show op (h + (i - h)) = op i
    rw [Nat.add_sub_cancel' (by omega)]

/-- The index items of the gate entries `es`: position `i`'s rank in the pool that the pool
    rule leaves after the entries of the positions before it. -/
def segwitRanks {E : ℕ} (hE : 0 < E) (c : ℕ) (es : List (Fin E)) (i : ℕ) : Bytes :=
  Script.encode ((Script.poolAfter c (es.take i)).idxOf (es.getD i ⟨0, hE⟩) : ℕ)

/-- **The honest witness is read back.** Witness items whose index items are the ranks of `h`
    gate entries `es` that the pool rule accepts: `segwitExtAll` reads back the selection of
    `es` with the pins' entries that the rule takes, and the openings. -/
theorem segwitExtAll_items {E h c : ℕ} (hE : 0 < E) (hE3 : E < 256 ^ 3) (hc : c ≤ h)
    (es : List (Fin E)) (hes : es.length = h) {r : List (Fin E) × List (Fin E)}
    (hr : Script.poolRun c 0 (List.finRange E) es = some r) (op : ℕ → Bytes)
    (bat : ℕ → Bytes × Bytes × Bytes) :
    segwitExtAll hE h c (segwitItems h c (segwitRanks hE c es) op bat) =
      (segwitSel hE h c es r.1, fun i : Fin (h + c) => op i) := by
  have hent : segwitEntries E c (segwitItems h c (segwitRanks hE c es) op bat) h = es := by
    subst hes
    refine segwitEntries_eq _ es fun i hi => ?_
    have hsplit : es = es.take i ++ es[i] :: es.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hr' := hr
    rw [hsplit, Script.poolRun_append] at hr'
    obtain ⟨r1, hr1, hr2⟩ := Option.bind_eq_some_iff.mp hr'
    obtain ⟨r2, hr2, -⟩ := Option.map_eq_some_iff.mp hr2
    have hmem : es[i] ∈ r1.2 := by
      by_contra hn
      simp [Script.poolRun, hn] at hr2
    have hpa : Script.poolAfter c (es.take i) = r1.2 := by simp [Script.poolAfter, hr1]
    have hlen : r1.2.length ≤ E := by
      have := (Script.poolRun_perm c _ 0 _ _ _ hr1).length_eq
      simp only [List.length_append, List.length_finRange] at this
      omega
    have hd : r1.2.idxOf es[i] < E :=
      lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hmem) hlen
    have hget : es.getD i ⟨0, hE⟩ = es[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    refine ⟨r1.2.idxOf es[i], ?_, ?_⟩
    · rw [segwitItems_idx _ _ _ hi, segwitRanks, hget, hpa]
      exact Script.decode_encode_nat (lt_trans hd hE3)
    · rw [hpa]
      exact List.getElem?_idxOf hmem
  have hts : ((Script.poolRun c 0 (List.finRange E) es).map Prod.fst).getD [] = r.1 := by
    rw [hr]
    rfl
  refine Prod.ext ?_ (segwitExtAll_items_snd hE hc _ op bat)
  simp only [segwitExtAll, hent, hts]

/-- The openings `s` as a function of the item number, empty past the `h + c` components. -/
def segwitOps {h c : ℕ} (s : Fin (h + c) → Bytes) (k : ℕ) : Bytes :=
  if hk : k < h + c then s ⟨k, hk⟩ else Script.empty

/-- The witness items that the KEY writes (`pqv.c`, `pqv_spend`, lines 513-516) for the
    selection `n` and the openings `s`, top first: for position `i` the rank of its entry in
    the pool that the pool rule leaves before it, `B`, its opening `s i`, `A`, `T`
    (`gate p w n s i`), and for a pin its tag `s (h + i)`. The KEY computes `T`, `A`, `B` of
    position `i` (lines 488-496) from the digests `z_i`, `z_(i+1)` of the transaction (lines
    451, 458-459), the scalar of the opening `Σ = (r, s)` (line 240) and the sign of the
    request, the only sign that passes (the cells of lines 207-209), with no other secret and
    no randomness, as `predicate.items` (`qsb2/predicate.py` lines 42-49, `p2wsh_pins.py` line
    189): so `gate` needs only `w` and the openings. -/
def segwitFill {P W : Type} {E : ℕ} (hE : 0 < E) (h c : ℕ)
    (gate : P → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (p : P) (w : W) (n : Fin (h + c) → Sel E) (s : Fin (h + c) → Bytes) : Script.Stack :=
  segwitItems h c (segwitRanks hE c (List.ofFn fun i : Fin h => (n (Fin.castAdd c i)).1))
    (segwitOps s) (gate p w n s)

/-- The phone's selection: the gate entries `ord p w` in order, at depth 0, and the pins'
    entries that the pool rule then takes, at depth 1; none when the rule refuses the order. -/
def segwitOrderSel {P W : Type} {E : ℕ} (hE : 0 < E) (h c : ℕ)
    (ord : P → W → Option (Fin h → Fin E)) (p : P) (w : W) : Option (Fin (h + c) → Sel E) :=
  (ord p w).bind fun o => (Script.poolRun c 0 (List.finRange E) (List.ofFn o)).map fun r =>
    segwitSel hE h c (List.ofFn o) r.1

/-- **`segwitExtAll` reads back the KEY's witness** at every selection of the phone. -/
theorem segwitFill_read {P W : Type} {E h c : ℕ} (hE : 0 < E) (hE3 : E < 256 ^ 3)
    (hc : c ≤ h) (ord : P → W → Option (Fin h → Fin E))
    (gate : P → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :
    ∀ p w n s, segwitOrderSel hE h c ord p w = some n →
      segwitExtAll hE h c (segwitFill hE h c gate p w n s) = (n, s) := by
  intro p w n s hn
  obtain ⟨o, -, hn⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
  have hof : (List.ofFn fun i : Fin h => (segwitSel hE h c (List.ofFn o) r.1 (Fin.castAdd c i)).1)
      = List.ofFn o := by
    refine congrArg List.ofFn (funext fun i => ?_)
    simp [segwitSel, List.getD_eq_getElem?_getD]
  simp only [segwitFill]
  rw [hof, segwitExtAll_items hE hE3 hc _ (List.length_ofFn) hr]
  refine Prod.ext rfl (funext fun i => ?_)
  simp [segwitOps]

/-- Witness items with empty index items and the openings `s`: the payloads of the simulator
    when no challenge succeeds (`segwitExtAll_pad`). -/
def segwitPad (h c : ℕ) (s : Fin (h + c) → Bytes) : Script.Stack :=
  segwitItems h c (fun _ => Script.empty) (segwitOps s)
    fun _ => (Script.empty, Script.empty, Script.empty)

/-- `segwitExtAll` reads back the openings of `segwitPad`, at the selection that it reads from
    the empty stack, for any layout with `c ≤ h`. -/
theorem segwitExtAll_pad {E h c : ℕ} (hE : 0 < E) (hc : c ≤ h) (s : Fin (h + c) → Bytes) :
    segwitExtAll hE h c (segwitPad h c s) = ((segwitExtAll hE h c []).1, s) := by
  have hent : ∀ i ≤ h, segwitEntries E c (segwitPad h c s) i = segwitEntries E c [] i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      simp only [segwitEntries]
      rw [ih (by omega), segwitPad, segwitItems_idx _ _ _ (show i < h by omega), List.getD_nil]
  refine Prod.ext ?_ ?_
  · simp only [segwitExtAll, hent h le_rfl]
  · rw [segwitPad, segwitExtAll_items_snd hE hc]
    funext i
    simp [segwitOps]

end Introspection.PQSB
