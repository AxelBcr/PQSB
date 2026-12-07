import Introspection.PQSB.ScriptBridge

/-! Definitions for the pool rule of PQSB-segwit at every position (`ScriptPool.lean`).

    * `KeyLen`: Bitcoin Core's signature check is false under a key that is not 33 or 65 bytes
      long. `ScriptBasic.lean` takes the signature checks as arbitrary functions; the theorems
      of `ScriptPool.lean` take those that obey this rule, as Core's check does.
    * `poolRun`: the pool rule (paper, `sec:pins`), as `poolRun` of `pqsb-lean/PQSB/Pins.lean`
      and `picks` of `qsb2/p2wsh_pins.py`.
    * The state of a run of `segwitLock p pub lims c` before position `j`, with the witness
      `w`: `Exact` (every variable `OP_ROLL` so far took a commitment, so the stack is the pool
      that the pool rule leaves, then the items kept for the gates, then the groups of
      positions `j, j + 1, ...` of `w`) or `Deficit` (more commitments are left than the layout
      leaves at that point, on top of the stack). The group of position `i` starts at item
      `grp c i` of `w`, top first: index, `B`, opening `Σ`, `A`, `T`, and for a pin its tag.
    * Facts used by the slices: `poolRun_append`, `poolRun_perm`, `poolRun_snoc_free`,
      `poolRun_snoc_pin` (the pool rule after one more position), `step_roll_pool` (a variable
      `OP_ROLL` over the pool), `run_drops` (the drops of the lock). -/
namespace Introspection.PQSB.Script

/-! ## Bitcoin Core's rule on public keys -/

/-- Signature checks that are false under a key of a length other than 33 or 65 bytes, as
    Bitcoin Core's are (v32.1, tag object `94f59fa4`). `OP_CHECKSIG(VERIFY)` pushes or checks
    the `fSuccess` of `EvalChecksigPreTapscript` (`src/script/interpreter.cpp` lines 1069-1092),
    which is `CheckECDSASignature` (line 349). That builds a `CPubKey` from the key and returns
    false when it is not `IsValid()` (lines 1702-1706), before any signature check; the checker
    of block validation, `CachingTransactionSignatureChecker` (`src/script/sigcache.h` lines
    64-75), overrides only `VerifyECDSASignature`, which comes after. `CPubKey::Set` keeps a
    key only when its length is `GetLen` of its first byte, 33 for `02`, `03` and 65 for `04`,
    `06`, `07`, and invalidates it otherwise; `IsValid` is `size() > 0` (`src/pubkey.h` lines
    66-73, 95-102, 191-194). The key encoding rules checked before (`CheckPubKeyEncoding`, lines
    228-236: `STRICTENC`, `WITNESS_PUBKEYTYPE`) are policy, and fail the script where they
    apply. So Core's check is such a function: a theorem that assumes `KeyLen sigOk` holds for
    Core's signature check, whatever the spender supplies. -/
def KeyLen (sigOk : ℕ → Bytes → Bytes → Bool) : Prop :=
  ∀ pc sig pub, sigOk pc sig pub = true → pub.val.length = 33 ∨ pub.val.length = 65

/-! ## The pool rule -/

section PoolRule
variable {α : Type} [DecidableEq α]

/-- The pool rule (paper, `sec:pins`, "The mechanism"; `poolRun` of `pqsb-lean/PQSB/Pins.lean`,
    the same definition; `picks` of `qsb2/p2wsh_pins.py`). `poolRun c i pool es` runs the
    positions `i, i + 1, ...` on the gate entries `es` from the pool `pool` (rank 0 on top). The
    position with entry `e` fails if `e` is not in the pool; otherwise `e`, of rank `d`, is
    taken out, and at a pinned position (`i < c`) the entry now at rank `d + i` is taken out
    too, the pin's entry, or the position fails if there is none. The result: the pins'
    entries in the order of the positions, and the pool left. -/
def poolRun (c : ℕ) : ℕ → List α → List α → Option (List α × List α)
  | _, pool, [] => some ([], pool)
  | i, pool, e :: es =>
    if e ∈ pool then
      if i < c then
        match (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? with
        | none => none
        | some t =>
          (poolRun c (i + 1) ((pool.eraseIdx (pool.idxOf e)).eraseIdx (pool.idxOf e + i)) es).map
            fun r => (t :: r.1, r.2)
      else poolRun c (i + 1) (pool.eraseIdx (pool.idxOf e)) es
    else none

theorem poolRun_nil (c i : ℕ) (pool : List α) : poolRun c i pool [] = some ([], pool) := by
  cases pool <;> rfl

/-- Running the positions of `xs ++ ys` is running those of `xs`, then those of `ys` on the
    pool left. -/
theorem poolRun_append (c : ℕ) : ∀ (xs ys : List α) (i : ℕ) (pool : List α),
    poolRun c i pool (xs ++ ys) =
      (poolRun c i pool xs).bind fun r =>
        (poolRun c (i + xs.length) r.2 ys).map fun r' => (r.1 ++ r'.1, r'.2) := by
  intro xs
  induction xs with
  | nil =>
    intro ys i pool
    rw [poolRun_nil]
    simp
  | cons e xs ih =>
    intro ys i pool
    have hlen : i + (e :: xs).length = i + 1 + xs.length := by simp; omega
    rw [hlen, List.cons_append]
    by_cases he : e ∈ pool
    · by_cases hi : i < c
      · simp only [poolRun, he, hi, ↓reduceIte]
        cases hk : (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? with
        | none => simp
        | some t =>
          simp only [ih]
          cases hr : poolRun c (i + 1)
              ((pool.eraseIdx (pool.idxOf e)).eraseIdx (pool.idxOf e + i)) xs with
          | none => simp
          | some r =>
            simp only [Option.map_some, Option.bind_some]
            cases poolRun c (i + 1 + xs.length) r.2 ys <;> simp
      · simp only [poolRun, he, hi, ↓reduceIte, ih]
    · simp [poolRun, he]

/-- A successful run takes out the gate entries and the pins' entries, and leaves the rest:
    together a rearrangement of the pool, so no entry is taken twice. -/
theorem poolRun_perm (c : ℕ) : ∀ (es : List α) (i : ℕ) (pool tags rest : List α),
    poolRun c i pool es = some (tags, rest) → (es ++ tags ++ rest).Perm pool := by
  intro es
  induction es with
  | nil =>
    intro i pool tags rest h
    rw [poolRun_nil] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp
  | cons e es ih =>
    intro i pool tags rest h
    by_cases he : e ∈ pool
    · have hd : pool.idxOf e < pool.length := List.idxOf_lt_length_iff.mpr he
      have hpe : pool.eraseIdx (pool.idxOf e) = pool.erase e :=
        (List.erase_eq_eraseIdx_of_idxOf rfl).symm
      have h3 : (e :: pool.eraseIdx (pool.idxOf e)).Perm pool := by
        rw [hpe]
        exact (List.perm_cons_erase he).symm
      by_cases hi : i < c
      · simp only [poolRun, he, hi, ↓reduceIte] at h
        cases hk : (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? with
        | none => rw [hk] at h; exact absurd h (by simp)
        | some t =>
          rw [hk] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨tags', rest'⟩, hrun, heq⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have h1 := ih _ _ _ _ hrun
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          have h2 := List.getElem_cons_eraseIdx_perm hlt
          refine List.Perm.trans ?_ h3
          simp only [List.cons_append]
          refine List.Perm.cons e ?_
          refine List.Perm.trans ?_ h2
          refine List.Perm.trans ?_ (List.Perm.cons _ h1)
          simp only [List.append_assoc, List.cons_append]
          exact List.perm_middle
      · simp only [poolRun, he, hi, ↓reduceIte] at h
        refine List.Perm.trans ?_ h3
        simp only [List.cons_append]
        exact List.Perm.cons e (ih _ _ _ _ h)
    · simp [poolRun, he] at h

theorem idxOf_getElem_of_nodup {l : List α} (hl : l.Nodup) {d : ℕ} (hd : d < l.length) :
    l.idxOf l[d] = d := by
  simpa using List.get_idxOf hl ⟨d, hd⟩

/-- The pool rule after one more position without a pin, which takes the entry of rank `d`. -/
theorem poolRun_snoc_free {c : ℕ} {l es ts pool : List α}
    (h : poolRun c 0 l es = some (ts, pool)) (hc : c ≤ es.length) (hnd : pool.Nodup) {d : ℕ}
    (hd : d < pool.length) :
    poolRun c 0 l (es ++ [pool[d]]) = some (ts, pool.eraseIdx d) := by
  rw [poolRun_append, h, Option.bind_some]
  simp [poolRun, List.getElem_mem, idxOf_getElem_of_nodup hnd hd, show ¬ es.length < c by omega]

/-- The pool rule after one more pinned position, which takes the entry of rank `d` and, as
    its pin, the entry `t` now at rank `d + i` for the position `i = es.length`. -/
theorem poolRun_snoc_pin {c : ℕ} {l es ts pool : List α}
    (h : poolRun c 0 l es = some (ts, pool)) (hc : es.length < c) (hnd : pool.Nodup) {d : ℕ}
    (hd : d < pool.length) {t : α} (ht : (pool.eraseIdx d)[d + es.length]? = some t) :
    poolRun c 0 l (es ++ [pool[d]]) =
      some (ts ++ [t], (pool.eraseIdx d).eraseIdx (d + es.length)) := by
  rw [poolRun_append, h, Option.bind_some]
  simp [poolRun, List.getElem_mem, idxOf_getElem_of_nodup hnd hd, hc, ht]

end PoolRule

/-! ## The layout of a PQSB-segwit run -/

/-- The commitments that positions `0, ..., j - 1` take out of the pool: two at a pinned
    position, one at a free one. -/
def used (c j : ℕ) : ℕ := j + min j c

/-- The first witness item of position `j`'s group, top first: five items a position (index,
    `B`, opening, `A`, `T`) and the tag of a pinned one. -/
def grp (c j : ℕ) : ℕ := 5 * j + min j c

/-- The items that positions `0, ..., j - 1` leave for their gates: `B, Σ, A, T` of each. -/
def kept (w : Stack) (c j : ℕ) : Stack :=
  (List.range j).flatMap fun i =>
    [w.getD (grp c i + 1) empty, w.getD (grp c i + 2) empty, w.getD (grp c i + 3) empty,
      w.getD (grp c i + 4) empty]

/-- The pool that the pool rule leaves after the gate entries `es`, from all `n` entries. -/
def poolAfter {n : ℕ} (c : ℕ) (es : List (Fin n)) : List (Fin n) :=
  ((poolRun c 0 (List.finRange n) es).map Prod.snd).getD []

/-- The checks of the positions with entries `es` and of the pins with entries `ts`: the index
    of position `i` is the rank `d` of `es[i]` in the pool before it, HASH160 of its opening is
    `p es[i]`, and RIPEMD160 of the tag of pin `i` is `p ts[i]`. -/
def Opened {n : ℕ} (H : Point → Answer) (p : Fin n → Bytes) (c : ℕ) (w : Stack)
    (es ts : List (Fin n)) : Prop :=
  (∀ i (hi : i < es.length), ∃ d : ℕ, decode (w.getD (grp c i) empty) = some (d : ℤ) ∧
      (poolAfter c (es.take i))[d]? = some es[i]) ∧
    (∀ i (hi : i < es.length), hash160 H (w.getD (grp c i + 2) empty) = p es[i]) ∧
    (∀ i (hi : i < ts.length), ripemd160 H (w.getD (grp c i + 5) empty) = p ts[i])

/-- The stack `s` before position `j` when every pick so far took a commitment: the pool that
    the pool rule leaves after the entries `es` (pins `ts`), the items kept for the gates, then
    the groups of positions `j, j + 1, ...` of the witness `w`; the checks so far passed. -/
def Exact {n : ℕ} (H : Point → Answer) (p : Fin n → Bytes) (c : ℕ) (w : Stack) (j : ℕ)
    (s : Stack) : Prop :=
  ∃ es ts pool : List (Fin n), es.length = j ∧ ts.length = min j c ∧ pool.Nodup ∧
    pool.length + used c j = n ∧ poolRun c 0 (List.finRange n) es = some (ts, pool) ∧
    s = pool.map p ++ kept w c j ++ w.drop (grp c j) ∧ Opened H p c w es ts

/-- The stack `s` before position `j` when more commitments are left than the layout leaves
    there: some of the `n` commitments, on top of any items. -/
def Deficit {n : ℕ} (p : Fin n → Bytes) (c j : ℕ) (s : Stack) : Prop :=
  ∃ (pool : List (Fin n)) (rest : Stack), pool.length ≤ n ∧ n < used c j + pool.length ∧
    s = pool.map p ++ rest

/-- The position of the first gate's first opcode in `segwitLock`: after the `n` pushes, the
    positions and the drops. -/
def gatePc (n c : ℕ) (lims : List ℕ) : ℕ :=
  n + ((List.range lims.length).flatMap (segwitPos n c)).length +
    (n - lims.length - c) / 2 + (n - lims.length - c) % 2

/-- The checks of the gate of a position with items `B, Σ, A, T`, its first opcode at `pc`:
    `Σ` under `A`, `T` of length `lim`, `T` under `B`, then after `OP_CODESEPARATOR` `Σ`
    under `B` and `T` under `A`. -/
def GateOk (env : Env) (pc lim : ℕ) (b σ a t : Bytes) : Prop :=
  env.sigOk (pc + 3) σ a = true ∧ t.val.length = lim ∧ env.sigOk (pc + 10) t b = true ∧
    env.sigOk (pc + 12) σ b = true ∧ env.sigOk (pc + 13) t a = true

/-! ## Facts about the layout -/

theorem length_kept (w : Stack) (c j : ℕ) : (kept w c j).length = 4 * j := by
  induction j with
  | zero => simp [kept]
  | succ j ih =>
    simp only [kept, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem kept_succ (w : Stack) (c j : ℕ) : kept w c (j + 1) = kept w c j ++
    [w.getD (grp c j + 1) empty, w.getD (grp c j + 2) empty, w.getD (grp c j + 3) empty,
      w.getD (grp c j + 4) empty] := by
  simp [kept, List.range_succ, List.flatMap_append]

/-- A list from its item `k` on, for `k` inside it. -/
theorem drop_eq_getD_cons {w : Stack} {k : ℕ} (h : k < w.length) :
    w.drop k = w.getD k empty :: w.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

theorem poolAfter_eq {n c : ℕ} {es ts pool : List (Fin n)}
    (h : poolRun c 0 (List.finRange n) es = some (ts, pool)) : poolAfter c es = pool := by
  simp [poolAfter, h]

/-- `Opened` after one more position, of entry `e`, index `d` and opening checked. -/
theorem Opened.snoc {n c : ℕ} {H : Point → Answer} {p : Fin n → Bytes} {w : Stack}
    {es ts : List (Fin n)} (ho : Opened H p c w es ts) {e : Fin n} {d : ℕ}
    (hd : decode (w.getD (grp c es.length) empty) = some (d : ℤ))
    (hpa : (poolAfter c es)[d]? = some e)
    (hh : hash160 H (w.getD (grp c es.length + 2) empty) = p e) :
    Opened H p c w (es ++ [e]) ts := by
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨fun i hi => ?_, fun i hi => ?_, h3⟩
  · rcases Nat.lt_or_ge i es.length with hlt | hge
    · obtain ⟨d', hd', hp'⟩ := h1 i hlt
      exact ⟨d', hd', by
        simpa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using hp'⟩
    · obtain rfl : i = es.length := by simp at hi; omega
      exact ⟨d, hd, by simpa using hpa⟩
  · rcases Nat.lt_or_ge i es.length with hlt | hge
    · simpa [List.getElem_append_left hlt] using h2 i hlt
    · obtain rfl : i = es.length := by simp at hi; omega
      simpa using hh

/-- `Opened` after one more pin, of entry `t`, its tag checked. -/
theorem Opened.tag {n c : ℕ} {H : Point → Answer} {p : Fin n → Bytes} {w : Stack}
    {es ts : List (Fin n)} (ho : Opened H p c w es ts) {t : Fin n}
    (ht : ripemd160 H (w.getD (grp c ts.length + 5) empty) = p t) :
    Opened H p c w es (ts ++ [t]) := by
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨h1, h2, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i ts.length with hlt | hge
  · simpa [List.getElem_append_left hlt] using h3 i hlt
  · obtain rfl : i = ts.length := by simp at hi; omega
    simpa using ht

/-! ## Facts about runs over the pool -/

/-- A variable `OP_ROLL` over the pool `pool.map p` and the items `rest`: its operand is a
    number `d ≥ 0`, and it takes the pool's entry of rank `d` or an item of `rest`. -/
theorem step_roll_pool {n : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes} {x : Bytes}
    {pool : List (Fin n)} {rest s' : Stack}
    (h : step env pc .roll (x :: (pool.map p ++ rest)) = some s') :
    ∃ d : ℕ, decode x = some (d : ℤ) ∧
      ((∃ hd : d < pool.length, s' = p pool[d] :: ((pool.eraseIdx d).map p ++ rest)) ∨
        (∃ y, pool.length ≤ d ∧ rest[d - pool.length]? = some y ∧
          s' = y :: (pool.map p ++ rest.eraseIdx (d - pool.length)))) := by
  simp only [step] at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hneg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, z = d := ⟨z.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hy ⊢
  refine ⟨d, hz, ?_⟩
  by_cases hd : d < pool.length
  · left
    refine ⟨hd, ?_⟩
    rw [List.getElem?_append_left (by simpa using hd), List.getElem?_map,
      List.getElem?_eq_getElem hd, Option.map_some, Option.some.injEq] at hy
    rw [← hy, List.eraseIdx_append_of_lt_length (by simpa using hd), List.eraseIdx_map]
  · right
    have hl : (pool.map p).length ≤ d := by simp; omega
    rw [List.getElem?_append_right hl, List.length_map] at hy
    exact ⟨y, by omega, hy, by rw [List.eraseIdx_append_of_length_le hl, List.length_map]⟩

/-- `k` times `OP_2DROP` on a stack of at least `2k` items. -/
theorem run_twoDrops (env : Env) (pc : ℕ) : ∀ (k : ℕ) (s : Stack), 2 * k ≤ s.length →
    run env pc (List.replicate k .twoDrop) s = some (s.drop (2 * k))
  | 0, s, _ => by simp [run]
  | k + 1, x :: y :: s, h => by
    rw [List.replicate_succ, run_cons]
    simp only [step, Option.bind_some, List.length_cons] at h ⊢
    rw [run_twoDrops env (pc + 1) k s (by omega), show 2 * (k + 1) = 2 * k + 2 by ring]
    rfl
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp only [List.length_singleton] at h; omega

/-- The drops of `segwitLock`, `m / 2` times `OP_2DROP` then `m % 2` times `OP_DROP`, remove
    the top `m` items of a stack of at least `m`. -/
theorem run_drops (env : Env) (pc m : ℕ) (s : Stack) (hm : m ≤ s.length) :
    run env pc (List.replicate (m / 2) .twoDrop ++ List.replicate (m % 2) .drop) s =
      some (s.drop m) := by
  rw [run_append, run_twoDrops env pc (m / 2) s (by omega), Option.bind_some]
  rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
  · rw [h2, List.replicate_zero]
    simp only [run, Option.some.injEq]
    congr 1
    omega
  · rw [h2]
    have hl : 2 * (m / 2) < s.length := by omega
    obtain ⟨x, r, hr⟩ : ∃ x r, s.drop (2 * (m / 2)) = x :: r := by
      cases hs : s.drop (2 * (m / 2)) with
      | nil => simp at hs; omega
      | cons x r => exact ⟨x, r, rfl⟩
    rw [hr]
    simp only [List.replicate_one, run, step, Option.bind_some]
    have : s.drop m = (s.drop (2 * (m / 2))).drop 1 := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [this, hr]
    rfl

end Introspection.PQSB.Script
