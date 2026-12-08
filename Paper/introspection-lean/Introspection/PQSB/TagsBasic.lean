import Introspection.PQSB.ScriptPoolBasic

/-! The P2WSH lock with tags over groups (`qsb2/p2wsh_tags.py`, the lock a new SegWit vault
    gets; paper, `sec:pqsb-segwit`, "multi-position pins"): definitions.

    A layout (`TagLayout`, `p2wsh_tags.LEVELS`) is a schedule of events and a join digit for
    each group. `tag g` checks group `g`'s tag (`A`, `B`, `C` for `g = 0, 1, 2`): the numbers of
    the group's positions are fetched by fixed `OP_ROLL`s and joined (`2`: `|w0 - w1|`, `3`:
    `w0 + w1 - w2`, `4`: `w0 - w1 + w2`, over the copies in copy order, copy 0 the group's last
    lookup), the joined number takes the tag's commitment out of the pool by a variable
    `OP_ROLL`, and RIPEMD160 of the tag item must be that commitment. `look` takes the
    commitment of the position whose number is on top (a copy of its group) and checks HASH160
    of its opening; `free` fetches its own number first. Positions are numbered by the order of
    their lookups.

    * `TagLayout.plan`: `p2wsh_tags.events` with the copies of each group resolved (`TStep`).
    * `tagLabels`: the witness items under the pool, top first (`TagLock.witness`): position
      `i`'s number `idx i`, `B`, the opening `H`, `A`, `T`, then the tags, group `c - 1` first.
      With the co-signature under them, `5h + c + 1` items.
    * `tagsLock p pub lims L`: `p2wsh_tags.script_of(coms, pub, limits, sched, joins)`, the
      pushes of the `n` commitments, the events (`tagsSel`, computed by the same model of the
      stack as `script_of`: `TState`, `stepOps`), the drops of the `n - h - c` commitments
      left, the gates of `segwitLock` and `<pub> OP_CHECKSIG`.
    * `tagRun`: the pool rule in depth form (`p2wsh_tags.run`): a lookup of position `p` takes
      the entry of rank `v p - a` of the pool, a tag the entry of rank `J - a`, `J` the join of
      its group's numbers, `a` the numbers above the pool at that `OP_ROLL`; a negative or too
      large rank fails, as the script's `OP_ROLL` does. Numbers are integers (`wnum`).
    * `TExact`, `TDeficit`: the state of a run between events (`TagsPool.lean`).
    * `TagLayout.Ok`: the checks that the selection argument needs, decided for each layout:
      every fixed `OP_ROLL` reaches below the pool whatever the witness (the place of its label
      among the items left is at least the number of commitments taken), a lookup's number is
      on top, a join has its numbers, the counts above the pool are the rule's.
    * `L422`, `L224`, `L424`: the three layouts of `LEVELS` (`AllBlCllllf 422`,
      `AlBllCllllf 224`, `AllBlClllllf 424`), each `Ok` (`L422_ok`, ...). -/
namespace Introspection.PQSB.Script

/-! ## Layouts -/

/-- An event of a schedule: `tag g`, group `g`'s tag check (`A`, `B`, `C`, `D`); `look`, a
    lookup of the group whose copy is on top (`l`); `free`, a lookup with its own number
    (`f`). -/
inductive TEv
  | tag (g : ℕ)
  | look
  | free
  deriving DecidableEq

/-- A layout of the lock with tags: the schedule and the join digit (`2`, `3` or `4`) of each
    group (`p2wsh_tags.LEVELS`). -/
structure TagLayout where
  sched : List TEv
  joins : List ℕ
  deriving DecidableEq

/-- The positions of group `g`: two for the join `2`, three for the others. -/
def TagLayout.size (L : TagLayout) (g : ℕ) : ℕ := if L.joins.getD g 0 = 2 then 2 else 3

/-- `events`' first pass: for each event its kind, group, copy, the numbers left above the pool
    and its position, from the copies `st` above the pool (group and copy, top first) and the
    next position. A lookup with no copy above ends the list (`TagLayout.Ok` fails then). -/
def rawEvents (size : ℕ → ℕ) : List TEv → List (ℕ × ℕ) → ℕ → List (TEv × ℕ × ℕ × ℕ × ℕ)
  | [], _, _ => []
  | .tag g :: s, st, pos =>
    let st' := ((List.range (size g)).reverse.map fun j => (g, j)) ++ st
    (.tag g, g, 0, st'.length, 0) :: rawEvents size s st' pos
  | .look :: s, st, pos =>
    match st with
    | (g, j) :: st' => (.look, g, j, st'.length, pos) :: rawEvents size s st' (pos + 1)
    | [] => []
  | .free :: s, st, pos => (.free, 0, 0, st.length, pos) :: rawEvents size s st (pos + 1)

/-- The position of copy `j` of group `g`: its lookup's. -/
def copyPos (r : List (TEv × ℕ × ℕ × ℕ × ℕ)) (g j : ℕ) : ℕ :=
  ((r.find? fun e => e.1 == .look && e.2.1 == g && e.2.2.1 == j).map fun e => e.2.2.2.2).getD 0

/-- A resolved event: `tag g qs j a`, group `g`'s tag over the numbers of the positions `qs`
    (copy order), join digit `j`, `a` numbers above the pool at its variable `OP_ROLL`;
    `look p a`, position `p`'s lookup, its number on top; `free p a`, position `p`'s lookup
    that fetches its number; `a` the numbers left above the pool under the operand. -/
inductive TStep
  | tag (g : ℕ) (qs : List ℕ) (j a : ℕ)
  | look (p a : ℕ)
  | free (p a : ℕ)
  deriving DecidableEq

/-- A lookup (`look` or `free`). -/
def TStep.isLookup : TStep → Bool
  | .tag .. => false
  | _ => true

/-- The positions whose numbers a step reads. -/
def TStep.reads : TStep → List ℕ
  | .tag _ qs _ _ => qs
  | .look p _ => [p]
  | .free p _ => [p]

/-- `p2wsh_tags.events`: the resolved events of a layout. -/
def TagLayout.plan (L : TagLayout) : List TStep :=
  let r := rawEvents L.size L.sched [] 0
  r.map fun e => match e.1 with
    | .tag g => .tag g ((List.range (L.size g)).map (copyPos r g)) (L.joins.getD g 0) e.2.2.2.1
    | .look => .look e.2.2.2.2 e.2.2.2.1
    | .free => .free e.2.2.2.2 e.2.2.2.1

/-- The positions of a layout. -/
def TagLayout.h (L : TagLayout) : ℕ := L.plan.countP TStep.isLookup

/-- The groups (tags) of a layout. -/
def TagLayout.c (L : TagLayout) : ℕ := L.plan.countP fun st => !st.isLookup

/-! ## The witness items -/

/-- A witness item under the pool: position `i`'s number, `B`, opening (`H`), `A`, `T`, and
    group `g`'s tag. -/
inductive TLabel
  | idx (i : ℕ)
  | B (i : ℕ)
  | H (i : ℕ)
  | A (i : ℕ)
  | T (i : ℕ)
  | tag (g : ℕ)
  deriving DecidableEq

/-- The witness items under the pool, top first. -/
def tagLabels (h c : ℕ) : List TLabel :=
  (List.range h).flatMap (fun i => [.idx i, .B i, .H i, .A i, .T i]) ++
    (List.range c).reverse.map .tag

/-- The items that the events leave for the gates: `B, Σ, A, T` of each position. -/
def keptLabels (h : ℕ) : List TLabel :=
  (List.range h).flatMap fun i => [.B i, .H i, .A i, .T i]

/-- The place of a label in the witness, top first. -/
def TLabel.at (h c : ℕ) : TLabel → ℕ
  | .idx i => 5 * i
  | .B i => 5 * i + 1
  | .H i => 5 * i + 2
  | .A i => 5 * i + 3
  | .T i => 5 * i + 4
  | .tag g => 5 * h + (c - 1 - g)

/-- The witness item of a label. -/
def TLabel.val (h c : ℕ) (w : Stack) (x : TLabel) : Bytes := w.getD (x.at h c) empty

/-- The number that the witness item of position `i` holds (0 if it is none). -/
def wnum (w : Stack) (i : ℕ) : ℤ := (decode (w.getD (5 * i) empty)).getD 0

/-! ## The script -/

/-- The model of the stack between opcodes (`script_of`'s `below`, `pool`, `top`): the numbers
    above the pool (top first), the positions looked up and the tags checked so far (the
    commitments taken), the witness items left under the pool (top first). -/
structure TState where
  above : List TLabel
  pos : ℕ
  grp : ℕ
  below : List TLabel
  deriving DecidableEq

/-- The commitments taken so far. -/
def TState.taken (σ : TState) : ℕ := σ.pos + σ.grp

/-- The state after the fixed `OP_ROLL`s of the numbers of the positions `qs`, in order. -/
def fetchState : List ℕ → TState → TState
  | [], σ => σ
  | q :: qs, σ => fetchState qs ⟨.idx q :: σ.above, σ.pos, σ.grp, σ.below.erase (.idx q)⟩

/-- `<depth> OP_ROLL` for the number of each position of `qs`, with `n` commitments. -/
def fetchOps (n : ℕ) : List ℕ → TState → List Op
  | [], _ => []
  | q :: qs, σ => numOp (σ.above.length + (n - σ.taken) + σ.below.idxOf (.idx q)) :: .roll ::
      fetchOps n qs ⟨.idx q :: σ.above, σ.pos, σ.grp, σ.below.erase (.idx q)⟩

/-- `p2wsh_tags.JOINS`: the copies stay, the joined number on top. -/
def joinOps : ℕ → List Op
  | 2 => [.twoDup, .sub, .abs]
  | 3 => [.threeDup, .sub, .add]
  | _ => [.threeDup, .sub, .sub]

/-- `p2wsh_tags.join`, over the numbers of the copies in copy order. -/
def joinVal (j : ℕ) (w : List ℤ) : ℤ :=
  if j = 2 then |w.getD 0 0 - w.getD 1 0|
  else if j = 3 then w.getD 0 0 + w.getD 1 0 - w.getD 2 0
  else w.getD 0 0 - w.getD 1 0 + w.getD 2 0

/-- The state after a step. -/
def TState.next (σ : TState) : TStep → TState
  | .tag g qs _ _ =>
    let σ1 := fetchState qs σ
    ⟨σ1.above, σ1.pos, σ1.grp + 1, σ1.below.erase (.tag g)⟩
  | .look _ _ => ⟨σ.above.tail, σ.pos + 1, σ.grp, σ.below⟩
  | .free p _ => ⟨σ.above, σ.pos + 1, σ.grp, σ.below.erase (.idx p)⟩

/-- The opcodes of a step from the state `σ`, with `n` commitments (`script_of`). A tag: the
    fetches, the join, the variable `OP_ROLL`, then `<depth> OP_ROLL OP_RIPEMD160
    OP_EQUALVERIFY` on the tag, the commitment and the numbers above the pool. A lookup: the
    variable `OP_ROLL` of its number (fetched first by `free`), then `<depth> OP_PICK
    OP_HASH160 OP_EQUALVERIFY` on the opening. -/
def stepOps (n : ℕ) (σ : TState) : TStep → List Op
  | .tag g qs j _ =>
    let σ1 := fetchState qs σ
    fetchOps n qs σ ++ joinOps j ++
      [.roll, numOp (σ1.above.length + 1 + (n - (σ1.taken + 1)) + σ1.below.idxOf (.tag g)),
        .roll, .ripemd160, .equalVerify]
  | .look p _ =>
    [.roll, numOp (σ.above.length + (n - (σ.taken + 1)) + σ.below.idxOf (.H p)), .pick,
      .hash160, .equalVerify]
  | .free p _ =>
    [numOp (σ.above.length + (n - σ.taken) + σ.below.idxOf (.idx p)), .roll, .roll,
      numOp (σ.above.length + 1 + (n - (σ.taken + 1)) + (σ.below.erase (.idx p)).idxOf (.H p)),
      .pick, .hash160, .equalVerify]

/-- The opcodes of the steps from the state `σ`. -/
def selOps (n : ℕ) : List TStep → TState → List Op
  | [], _ => []
  | st :: sts, σ => stepOps n σ st ++ selOps n sts (σ.next st)

/-- The state before the first event: the whole witness under the pool. -/
def TagLayout.start (L : TagLayout) : TState := ⟨[], 0, 0, tagLabels L.h L.c⟩

/-- The state after the last event. -/
def TagLayout.final (L : TagLayout) : TState := L.plan.foldl TState.next L.start

/-- The events of the lock with tags for `n` commitments. -/
def tagsSel (n : ℕ) (L : TagLayout) : List Op := selOps n L.plan L.start

/-- The P2WSH lock with tags (`p2wsh_tags.script_of` with `gates=True`): the pool `C_n, ...,
    C_1` (`C_1 = p 0` on top), the events, the drops of the `n - h - c` commitments left, the
    gates (`segwitGate`, lengths `lims`), the ordinary key. -/
def tagsLock {n : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ) (L : TagLayout) :
    List Op :=
  pushes (List.ofFn p) ++ tagsSel n L ++
    List.replicate ((n - L.h - L.c) / 2) .twoDrop ++
    List.replicate ((n - L.h - L.c) % 2) .drop ++
    lims.flatMap segwitGate ++ [.push pub, .checkSig]

/-- The position of the first gate's first opcode in `tagsLock`. -/
def tagsGatePc (n : ℕ) (L : TagLayout) : ℕ :=
  n + (tagsSel n L).length + (n - L.h - L.c) / 2 + (n - L.h - L.c) % 2

/-! ## The pool rule -/

/-- The entry of rank `r` and the pool without it; none for a negative or too large rank. -/
def takeAt {α : Type} (pool : List α) (r : ℤ) : Option (α × List α) :=
  if r < 0 then none else pool[r.toNat]?.map fun x => (x, pool.eraseIdx r.toNat)

/-- The pool rule of the lock with tags (`p2wsh_tags.run`, depth form) for the numbers `v` of
    the positions: the entries of the lookups in their order, those of the tags in theirs, and
    the pool left. -/
def tagRun {α : Type} (v : ℕ → ℤ) : List TStep → List α → Option (List α × List α × List α)
  | [], pool => some ([], [], pool)
  | .tag _ qs j a :: sts, pool =>
    (takeAt pool (joinVal j (qs.map v) - a)).bind fun r =>
      (tagRun v sts r.2).map fun x => (x.1, r.1 :: x.2.1, x.2.2)
  | .look p a :: sts, pool =>
    (takeAt pool (v p - a)).bind fun r =>
      (tagRun v sts r.2).map fun x => (r.1 :: x.1, x.2.1, x.2.2)
  | .free p a :: sts, pool =>
    (takeAt pool (v p - a)).bind fun r =>
      (tagRun v sts r.2).map fun x => (r.1 :: x.1, x.2.1, x.2.2)

/-! ## The checks of a layout -/

/-- The fetches of `qs`: each number is left under the pool, and its place among the items left
    is at least the commitments taken, so that the fixed `OP_ROLL` reaches below the pool. -/
def fetchOk : List ℕ → TState → Bool
  | [], _ => true
  | q :: qs, σ => σ.below.contains (.idx q) && decide (σ.taken ≤ σ.below.idxOf (.idx q)) &&
      fetchOk qs ⟨.idx q :: σ.above, σ.pos, σ.grp, σ.below.erase (.idx q)⟩

/-- The checks of one step from `σ`: the groups and the positions come in order, the fixed
    `OP_ROLL`s reach below the pool, a join has its numbers, a lookup's number is on top, the
    labels named are left, and `a` is the count of numbers above the pool. -/
def stepOk (σ : TState) : TStep → Bool
  | .tag g qs j a =>
    let σ1 := fetchState qs σ
    g == σ.grp && fetchOk qs σ &&
      (j == 2 && qs.length == 2 || (j == 3 || j == 4) && qs.length == 3) &&
      a == σ.above.length + qs.length && σ1.below.contains (.tag g) &&
      decide (σ1.taken + 1 ≤ σ1.below.idxOf (.tag g))
  | .look p a =>
    p == σ.pos && σ.above.head? == some (.idx p) && a + 1 == σ.above.length &&
      σ.below.contains (.H p)
  | .free p a =>
    p == σ.pos && σ.below.contains (.idx p) && decide (σ.taken ≤ σ.below.idxOf (.idx p)) &&
      a == σ.above.length && (σ.below.erase (.idx p)).contains (.H p)

/-- The checks of the steps from `σ`, for `h` positions and `c` groups: each step's, the labels
    above and under the pool at most the witness's, and at the end nothing above the pool,
    every position and group done, the items of the gates left. -/
def okFrom (h c : ℕ) : List TStep → TState → Bool
  | [], σ => σ.above.isEmpty && σ.pos == h && σ.grp == c && σ.below == keptLabels h
  | st :: sts, σ => decide (σ.above.length + σ.below.length ≤ 5 * h + c) && stepOk σ st &&
      okFrom h c sts (σ.next st)

/-- A layout that the selection argument covers. -/
def TagLayout.Ok (L : TagLayout) : Prop :=
  okFrom L.h L.c L.plan L.start = true ∧ (L.plan.all fun st => st.reads.all (· < L.h)) = true

instance (L : TagLayout) : Decidable L.Ok := by
  unfold TagLayout.Ok
  infer_instance

/-! ## The state of a run between events -/

/-- The stack `s` after the steps `done`, at the state `σ`, when every variable `OP_ROLL` so far
    took the entry that the rule names: the numbers above the pool (witness items of at most 4
    bytes), the pool that `tagRun` leaves, the witness items left under it, the rest of the
    witness; every lookup's opening and every tag checked against its entry. -/
def TExact {n : ℕ} (H : Point → Answer) (p : Fin n → Bytes) (h c : ℕ) (w : Stack)
    (done : List TStep) (σ : TState) (s : Stack) : Prop :=
  ∃ es ts pool : List (Fin n), tagRun (wnum w) done (List.finRange n) = some (es, ts, pool) ∧
    es.length = σ.pos ∧ ts.length = σ.grp ∧ pool.length + σ.taken = n ∧
    (∀ x ∈ σ.above, (TLabel.val h c w x).val.length ≤ 4) ∧
    s = σ.above.map (TLabel.val h c w) ++ pool.map p ++ σ.below.map (TLabel.val h c w) ++
      w.drop (5 * h + c) ∧
    (∀ i (hi : i < es.length), hash160 H (TLabel.val h c w (.H i)) = p es[i]) ∧
    (∀ g (hg : g < ts.length), ripemd160 H (TLabel.val h c w (.tag g)) = p ts[g])

/-- The stack `s` at the state `σ` when more commitments are left than the layout leaves there:
    as many items of at most 4 bytes as numbers above the pool, then some of the `n`
    commitments, then any items. -/
def TDeficit {n : ℕ} (p : Fin n → Bytes) (σ : TState) (s : Stack) : Prop :=
  ∃ (a : Stack) (pool : List (Fin n)) (rest : Stack), a.length = σ.above.length ∧
    (∀ x ∈ a, x.val.length ≤ 4) ∧ pool.length ≤ n ∧ n < σ.taken + pool.length ∧
    s = a ++ pool.map p ++ rest

/-! ## The layouts of `LEVELS` -/

/-- `AllBlCllllf`, joins `422`: levels 64, 72, 80, 88 (113 commitments). -/
def L422 : TagLayout :=
  ⟨[.tag 0, .look, .look, .tag 1, .look, .tag 2, .look, .look, .look, .look, .free], [4, 2, 2]⟩

/-- `AlBllCllllf`, joins `224`: levels 79, 87, 95 (113 commitments). -/
def L224 : TagLayout :=
  ⟨[.tag 0, .look, .tag 1, .look, .look, .tag 2, .look, .look, .look, .look, .free], [2, 2, 4]⟩

/-- `AllBlClllllf`, joins `424`: levels 77, 85, 93 (82 commitments). -/
def L424 : TagLayout :=
  ⟨[.tag 0, .look, .look, .tag 1, .look, .tag 2, .look, .look, .look, .look, .look, .free],
    [4, 2, 4]⟩

theorem L422_h : L422.h = 8 := by decide
theorem L422_c : L422.c = 3 := by decide
theorem L422_ok : L422.Ok := by decide
theorem L224_h : L224.h = 8 := by decide
theorem L224_c : L224.c = 3 := by decide
theorem L224_ok : L224.Ok := by decide
theorem L424_h : L424.h = 9 := by decide
theorem L424_c : L424.c = 3 := by decide
theorem L424_ok : L424.Ok := by decide

/-! ## Facts about a layout that is `Ok` -/

/-- The checks of the steps after a prefix. -/
theorem okFrom_append {h c : ℕ} : ∀ (xs ys : List TStep) (σ : TState),
    okFrom h c (xs ++ ys) σ = true → okFrom h c ys (xs.foldl TState.next σ) = true
  | [], _, _, hok => hok
  | x :: xs, ys, σ, hok => by
    simp only [List.cons_append, okFrom, Bool.and_eq_true] at hok
    exact okFrom_append xs ys (σ.next x) hok.2

/-- The state after the steps of a layout that is `Ok`. -/
theorem okFrom_final {h c : ℕ} : ∀ (sts : List TStep) (σ : TState),
    okFrom h c sts σ = true → (sts.foldl TState.next σ).above = [] ∧
      (sts.foldl TState.next σ).pos = h ∧ (sts.foldl TState.next σ).grp = c ∧
      (sts.foldl TState.next σ).below = keptLabels h
  | [], σ, hok => by
    simp only [okFrom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    exact ⟨h1, h2, h3, h4⟩
  | st :: sts, σ, hok => by
    simp only [okFrom, Bool.and_eq_true] at hok
    exact okFrom_final sts (σ.next st) hok.2

end Introspection.PQSB.Script
