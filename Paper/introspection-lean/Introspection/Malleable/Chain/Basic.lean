import Introspection.Malleable.CommitReveal

/-! Proposition 1 of the paper (`prop:hash`) for hash chains: definitions.

    The links of a chain are evaluations of one random oracle `H : D → Y`, read
    through public maps. Link `k` of entry `e` takes a value `b : B` to
    `dec e k (H (enc e k b))`. Entry `e` has a chain of length `len e`: the
    secret `x e : B`, then the values `walk H e 0 k (x e)` for `1 ≤ k ≤ len e`;
    the last one is its commitment, the public key entry. A selection `(e, d)`
    asks for the opening of entry `e` at depth `d`, the value at depth `d`;
    verification walks an opening forward `len e - d` links and compares with
    the commitment.

    Instances.
    * One oracle `H : X → X` applied repeatedly: `B = D = Y = X`, `enc` and
      `dec` the identity.
    * PQSB: `B` is the byte strings of at most 520 bytes (the Script stack
      element limit), `D` those strings tagged with the name of a hash function,
      and `Y` the 256-bit strings. `enc e k` tags its input with the function of
      link `k`; `dec e k` reads a SHA256 answer as it is (32 bytes), a RIPEMD160
      or SHA1 answer through its first 160 bits. Points with different tags have
      independent uniform answers, so the tags give independent oracles. The
      adversary sees the full 256-bit answer even for the 160-bit functions,
      which only helps it; a query on a longer string is independent of every
      point the game evaluates, so the adversary can answer it with its own coins.

    The variants of a set of answered requests are the valid pairs whose
    openings follow from the replies by walking forward along the same chain.

    The proof works in an ideal game in which the chain values are independent
    of the background oracle: `chainVal x ℓ e k` is the secret for `k = 0` and
    `dec e (k - 1) (ℓ e (k - 1))` otherwise, for uniform links `ℓ`, and the
    oracle `table` answers the point of a chain value below the commitment with
    its link and any other point with a uniform table `g`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {B D Y : Type} {E t : ℕ}

/-- A selection: an entry and a depth. -/
abbrev Sel (E : ℕ) := Fin E × ℕ

/-- Two `SampleableType` instances on one type give the same probabilities.
    `$ᵗ (Fin E → Fin L → Y)` elaborates to `instSampleableTypeFinFunc`, while
    `CommitReveal.prEvent_resample` is stated with `instSampleableTypePiFintype`;
    this lemma moves between them. -/
theorem prEvent_uniformSample_bind_congr {α : Type} (i₁ i₂ : SampleableType α)
    (f : α → ProbComp Prop) :
    prEvent (@uniformSample α i₁ >>= f) = prEvent (@uniformSample α i₂ >>= f) := by
  let : MeasurableSpace α := ⊤
  have h : 𝒟[@uniformSample α i₁] = 𝒟[@uniformSample α i₂] := by
    rw [@SampleableType.evalDist_uniformSample α i₁, @SampleableType.evalDist_uniformSample α i₂]
  rw [prEvent_def, prEvent_def, evalDist_bind_of_discrete, evalDist_bind_of_discrete, h]

/-- A list in which every pair with the key `y` has the value `v` looks `y` up to `v`. -/
theorem lookup_eq_some_of_unique {α β : Type} [DecidableEq α] {Ls : List (α × β)} {y : α}
    {v : β} (hmem : (y, v) ∈ Ls) (hu : ∀ q ∈ Ls, q.1 = y → q.2 = v) : Ls.lookup y = some v := by
  induction Ls with
  | nil => exact absurd hmem List.not_mem_nil
  | cons q Ls ih =>
    obtain ⟨a, b⟩ := q
    by_cases hya : y = a
    · subst hya
      have : b = v := hu (y, b) List.mem_cons_self rfl
      simp [this]
    · have hmem' : (y, v) ∈ Ls := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd (Prod.mk.inj h).1 hya
        · exact h
      have hb : (y == a) = false := by simpa using hya
      simp only [List.lookup_cons, hb]
      exact ih hmem' (fun q hq => hu q (List.mem_cons_of_mem _ hq))

/-! ## The scheme -/

section scheme
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)

/-- Walk `j` links of entry `e` from depth `d`: link `d + i` takes `b` to
    `dec e (d + i) (H (enc e (d + i) b))`. -/
def walk (H : D → Y) (e : Fin E) (d : ℕ) : ℕ → B → B
  | 0, b => b
  | j + 1, b => dec e (d + j) (H (enc e (d + j) (walk H e d j b)))

@[simp] theorem walk_zero (H : D → Y) (e : Fin E) (d : ℕ) (b : B) :
    walk enc dec H e d 0 b = b := rfl

theorem walk_succ (H : D → Y) (e : Fin E) (d j : ℕ) (b : B) :
    walk enc dec H e d (j + 1) b = dec e (d + j) (H (enc e (d + j) (walk enc dec H e d j b))) :=
  rfl

/-- Walking `i` links, then `j` more, is walking `i + j` links. -/
theorem walk_add (H : D → Y) (e : Fin E) (d i j : ℕ) (b : B) :
    walk enc dec H e d (i + j) b = walk enc dec H e (d + i) j (walk enc dec H e d i b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show i + (j + 1) = i + j + 1 from rfl, walk_succ, ih, walk_succ, Nat.add_assoc]

/-- The first link of a walk. -/
theorem walk_succ' (H : D → Y) (e : Fin E) (d j : ℕ) (b : B) :
    walk enc dec H e d (j + 1) b = walk enc dec H e (d + 1) j (dec e d (H (enc e d b))) := by
  rw [Nat.add_comm j 1, walk_add]
  rfl

/-- The opening `y` of the selection `n` follows from the answered requests `τ`:
    some request opened the same entry at a depth `d' ≤ n.2` with the value
    `r`, and walking `r` forward `n.2 - d'` links gives `y`. -/
def Follows (H : D → Y) (τ : Requests (Sel E) B t) (n : Sel E) (y : B) : Prop :=
  ∃ i d' r, τ i = some ((n.1, d'), r) ∧ d' ≤ n.2 ∧ walk enc dec H n.1 d' (n.2 - d') r = y

theorem Follows.mono {H : D → Y} {τ τ' : Requests (Sel E) B t} (h : τ.le τ') {n : Sel E}
    {y : B} (hy : Follows enc dec H τ n y) : Follows enc dec H τ' n y := by
  obtain ⟨i, d', r, hi, hd, hr⟩ := hy
  exact ⟨i, d', r, h i _ hi, hd, hr⟩

/-- Every opening is at a depth below its chain length and walks forward to
    the commitment of its entry. -/
def Valid (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) : Prop :=
  ∀ i, (n i).2 < len (n i).1 ∧
    walk enc dec H (n i).1 (n i).2 (len (n i).1 - (n i).2) (s i) = p (n i).1

instance [DecidableEq B] (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) :
    Decidable (Valid len enc dec H p n s) := by
  unfold Valid; infer_instance

/-- The commit-and-reveal signature with hash chains, as a malleable
    multi-time signature. The key is the secrets and the commitments
    `walk H e 0 (len e) (x e)`. The signature component for the selection
    `(e, d)` is the value at depth `d`, capped at the commitment for
    `d ≥ len e`. `allowed` and `adm` are unconstrained, as in
    `CommitReveal.scheme`. -/
def scheme [DecidableEq B] (secrets : ProbComp (Fin E → B))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t where
  keygen H := do
    let x ← secrets
    return (x, fun e => walk enc dec H e 0 (len e) (x e))
  pk k := k.2
  sign H k _ n := walk enc dec H n.1 0 (min n.2 (len n.1)) (k.1 n.1)
  allowed := allowed
  verify H p n s := adm n && decide (Valid len enc dec H p n s)
  mall H p τ := {z | (adm z.1 && decide (Valid len enc dec H p z.1 z.2)) = true ∧
    ∀ i, Follows enc dec H τ (z.1 i) (z.2 i)}
  mall_mono := by
    intro H p τ τ' h z hz
    exact ⟨hz.1, fun i => (hz.2 i).mono enc dec h⟩
  mall_empty := by
    intro H p
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hall
    obtain ⟨j, d', r, hj, _, _⟩ := hall ⟨0, ht⟩
    simp [Requests.empty] at hj
  mall_self := by
    intro H k n hv
    exact ⟨hv, fun i => ⟨i, (n i).2, _, rfl, le_rfl, by simp⟩⟩

open Classical in
/-- The first output component whose opening does not follow from the answered requests. -/
noncomputable def decisive (H : D → Y) (n : Fin t → Sel E) (s : Fin t → B)
    (τ : Requests (Sel E) B t) : Option (Fin t) :=
  (List.finRange t).find? fun i => !decide (Follows enc dec H τ (n i) (s i))

end scheme

/-! ## Runs -/

/-- The points that the run of the tree `a` from the requests `τ` queries, in order. -/
def queries {X V K P N S : Type} (sch : Scheme X V K P N S t) (H : X → V) (k : K) :
    Tree X V N S t → Requests N S t → List X
  | .done _ _, _ => []
  | .query y next, τ => y :: queries sch H k (next (H y)) τ
  | .request i n next, τ =>
    if (τ i).isNone && sch.allowed τ.asked i n then
      queries sch H k (next (sch.sign H k i n)) (Function.update τ i (some (n, sch.sign H k i n)))
    else []

/-! ## The ideal game -/

section ideal
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) {L : ℕ}

/-- The chain values of the ideal game: depth `0` is the secret and depth
    `k + 1` the link `ℓ e k` read through `dec e k` (the secret again past `L`,
    which no chain with `len e ≤ L` reaches). -/
def chainVal (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (e : Fin E) : ℕ → B
  | 0 => x e
  | k + 1 => if h : k < L then dec e k (ℓ e ⟨k, h⟩) else x e

/-- The programmed pairs `(enc e k (chainVal e k), ℓ e k)` for `k < len e`,
    entry by entry and by increasing depth. -/
def pairs (x : Fin E → B) (ℓ : Fin E → Fin L → Y) : List (D × Y) :=
  (List.finRange E).flatMap fun e =>
    (List.range (len e)).filterMap fun k =>
      if h : k < L then some (enc e k (chainVal dec x ℓ e k), ℓ e ⟨k, h⟩) else none

/-- The oracle of the ideal game: a chain point answers with the link of its
    first programmed pair, any other point with the background table `g`. -/
def table [DecidableEq D] (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) : D → Y :=
  fun y => ((pairs len enc dec x ℓ).lookup y).getD (g y)

/-- `y` is a programmed point: the point of a chain value below the commitment. -/
def Programmed (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (y : D) : Prop :=
  ∃ e k, k < len e ∧ k < L ∧ enc e k (chainVal dec x ℓ e k) = y

/-- The answer `v`, read through some link, is the next chain value. -/
def Lands (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (v : Y) : Prop :=
  ∃ e k, k < len e ∧ dec e k v = chainVal dec x ℓ e (k + 1)

/-- All chain values, commitments included, are pairwise distinct. -/
def Distinct (x : Fin E → B) (ℓ : Fin E → Fin L → Y) : Prop :=
  ∀ e k e' k', k ≤ len e → k' ≤ len e' → chainVal dec x ℓ e k = chainVal dec x ℓ e' k' →
    e = e' ∧ k = k'

/-- The chain values below the commitments are pairwise distinct. -/
def DistinctLow (x : Fin E → B) (ℓ : Fin E → Fin L → Y) : Prop :=
  ∀ e k e' k', k < len e → k' < len e' → chainVal dec x ℓ e k = chainVal dec x ℓ e' k' →
    e = e' ∧ k = k'

theorem Distinct.low {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (h : Distinct len dec x ℓ) :
    DistinctLow len dec x ℓ :=
  fun e k e' k' hk hk' => h e k e' k' hk.le hk'.le

/-- The commitments under the oracle `H`. -/
def pkOf (H : D → Y) (x : Fin E → B) : Fin E → B := fun e => walk enc dec H e 0 (len e) (x e)

/-- The ideal game: the secrets, the links, the background table, and the tree
    that the adversary draws from the commitments under `table`. -/
noncomputable def idealGame [Fintype D] [DecidableEq D] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    ProbComp ((Fin E → B) × (Fin E → Fin L → Y) × (D → Y) × Tree D Y (Sel E) B t) := do
  let x ← secrets
  let ℓ ← $ᵗ (Fin E → Fin L → Y)
  let g ← $ᵗ (D → Y)
  let a ← adv (pkOf len enc dec (table len enc dec x ℓ g) x)
  return (x, ℓ, g, a)

/-! ## `table` follows the chains -/

section table

/-- The pairs of `table` are `(enc e k (chainVal e k), ℓ e k)`, `k < len e`. -/
theorem mem_pairs {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {p : D × Y} :
    p ∈ pairs len enc dec x ℓ ↔
      ∃ e k, ∃ h : k < L, k < len e ∧ (enc e k (chainVal dec x ℓ e k), ℓ e ⟨k, h⟩) = p := by
  simp only [pairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    List.mem_range]
  constructor
  · rintro ⟨e, k, hk, hp⟩
    by_cases h : k < L
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hp
      exact ⟨e, k, h, hk, hp⟩
    · simp [h] at hp
  · rintro ⟨e, k, h, hk, rfl⟩
    exact ⟨e, k, hk, by simp [h]⟩

variable [DecidableEq D]

theorem table_of_not_programmed (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) {y : D}
    (hy : ¬ Programmed len enc dec x ℓ y) : table len enc dec x ℓ g y = g y := by
  have hl : (pairs len enc dec x ℓ).lookup y = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    obtain ⟨e, k, h, hk, rfl⟩ := (mem_pairs len enc dec).mp hp
    simp only [bne_iff_ne, ne_eq]
    exact fun h' => hy ⟨e, k, hk, h, h'.symm⟩
  simp [table, hl]

theorem table_programmed_eq (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g g' : D → Y) {y : D}
    (hy : Programmed len enc dec x ℓ y) :
    table len enc dec x ℓ g y = table len enc dec x ℓ g' y := by
  obtain ⟨e, k, hk, h, rfl⟩ := hy
  have hs : ((pairs len enc dec x ℓ).lookup (enc e k (chainVal dec x ℓ e k))).isSome := by
    rw [List.lookup_isSome_iff]
    exact ⟨_, (mem_pairs len enc dec).mpr ⟨e, k, h, hk, rfl⟩, by simp⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  simp only [table, hv, Option.getD_some]

variable {enc}

/-- With distinct chain values below the commitments, and encodings that
    determine their input, `table` answers the point of a chain value with
    its link. -/
theorem table_chainVal (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ) (g : D → Y)
    {e : Fin E} {k : ℕ} (hk : k < len e) (h : k < L) :
    table len enc dec x ℓ g (enc e k (chainVal dec x ℓ e k)) = ℓ e ⟨k, h⟩ := by
  have hl : (pairs len enc dec x ℓ).lookup (enc e k (chainVal dec x ℓ e k)) =
      some (ℓ e ⟨k, h⟩) := by
    refine lookup_eq_some_of_unique ((mem_pairs len enc dec).mpr ⟨e, k, h, hk, rfl⟩) ?_
    intro p hp hp1
    obtain ⟨e', k', h', hk', rfl⟩ := (mem_pairs len enc dec).mp hp
    obtain ⟨rfl, rfl⟩ := hD e' k' e k hk' hk (henc _ _ _ _ _ _ hp1)
    rfl
  simp [table, hl]

/-- One link of `table` from a chain value gives the next chain value. -/
theorem dec_table_chainVal (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ) (g : D → Y)
    {e : Fin E} {k : ℕ} (hk : k < len e) (h : k < L) :
    dec e k (table len enc dec x ℓ g (enc e k (chainVal dec x ℓ e k))) =
      chainVal dec x ℓ e (k + 1) := by
  rw [table_chainVal len dec henc hD g hk h]
  simp only [chainVal, h, ↓reduceDIte]

/-- Walking `table` from a chain value follows its chain. -/
theorem walk_table (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) {e : Fin E} {d j : ℕ} (hj : d + j ≤ len e) :
    walk enc dec (table len enc dec x ℓ g) e d j (chainVal dec x ℓ e d) =
      chainVal dec x ℓ e (d + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ, ih (by omega)]
    exact dec_table_chainVal len dec henc hD g (by omega) (by have := hL e; omega)

/-- The commitments under `table` are the last chain values. -/
theorem pkOf_table (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) :
    pkOf len enc dec (table len enc dec x ℓ g) x = fun e => chainVal dec x ℓ e (len e) := by
  funext e
  have h := walk_table len dec henc hD hL g (e := e) (d := 0) (j := len e) (by omega)
  rw [Nat.zero_add] at h
  exact h

end table

/-! ## The events of the proof -/

variable [DecidableEq B] [DecidableEq D] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The run of the adversary in the ideal game. -/
def outcome (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) :
    Option ((Fin t → Sel E) × (Fin t → B) × Requests (Sel E) B t) :=
  run (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
    (x, pkOf len enc dec (table len enc dec x ℓ g) x) a Requests.empty

/-- The points that the adversary queries in the ideal game. -/
def advQueries (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : List D :=
  queries (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
    (x, pkOf len enc dec (table len enc dec x ℓ g) x) a Requests.empty

/-- The selection and the opening of the decisive component of the output. -/
noncomputable def decSel (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : Option (Sel E × B) :=
  match outcome len enc dec secrets allowed adm ht x ℓ g a with
  | some (n, s, τ) => (decisive enc dec (table len enc dec x ℓ g) n s τ).map fun i => (n i, s i)
  | none => none

/-- An adversary query at a point that is not programmed is answered with a
    value that some link reads as the next chain value. -/
def AdvHit (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) :
    Prop :=
  ∃ y ∈ advQueries len enc dec secrets allowed adm ht x ℓ g a,
    ¬ Programmed len enc dec x ℓ y ∧ Lands len dec x ℓ (g y)

/-- Verification of the decisive opening `s` for `(e, d)` evaluates the oracle
    at a point that the adversary did not query and that is not programmed,
    and its link reads the answer as the chain value of the next depth. -/
def VerHit (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) :
    Prop :=
  ∃ e d s j, decSel len enc dec secrets allowed adm ht x ℓ g a = some ((e, d), s) ∧
    j < len e - d ∧
    enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s) ∉
      advQueries len enc dec secrets allowed adm ht x ℓ g a ∧
    ¬ Programmed len enc dec x ℓ (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s)) ∧
    dec e (d + j) (g (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s))) =
      chainVal dec x ℓ e (d + j + 1)

/-- The decisive opening is the chain value of its own selection, below the commitment. -/
def GuessHit (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) :
    Prop :=
  ∃ e d, d < len e ∧
    decSel len enc dec secrets allowed adm ht x ℓ g a = some ((e, d), chainVal dec x ℓ e d)

end ideal

end Introspection.Malleable.Chain
