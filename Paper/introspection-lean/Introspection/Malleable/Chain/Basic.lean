import Introspection.Malleable.CommitReveal

/-! Proposition 1 of the paper (`prop:hash`) for hash chains: definitions.

    One random oracle `H : X → X` is applied repeatedly. Entry `e` has a chain
    of length `len e`: the secret `x e`, the links `H^[k] (x e)` for
    `1 ≤ k ≤ len e`, and the last link `H^[len e] (x e)`, its commitment, which
    is the public key entry. A selection `(e, d)` asks for the opening of entry
    `e` at depth `d`, the value `H^[d] (x e)`; verification hashes an opening
    forward `len e - d` times and compares with the commitment. Plain
    commitments are chains of length 1. Every entry of PQSB-segwit is a chain
    of length 2 (`Σ`, its tag `SHA256 Σ`, the commitment `HASH160 Σ`):
    positions open depth 0 and pins open depth 1. The auxiliary list of
    PQSB-legacy has chains of length 3, opened at depths 0, 1 and 2.

    Limits of the model. Every link is the same function, and the secrets lie
    in `X` like the hash values, so their min-entropy is at most `log₂ |X|`. In
    the PQSB scripts the links are SHA256 (256 bits) and RIPEMD160 (160 bits),
    and the secrets are wider than 160 bits; neither is modelled.

    The variants of a set of answered requests are the valid pairs whose
    openings follow from the replies by hashing forward along the same chain.

    The proof works in an ideal game in which the chain values are independent
    of the background oracle: `chainVal x ℓ e k` is the secret for `k = 0` and
    the uniform link `ℓ e (k - 1)` otherwise, and the oracle `table` answers a
    chain point with the next chain value and any other point with a uniform
    table `g`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

variable {X : Type} {E t : ℕ}

/-- A selection: an entry and a depth. -/
abbrev Sel (E : ℕ) := Fin E × ℕ

/-- Two `SampleableType` instances on one type give the same probabilities.
    `$ᵗ (Fin E → Fin L → X)` elaborates to `instSampleableTypeFinFunc`, while
    `CommitReveal.prEvent_resample` is stated with `instSampleableTypePiFintype`;
    this lemma moves between them. -/
theorem prEvent_uniformSample_bind_congr {α : Type} (i₁ i₂ : SampleableType α)
    (f : α → ProbComp Prop) :
    prEvent (@uniformSample α i₁ >>= f) = prEvent (@uniformSample α i₂ >>= f) := by
  let : MeasurableSpace α := ⊤
  have h : 𝒟[@uniformSample α i₁] = 𝒟[@uniformSample α i₂] := by
    rw [@SampleableType.evalDist_uniformSample α i₁, @SampleableType.evalDist_uniformSample α i₂]
  rw [prEvent_def, prEvent_def, evalDist_bind_of_discrete, evalDist_bind_of_discrete, h]

/-! ## The scheme -/

/-- The opening `y` of the selection `n` follows from the answered requests `τ`:
    some request opened the same entry at a depth `d' ≤ n.2` with the value
    `r`, and hashing `r` forward `n.2 - d'` times gives `y`. -/
def Follows (H : X → X) (τ : Requests (Sel E) X t) (n : Sel E) (y : X) : Prop :=
  ∃ i d' r, τ i = some ((n.1, d'), r) ∧ d' ≤ n.2 ∧ H^[n.2 - d'] r = y

theorem Follows.mono {H : X → X} {τ τ' : Requests (Sel E) X t} (h : τ.le τ') {n : Sel E}
    {y : X} (hy : Follows H τ n y) : Follows H τ' n y := by
  obtain ⟨i, d', r, hi, hd, hr⟩ := hy
  exact ⟨i, d', r, h i _ hi, hd, hr⟩

/-- Every opening is at a depth below its chain length and hashes forward to
    the commitment of its entry. -/
def Valid (len : Fin E → ℕ) (H : X → X) (p : Fin E → X) (n : Fin t → Sel E)
    (s : Fin t → X) : Prop :=
  ∀ i, (n i).2 < len (n i).1 ∧ H^[len (n i).1 - (n i).2] (s i) = p (n i).1

instance [DecidableEq X] (len : Fin E → ℕ) (H : X → X) (p : Fin E → X) (n : Fin t → Sel E)
    (s : Fin t → X) : Decidable (Valid len H p n s) := by
  unfold Valid; infer_instance

/-- The commit-and-reveal signature with hash chains, as a malleable
    multi-time signature. The key is the secrets and the commitments
    `H^[len e] (x e)`. The signature component for the selection `(e, d)` is
    `H^[d] (x e)`, capped at the commitment for `d ≥ len e`. `allowed` and
    `adm` are unconstrained, as in `CommitReveal.scheme`. -/
def scheme [DecidableEq X] (len : Fin E → ℕ) (secrets : ProbComp (Fin E → X))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme X X ((Fin E → X) × (Fin E → X)) (Fin E → X) (Sel E) X t where
  keygen H := do
    let x ← secrets
    return (x, fun e => H^[len e] (x e))
  pk k := k.2
  sign H k _ n := H^[min n.2 (len n.1)] (k.1 n.1)
  allowed := allowed
  verify H p n s := adm n && decide (Valid len H p n s)
  mall H p τ := {z | (adm z.1 && decide (Valid len H p z.1 z.2)) = true ∧
    ∀ i, Follows H τ (z.1 i) (z.2 i)}
  mall_mono := by
    intro H p τ τ' h z hz
    exact ⟨hz.1, fun i => (hz.2 i).mono h⟩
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

/-! ## Runs -/

/-- The points that the run of the tree `a` from the requests `τ` queries, in order. -/
def queries {V K P N S : Type} (sch : Scheme X V K P N S t) (H : X → V) (k : K) :
    Tree X V N S t → Requests N S t → List X
  | .done _ _, _ => []
  | .query y next, τ => y :: queries sch H k (next (H y)) τ
  | .request i n next, τ =>
    if (τ i).isNone && sch.allowed τ.asked i n then
      queries sch H k (next (sch.sign H k i n)) (Function.update τ i (some (n, sch.sign H k i n)))
    else []

open Classical in
/-- The first output component whose opening does not follow from the answered requests. -/
noncomputable def decisive (H : X → X) (n : Fin t → Sel E) (s : Fin t → X)
    (τ : Requests (Sel E) X t) : Option (Fin t) :=
  (List.finRange t).find? fun i => !decide (Follows H τ (n i) (s i))

/-- A list in which every pair with the key `y` has the value `v` looks `y` up to `v`. -/
theorem lookup_eq_some_of_unique [DecidableEq X] {Ls : List (X × X)} {y v : X}
    (hmem : (y, v) ∈ Ls) (hu : ∀ q ∈ Ls, q.1 = y → q.2 = v) : Ls.lookup y = some v := by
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

/-! ## The ideal game -/

section ideal
variable (len : Fin E → ℕ) {L : ℕ}

/-- The chain values of the ideal game: depth `0` is the secret and depth
    `k + 1` the link `ℓ e k` (the secret again past `L`, which no chain with
    `len e ≤ L` reaches). -/
def chainVal (x : Fin E → X) (ℓ : Fin E → Fin L → X) (e : Fin E) : ℕ → X
  | 0 => x e
  | k + 1 => if h : k < L then ℓ e ⟨k, h⟩ else x e

/-- The programmed pairs `(chainVal e k, chainVal e (k + 1))` for `k < len e`,
    entry by entry and by increasing depth. -/
def pairs (x : Fin E → X) (ℓ : Fin E → Fin L → X) : List (X × X) :=
  (List.finRange E).flatMap fun e =>
    (List.range (len e)).map fun k => (chainVal x ℓ e k, chainVal x ℓ e (k + 1))

/-- The oracle of the ideal game: a chain point answers with the value of its
    first programmed pair, any other point with the background table `g`. -/
def table [DecidableEq X] (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X) : X → X :=
  fun y => ((pairs len x ℓ).lookup y).getD (g y)

/-- `y` is a programmed point: a chain value below the commitment. -/
def Programmed (x : Fin E → X) (ℓ : Fin E → Fin L → X) (y : X) : Prop :=
  ∃ e k, k < len e ∧ chainVal x ℓ e k = y

/-- `v` is a link value: a chain value at depth `1 ≤ k ≤ len e`. -/
def IsLink (x : Fin E → X) (ℓ : Fin E → Fin L → X) (v : X) : Prop :=
  ∃ e k, 1 ≤ k ∧ k ≤ len e ∧ chainVal x ℓ e k = v

/-- All chain values, commitments included, are pairwise distinct. -/
def Distinct (x : Fin E → X) (ℓ : Fin E → Fin L → X) : Prop :=
  ∀ e k e' k', k ≤ len e → k' ≤ len e' → chainVal x ℓ e k = chainVal x ℓ e' k' →
    e = e' ∧ k = k'

/-- The commitments under the oracle `H`. -/
def pkOf (H : X → X) (x : Fin E → X) : Fin E → X := fun e => H^[len e] (x e)

/-- The ideal game: the secrets, the links, the background table, and the tree
    that the adversary draws from the commitments under `table`. -/
noncomputable def idealGame [Fintype X] [DecidableEq X] [SampleableType X]
    (secrets : ProbComp (Fin E → X)) (adv : Adversary X X (Fin E → X) (Sel E) X t) :
    ProbComp ((Fin E → X) × (Fin E → Fin L → X) × (X → X) × Tree X X (Sel E) X t) := do
  let x ← secrets
  let ℓ ← $ᵗ (Fin E → Fin L → X)
  let g ← $ᵗ (X → X)
  let a ← adv (pkOf len (table len x ℓ g) x)
  return (x, ℓ, g, a)

/-! ## The events of the proof -/

variable [DecidableEq X] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The run of the adversary in the ideal game. -/
def outcome (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X) (a : Tree X X (Sel E) X t) :
    Option ((Fin t → Sel E) × (Fin t → X) × Requests (Sel E) X t) :=
  run (scheme len secrets allowed adm ht) (table len x ℓ g)
    (x, pkOf len (table len x ℓ g) x) a Requests.empty

/-- The points that the adversary queries in the ideal game. -/
def advQueries (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X)
    (a : Tree X X (Sel E) X t) : List X :=
  queries (scheme len secrets allowed adm ht) (table len x ℓ g)
    (x, pkOf len (table len x ℓ g) x) a Requests.empty

/-- The selection and the opening of the decisive component of the output. -/
noncomputable def decSel (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X)
    (a : Tree X X (Sel E) X t) : Option (Sel E × X) :=
  match outcome len secrets allowed adm ht x ℓ g a with
  | some (n, s, τ) => (decisive (table len x ℓ g) n s τ).map fun i => (n i, s i)
  | none => none

/-- An adversary query at a point that is not programmed is answered with a link value. -/
def AdvHit (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X) (a : Tree X X (Sel E) X t) :
    Prop :=
  ∃ y ∈ advQueries len secrets allowed adm ht x ℓ g a,
    ¬ Programmed len x ℓ y ∧ IsLink len x ℓ (g y)

/-- Verification of the decisive opening `s` for `(e, d)` evaluates the oracle
    at a point that the adversary did not query and that is not programmed, and
    lands on the chain value of the next depth. -/
def VerHit (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X) (a : Tree X X (Sel E) X t) :
    Prop :=
  ∃ e d s j, decSel len secrets allowed adm ht x ℓ g a = some ((e, d), s) ∧ j < len e - d ∧
    (table len x ℓ g)^[j] s ∉ advQueries len secrets allowed adm ht x ℓ g a ∧
    ¬ Programmed len x ℓ ((table len x ℓ g)^[j] s) ∧
    g ((table len x ℓ g)^[j] s) = chainVal x ℓ e (d + j + 1)

/-- The decisive opening is the chain value of its own selection, below the commitment. -/
def GuessHit (x : Fin E → X) (ℓ : Fin E → Fin L → X) (g : X → X) (a : Tree X X (Sel E) X t) :
    Prop :=
  ∃ e d, d < len e ∧ decSel len secrets allowed adm ht x ℓ g a = some ((e, d), chainVal x ℓ e d)

end ideal

end Introspection.Malleable.Chain
