import Introspection.Compose.AlphaKey
import Introspection.Compose.GammaBasic

/-! The signer's guard of PQSB-legacy holds for every key that the builder returns (slice GK).

    `legacySignOk_of_support`: a key of `legacyBase` has `LegacySignOk L`: every scalar secret
    of the four vectors is the opening of a scalar, and the honest acceptance sets of the
    scalars of vector `i` (at the exact length `D_i`) have the size `a_i = legA (L.D i)` and are
    pairwise disjoint. So `legacySearch` signs with every key of the builder, as the deployed
    signer does: its guard `LegacySignOk` removes no key. It is the analogue of
    `segwitKeyOk_of_support` (`AlphaKey.lean`).

    The hypotheses are the three facts that `legacy_four.Lock.generate` establishes (`cell` is
    abstract in the model, the auxiliary choice `a` of `aux` being the secret order of the
    cells):
    * `hn`: a vector of `N_i` scalars is cut into `N_i` cells (`width = (hi - lo + 1) // n`
      with `n = Ns[i]`), so `n e = N_i` for every entry `e` of vector `i`;
    * `hcell`: each scalar of a vector is in a cell of its own (`cells = list(range(n))`,
      shuffled): for every draw `a` of `aux`, `cell a` is injective on each vector;
    * `hL`: the half-width is that of the loosest length, `Lw = L_{max D - 28}`
      (`pr.bounds(max(D))[1]`), so `Lw ≥ L_{D_i - 28}` for every `i`.

    Proof. `legacy_key_form`: as in `legacy_scalar_of_support` (`AlphaKey.lean`), a key of the
    builder has the secrets `legacyF a e (r e)` for one draw `a` of `aux`, so the scalar entry
    `e` is `opening (scalar Lw (n e) (cell a e) o)` for an offset `o < freeWidth Lw (n e)`.
    Then, as in `segwitKeyOk_of_support`: `scalar_facts` puts the scalar in
    `[Lw + 1, (q - 1)/2 - Lw]`, so `scalarOf` returns it (`scalarOf_opening`) and
    `card_accSet_sdiff` gives the size `4 (L_{D-28} - L_{D-29})` (`window_self_disjoint`); two
    entries of a vector are in distinct cells of the same width, so their scalars are at least
    `2 Lw + 2` apart (`scalar_sep`) and their acceptance sets are disjoint (`accSet_disjoint`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

/-- The scalar entries of vector `i`: the numbers from `off i` to `off (i + 1) - 1`. -/
def legVec (L : Script.Legacy) (i : Fin 4) : Set (Fin L.S) :=
  {e | L.off i ≤ e ∧ (e : ℕ) < L.off ((i : ℕ) + 1)}

/-! ### The entries of a vector -/

section entries
variable (L : Script.Legacy)

/-- `Ni` is `N` at the four vector indices. -/
private theorem ni_fin (i : Fin 4) : L.Ni i = L.N i := by
  simp [Script.Legacy.Ni]

/-- The four vectors hold the `S` scalar entries. -/
private theorem off_four : L.off 4 = L.S := by
  have hS : L.S = L.Ni 0 + L.Ni 1 + L.Ni 2 + L.Ni 3 := rfl
  rw [hS]
  simp [Script.Legacy.off, List.range_succ]
  omega

/-- Entry `j` of vector `i` is a scalar entry of the layout. -/
private theorem entry_lt (i : Fin 4) (j : Fin (L.N i)) : L.off i + j < L.S := by
  have h1 : L.off ((i : ℕ) + 1) = L.off i + L.N i := by rw [Script.Legacy.off_succ, ni_fin]
  have h2 : L.off ((i : ℕ) + 1) ≤ L.S := by
    rw [← off_four L]
    exact L.off_mono (by have := i.2; omega)
  have h3 := j.2
  omega

/-- Entry `j` of vector `i` lies in `legVec L i`. -/
private theorem entry_mem (i : Fin 4) (j : Fin (L.N i)) (h : L.off i + j < L.S) :
    (⟨L.off i + j, h⟩ : Fin L.S) ∈ legVec L i := by
  have h1 : L.off ((i : ℕ) + 1) = L.off i + L.N i := by rw [Script.Legacy.off_succ, ni_fin]
  have h3 := j.2
  show L.off i ≤ L.off i + j ∧ L.off i + j < L.off ((i : ℕ) + 1)
  exact ⟨by omega, by omega⟩

end entries

/-! ### The scalars of two entries -/

/-- The honest acceptance set of a scalar `lo + c width + o` of a cell has the size
    `legA D = 4 (L_{D-28} - L_{D-29})`. -/
private theorem exact_card {Lw n c o D : ℕ} (hc : c < n) (ho : o < freeWidth Lw n)
    (hL : _root_.PQSB.Lmax (D - 28) ≤ Lw) :
    (accExact D ((scalar Lw n c o : ℕ) : ZMod qS)).card = legA D := by
  have hQ : curveOrder = qS := rfl
  have h1 := scalar_facts hc ho
  exact _root_.PQSB.card_accSet_sdiff (by omega) (_root_.PQSB.Lmax_mono (by omega)) _
    (window_self_disjoint (by omega) (by omega))

/-- The honest acceptance sets of the scalars of two distinct cells of one width are disjoint. -/
private theorem exact_disjoint {Lw n n' c c' o o' D : ℕ} (hnn : n' = n) (hcc : c ≠ c')
    (hc : c < n) (hc' : c' < n') (ho : o < freeWidth Lw n) (ho' : o' < freeWidth Lw n')
    (hL : _root_.PQSB.Lmax (D - 28) ≤ Lw) :
    Disjoint (accExact D ((scalar Lw n c o : ℕ) : ZMod qS))
      (accExact D ((scalar Lw n' c' o' : ℕ) : ZMod qS)) := by
  rw [hnn] at hc' ho' ⊢
  have hQ : curveOrder = qS := rfl
  have h1 := scalar_facts hc ho
  have h2 := scalar_facts hc' ho'
  have hdis : Disjoint (_root_.PQSB.accSet qS (_root_.PQSB.Lmax (D - 28))
      ((scalar Lw n c o : ℕ) : ZMod qS))
      (_root_.PQSB.accSet qS (_root_.PQSB.Lmax (D - 28)) ((scalar Lw n c' o' : ℕ) : ZMod qS)) := by
    rcases Nat.lt_or_gt_of_ne hcc with hlt | hlt
    · have := scalar_sep (o' := o') hlt ho
      exact (accSet_disjoint (by omega) (by omega)).symm
    · have := scalar_sep (o' := o) hlt ho'
      exact accSet_disjoint (by omega) (by omega)
  exact Finset.disjoint_of_subset_left Finset.sdiff_subset
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hdis)

/-! ### The keys of the builder -/

/-- A key of the builder: its secrets are `legacyF a e (r e)` for one draw `a` of `aux`. -/
private theorem legacy_key_form {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (t : ℕ) (ht : 0 < t) (H : Point → Answer)
    {k : (Fin (L.S + L.K) → Bytes) × (Fin (L.S + L.K) → Bytes)}
    (hk : k ∈ support ((legacyBase L N Lw n aux cell t ht).keygen H)) :
    ∃ a ∈ support aux, ∃ r : Fin (L.S + L.K) → LegacySeed Lw n,
      k.1 = fun e => legacyF Lw n cell a e (r e) := by
  have hk1 : k ∈ support (Redraw.bigSecrets (T := N) aux (legacyF Lw n cell) >>= fun x =>
      pure (Redraw.deployedKey (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
        (dec (legacyTag L.S L.K)) Dset H x)) := hk
  rw [mem_support_bind_iff] at hk1
  obtain ⟨x, hx, hk2⟩ := hk1
  rw [mem_support_pure_iff] at hk2
  simp only [Redraw.bigSecrets, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨a, ha, r, -, rfl⟩ := hx
  subst hk2
  obtain ⟨J, hJ⟩ : ∃ J : Fin (L.S + L.K) → Fin (N + 1), (Redraw.deployedKey (legacyLen L.S L.K)
      (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) Dset H
      fun j => legacyF Lw n cell a (Redraw.ent j) (r j)).1 =
      Redraw.pick (fun j => legacyF Lw n cell a (Redraw.ent j) (r j)) J := ⟨_, rfl⟩
  refine ⟨a, ha, fun e => r (Redraw.idx e (J e)), ?_⟩
  rw [hJ]
  funext e
  show legacyF Lw n cell a (Redraw.ent (Redraw.idx e (J e))) (r (Redraw.idx e (J e))) = _
  rw [Redraw.ent_idx]

/-- The secret of the scalar entry `m` of a key of the builder: the opening of a scalar of its
    cell, at an offset in the free part. -/
private theorem scalar_entry {A : Type} {S K Lw : ℕ} {n : Fin S → ℕ}
    {cell : A → (j : Fin S) → Fin (n j)} {a : A} {r : Fin (S + K) → LegacySeed Lw n}
    (m : ℕ) (hlt : m < S + K) (h : m < S) :
    ∃ o : ℕ, o < freeWidth Lw (n ⟨m, h⟩) ∧
      legacyF (K := K) Lw n cell a ⟨m, hlt⟩ (r ⟨m, hlt⟩) =
        opening (scalar Lw (n ⟨m, h⟩) (cell a ⟨m, h⟩) o) :=
  ⟨(r ⟨m, hlt⟩).1 ⟨m, h⟩, ((r ⟨m, hlt⟩).1 ⟨m, h⟩).2, by unfold legacyF; rw [dite_eq_left h]⟩

/-- **Every key of the PQSB-legacy builder passes the signer's guard**: every scalar secret is
    the opening of a scalar, and the honest acceptance sets of the scalars of a vector have the
    size `a_i` and are pairwise disjoint (`hn`: a vector of `N_i` scalars has `N_i` cells;
    `hcell`: its scalars are in cells of their own; `hL`: `Lw ≥ L_{D_i - 28}`). -/
theorem legacySignOk_of_support {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (t : ℕ) (ht : 0 < t) (hn : ∀ i : Fin 4, ∀ e ∈ legVec L i, n e = L.N i)
    (hcell : ∀ a ∈ support aux, ∀ i : Fin 4,
      Set.InjOn (fun e : Fin L.S => (cell a e : ℕ)) (legVec L i))
    (hL : ∀ i, _root_.PQSB.Lmax (L.D i - 28) ≤ Lw) (H : Point → Answer) :
    ∀ k ∈ support ((legacyBase L N Lw n aux cell t ht).keygen H), LegacySignOk L k.1 := by
  intro k hk
  obtain ⟨a, ha, r, hk1⟩ := legacy_key_form L N Lw n aux cell t ht H hk
  -- the scalar of entry `j` of vector `i`
  have hsc : ∀ (i : Fin 4) (j : Fin (L.N i)) (h : L.off i + j < L.S),
      ∃ o : ℕ, o < freeWidth Lw (n ⟨L.off i + j, h⟩) ∧
      scalarOf (L.pAt k.1 (L.off i + j)) =
        some (scalar Lw (n ⟨L.off i + j, h⟩) (cell a ⟨L.off i + j, h⟩) o) := by
    intro i j h
    have hlt : L.off i + j < L.S + L.K := by omega
    obtain ⟨o, ho, hso⟩ := scalar_entry (cell := cell) (a := a) (r := r) (L.off i + j) hlt h
    refine ⟨o, ho, ?_⟩
    have hp : L.pAt k.1 (L.off i + j) = k.1 ⟨L.off i + j, hlt⟩ := by
      unfold Script.Legacy.pAt
      rw [dite_eq_left hlt]
    rw [hp, hk1]
    show scalarOf (legacyF Lw n cell a _ _) = _
    rw [hso]
    have hf := scalar_facts (Lw := Lw) (cell a ⟨L.off i + j, h⟩).2 ho
    have hQ : curveOrder = qS := rfl
    exact scalarOf_opening (by omega) (by omega)
  unfold LegacySignOk
  intro i j
  have h := entry_lt L i j
  obtain ⟨o, ho, hs⟩ := hsc i j h
  refine ⟨by rw [hs]; rfl, ?_, fun j' hne => ?_⟩
  · unfold legSets legScalar
    rw [hs, Option.getD_some]
    exact exact_card (cell a _).2 ho (hL i)
  · have h' := entry_lt L i j'
    obtain ⟨o', ho', hs'⟩ := hsc i j' h'
    unfold legSets legScalar
    rw [hs, hs', Option.getD_some, Option.getD_some]
    have hmem := entry_mem L i j h
    have hmem' := entry_mem L i j' h'
    refine exact_disjoint ((hn i _ hmem').trans (hn i _ hmem).symm) ?_ (cell a _).2
      (cell a _).2 ho ho' (hL i)
    intro hc
    have h2 := Fin.mk.inj (hcell a ha i hmem hmem' hc)
    exact hne (Fin.ext (by omega))

end Introspection.PQSB
