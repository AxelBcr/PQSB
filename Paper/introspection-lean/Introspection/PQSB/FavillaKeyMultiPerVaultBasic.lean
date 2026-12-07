import Introspection.PQSB.FavillaKeyMultiMade

/-! The Favilla KEY for several vaults of the same words, when it returns each vault on its own
    as `pqv_derive` does: the definitions, and the reduction to the all-or-none KEY of
    `PQSB/FavillaKeyMulti.lean` that `PQSB/FavillaKeyMultiPerVault.lean` uses.

    One derivation, as there: the words, the seed, the root and the values `z` of all the items.
    `pqv_derive` refuses a vault (`PQV_E_INTERNAL`, and nothing else) when a scalar of the vault
    accepts none of its tries (`pqv.c`, line 236), when two of its commitments are equal (lines
    243-245) or when none of the tries of its co-signature key is a secret key (line 250); it
    returns the other vaults.

    * `refusedVaults`: the set of refused vaults, for the item values `z` under the oracle `H`.
      It is empty exactly when the all-or-none KEY returns every vault
      (`refusedVaults_eq_empty_iff`: `madeAll`), in particular when the commitments of all the
      vaults are pairwise distinct and every try succeeded (`refusedVaults_eq_empty_of_made`:
      `Vault.made`, the event that the proof of `Proposition 1` needs).
    * `keyGenPerVault`: the KEY: the vault values of `favillaKeyMulti`, drawn in the same way
      (`keyGenPerVault_fst`), and the set of refused vaults.
    * `perVaultView`: what the forger sees of the vaults: the set of refused vaults; for each
      entry of a returned vault its commitment and `s >> 204` of its scalar; for each entry of a
      refused vault nothing; and the values of all the items other than the scalar items, which
      the all-or-none model gives too (`keyLeak`).
    * `advantagePerVault`: the forger sees this, makes at most `Q` queries and outputs a tree
      (`Tree`) that wins in the game against the KEY's `N` chains (`wins`).
    * `prEvent_view_le`: the generic reduction. A forger whose view is the view of the model
      when the event `Φ` holds wins with probability at most that of the model's forger with
      `Φ`, plus `Pr[¬ Φ]`, whatever else it sees when `Φ` fails.
    * `advantagePerVault_le`: the instance with `Φ = Vault.made`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## A view that differs from the model's only when `Φ` fails -/

section coupling
variable {X Y K Z Λ α : Type} [Fintype X] [SampleableType Y]

/-- A forger with the view `view kz` of the key `kz = (k, z)`, which is the view `view0 k` of the
    model when `Φ k` holds, wins at most as often as the model's forger `adv ∘ view0` wins with
    `Φ`, plus `Pr[¬ Φ]`. The extra `z` is any information that the key generation `kgx` adds to
    the key `kg`; on the event `¬ Φ` the view may be anything. -/
theorem prEvent_view_le (kg : (X → Y) → ProbComp K) (kgx : (X → Y) → ProbComp (K × Z))
    (hfst : ∀ H, Prod.fst <$> kgx H = kg H) (Φ : K → Prop) (view : K × Z → Λ) (view0 : K → Λ)
    (hview : ∀ H, ∀ kz ∈ support (kgx H), Φ kz.1 → view kz = view0 kz.1)
    (adv : Λ → ProbComp α) (win : (X → Y) → K → α → Prop) :
    Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view kz)}[win H kz.1 a] ≤
      Pr{let H ← $ᵗ (X → Y); let k ← kg H; let a ← adv (view0 k)}[win H k a ∧ Φ k] +
        Pr{let H ← $ᵗ (X → Y); let k ← kg H}[¬ Φ k] := by
  have h1 : Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view kz)}[win H kz.1 a] ≤
      Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view kz)}[win H kz.1 a ∧ Φ kz.1] +
        Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view kz)}[¬ Φ kz.1] := by
    refine Lemmas.prEvent_bind_le_add _ _ _ _ fun H => ?_
    refine Lemmas.prEvent_bind_le_add _ _ _ _ fun kz => ?_
    refine le_trans (prEvent_mono _ _ (fun a => (win H kz.1 a ∧ Φ kz.1) ∨ ¬ Φ kz.1)
      fun a h => ?_) (prEvent_or_le _ _ _)
    by_cases hΦ : Φ kz.1
    · exact Or.inl ⟨h, hΦ⟩
    · exact Or.inr hΦ
  have h2 : Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view kz)}[
        win H kz.1 a ∧ Φ kz.1] ≤
      Pr{let H ← $ᵗ (X → Y); let k ← kg H; let a ← adv (view0 k)}[win H k a ∧ Φ k] := by
    have hR : Pr{let H ← $ᵗ (X → Y); let k ← kg H; let a ← adv (view0 k)}[win H k a ∧ Φ k] =
        Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view0 kz.1)}[
          win H kz.1 a ∧ Φ kz.1] := by
      refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
      rw [← hfst H, bind_map_left]
    rw [hR]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
    refine CommitReveal.prEvent_bind_mono _ _ _ fun kz hkz => ?_
    by_cases hΦ : Φ kz.1
    · rw [hview H kz hkz hΦ]
    · refine le_trans (prEvent_mono _ _ (fun _ => False) fun a h => (hΦ h.2).elim) ?_
      simp
  have h3 : Pr{let H ← $ᵗ (X → Y); let kz ← kgx H; let a ← adv (view kz)}[¬ Φ kz.1] =
      Pr{let H ← $ᵗ (X → Y); let k ← kg H}[¬ Φ k] := by
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
    rw [← hfst H]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun kz => ?_
    exact OracleComp.prEvent_bind_const _ _
  exact h1.trans (add_le_add h2 h3.le)

end coupling

/-! ## The KEY that returns each vault -/

section perVault
variable {Mn I : Type} {N V C t : ℕ}

/-- What the forger sees: the set of refused vaults, the commitments and the top bits of the
    entries of the returned vaults (nothing for the others), and the values of the items other
    than the scalar items. -/
abbrev PerVaultView (N V : ℕ) (I : Type) : Type :=
  Set (Fin V) × (Fin N → Option Bytes) × (Fin N → Option (Fin (2 ^ 52))) × (I → Answer)

open Classical in
/-- The view of the vaults `vault` when the vaults `S` are refused, from the commitments `p` and
    the leak `l` of all the entries: the entries of a refused vault are hidden. -/
noncomputable def perVaultView (vault : Fin N → Fin V) (S : Set (Fin V)) (p : Fin N → Bytes)
    (l : (Fin N → Fin (2 ^ 52)) × (I → Answer)) : PerVaultView N V I :=
  (S, fun i => if vault i ∈ S then none else some (p i),
    fun i => if vault i ∈ S then none else some (l.1 i), l.2)

variable [Fintype I] [DecidableEq I]

/-- The vaults that `pqv_derive` refuses, for the item values `z` under the oracle `H`: a scalar
    of the vault accepts none of its tries, the co-signature key of the vault is accepted by
    none of its tries, or two commitments of the vault are equal. Entry `i` is in vault
    `vault i`. -/
def refusedVaults [Fintype Mn] [DecidableEq Mn] (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (z : Item I N C → Answer) (H : FavPoint Mn I N C → Answer) :
    Set (Fin V) :=
  {a | (∃ i, vault i = a ∧ firstTry (keyTry (keyBits Lw E₀) (freeWidth Lw E₀))
        (fun c => scalOf z (i, c)) = none) ∨ ¬ ckeyOk (ck a) (otherOf z) ∨
    ¬ Set.InjOn (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) (ckeyOkMulti ck) z H).key.2
      {i | vault i = a}}

/-- The KEY: the words `m ← mnemonic`, the values `z` of the items under the seed and the root,
    the vault of `favillaKeyMulti`, and the set of refused vaults. -/
noncomputable def keyGenPerVault [Fintype Mn] [DecidableEq Mn] (Lw E₀ : ℕ)
    [NeZero (freeWidth Lw E₀)] (cells : (I → Answer) → Fin N → Fin E₀)
    (ck : Fin V → Fin (C + 1) → I) (vault : Fin N → Fin V) (mnemonic : ProbComp Mn)
    (H : FavPoint Mn I N C → Answer) : ProbComp (Vault N Bytes (I → Answer) × Set (Fin V)) := do
  let m ← mnemonic
  let z : Item I N C → Answer := fun j => H (itemPt (H (rootPt (H (seedPt m)))) j)
  return (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
    (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) (ckeyOkMulti ck) z H,
    refusedVaults Lw E₀ cells ck vault z H)

variable [Fintype Mn] [DecidableEq Mn]

omit [DecidableEq I] in
/-- The vault of the KEY is that of `favillaKeyMulti`. -/
theorem keyGenPerVault_fst (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) (H : FavPoint Mn I N C → Answer) :
    Prod.fst <$> keyGenPerVault Lw E₀ cells ck vault mnemonic H =
      (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).keygen H := by
  simp [keyGenPerVault, favillaKeyMulti, keyGen, vaultSeed, vaultRoot]

omit [Fintype I] [DecidableEq I] in
/-- No vault is refused exactly when the all-or-none KEY returns every vault. -/
theorem refusedVaults_eq_empty_iff (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (z : Item I N C → Answer) (H : FavPoint Mn I N C → Answer) :
    refusedVaults Lw E₀ cells ck vault z H = ∅ ↔
      madeAll vault (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
        (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) (ckeyOkMulti ck) z H) := by
  unfold refusedVaults madeAll
  rcases hs : samples (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (scalOf z) with _ | o
  · obtain ⟨i, hi⟩ := allSome_eq_none.mp hs
    refine iff_of_false (fun hemp => ?_) (fun h => not_ok_vaultOf _ _ _ _ _ _ hs H h.1)
    exact (Set.eq_empty_iff_forall_notMem.mp hemp) (vault i) (Or.inl ⟨i, rfl, hi⟩)
  · have hall := allSome_eq_some.mp hs
    rw [vaultOf_of_samples _ _ _ _ _ _ hs H]
    refine ⟨fun hemp => ⟨fun a => ?_, fun a => ?_⟩, fun h => ?_⟩
    · exact by_contra fun h => (Set.eq_empty_iff_forall_notMem.mp hemp) a (Or.inr (Or.inl h))
    · exact by_contra fun h => (Set.eq_empty_iff_forall_notMem.mp hemp) a (Or.inr (Or.inr h))
    · refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      rcases ha with ⟨i, hia, hi⟩ | h2 | h3
      · have := hall i
        rw [hi] at this
        exact nomatch this
      · exact h2 (h.1 a)
      · exact h3 (h.2 a)

omit [Fintype I] [DecidableEq I] in
/-- When every try succeeded and all the commitments are pairwise distinct, no vault is
    refused. -/
theorem refusedVaults_eq_empty_of_made (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (z : Item I N C → Answer) (H : FavPoint Mn I N C → Answer)
    (h : (vaultOf segwitLen (enc segwitTag) (dec segwitTag)
      (keyTry (keyBits Lw E₀) (freeWidth Lw E₀)) (keySec Lw cells) (ckeyOkMulti ck) z H).made) :
    refusedVaults Lw E₀ cells ck vault z H = ∅ :=
  (refusedVaults_eq_empty_iff Lw E₀ cells ck vault z H).mpr ⟨h.1, fun _ => h.2.injOn⟩

omit [Fintype I] [DecidableEq I] in
/-- When the KEY returns the vaults with all the commitments pairwise distinct, no vault is
    refused. -/
theorem keyGenPerVault_snd_eq_empty (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (mnemonic : ProbComp Mn) (H : FavPoint Mn I N C → Answer)
    (kz : Vault N Bytes (I → Answer) × Set (Fin V))
    (hkz : kz ∈ support (keyGenPerVault Lw E₀ cells ck vault mnemonic H)) (hmade : kz.1.made) :
    kz.2 = ∅ := by
  simp only [keyGenPerVault, mem_support_bind_iff, mem_support_pure_iff] at hkz
  obtain ⟨m, -, rfl⟩ := hkz
  exact refusedVaults_eq_empty_of_made Lw E₀ cells ck vault _ H hmade

omit [DecidableEq I] in
/-- An event of the vault alone has the same probability under `keyGenPerVault` and under the
    key generation of `favillaKeyMulti`. -/
theorem prEvent_keyGenPerVault_fst (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (P : Vault N Bytes (I → Answer) → Prop) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let r ← keyGenPerVault Lw E₀ cells ck vault mnemonic H}[P r.1] =
      Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
          let v ← (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).keygen H}[P v] := by
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  rw [← keyGenPerVault_fst Lw E₀ cells ck vault mnemonic allowed adm ht H]
  simp only [prEvent_norm]

omit [Fintype I] [DecidableEq I] in
/-- When the KEY returns the vaults with all the commitments pairwise distinct, the view of the
    returned vaults is the view without refusal, for any commitments `p`. -/
theorem keyGenPerVault_view (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (mnemonic : ProbComp Mn) (H : FavPoint Mn I N C → Answer)
    (kz : Vault N Bytes (I → Answer) × Set (Fin V))
    (hkz : kz ∈ support (keyGenPerVault Lw E₀ cells ck vault mnemonic H)) (hmade : kz.1.made)
    (p : Vault N Bytes (I → Answer) → Fin N → Bytes) :
    perVaultView vault kz.2 (p kz.1) (keyLeak kz.1) =
      perVaultView vault ∅ (p kz.1) (keyLeak kz.1) := by
  rw [keyGenPerVault_snd_eq_empty Lw E₀ cells ck vault mnemonic H kz hkz hmade]

end perVault

/-! ## The game -/

section games
variable {X Mn I : Type} [Fintype X] [DecidableEq X] {N V t : ℕ}

/-- The probability that the forger wins against the KEY that returns each vault: the oracle, the
    vault and the set of refused vaults are drawn by `kgx`, the forger sees `perVaultView` and
    outputs a tree, and the tree wins (`wins`) against the `N` chains of the key: against any of
    them, so in particular against an entry of a returned vault. -/
noncomputable def advantagePerVault (vault : Fin N → Fin V)
    (sch : Scheme X Answer (Vault N Bytes (I → Answer)) (Fin N → Bytes) (Sel N) Bytes t)
    (kgx : (X → Answer) → ProbComp (Vault N Bytes (I → Answer) × Set (Fin V)))
    (adv : PerVaultView N V I → ProbComp (Tree X Answer (Sel N) Bytes t)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → Answer); let r ← kgx H;
      let a ← adv (perVaultView vault r.2 (sch.pk r.1) (keyLeak r.1))}[wins sch H r.1 a]

variable [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {C : ℕ}

omit [DecidableEq I] in
/-- The forger against the KEY that returns each vault wins at most as often as the forger of
    the all-or-none model that sees the view without refusal, with all the `N` commitments
    pairwise distinct (`advantageMade`), plus the probability that this fails. -/
theorem advantagePerVault_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (vault : Fin N → Fin V) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : PerVaultView N V I → ProbComp (Tree (FavPoint Mn I N C) Answer (Sel N) Bytes t)) :
    advantagePerVault vault (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht)
        (keyGenPerVault Lw E₀ cells ck vault mnemonic) adv ≤
      advantageMade (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) keyLeak
        (fun p => adv (perVaultView vault ∅ p.1 p.2)) +
      Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
          let v ← (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).keygen H}[
        ¬ v.made] := by
  unfold advantagePerVault
  refine (prEvent_view_le (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).keygen
    (keyGenPerVault Lw E₀ cells ck vault mnemonic)
    (keyGenPerVault_fst Lw E₀ cells ck vault mnemonic allowed adm ht) Vault.made
    (fun kz => perVaultView vault kz.2
      ((favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).pk kz.1) (keyLeak kz.1))
    (fun k => perVaultView vault ∅
      ((favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht).pk k) (keyLeak k))
    (fun H kz hkz hmade => keyGenPerVault_view Lw E₀ cells ck vault mnemonic H kz hkz hmade _)
    adv (fun H k a => wins (favillaKeyMulti Lw E₀ cells ck mnemonic allowed adm ht) H k a)).trans
    ?_
  refine add_le_add (le_of_eq ?_) le_rfl
  simp only [advantageMade, experimentLeak, prEvent_norm]

end games

end Introspection.PQSB
