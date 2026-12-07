import Introspection.PQSB.FavillaKey

/-! The Favilla KEY for several vaults of the same words: the definitions and facts that the
    proof files of `PQSB/FavillaKeyMulti.lean` share.

    * `ckeyOkMulti`, `favillaKeyMulti`: the KEY of `favillaKey` for `V` vaults: `N` scalar
      entries in `E₀` cells (`keySec`, `keySecrets`, `favillaMulti_block_le`, `offGenMulti_le`
      of `PQSB/FavillaKeyBasic.lean` and `PQSB/FavillaKeyBlock.lean` are stated for `N` entries
      in `E₀` cells; one vault has `N = E₀`) and `V` co-signature keys, on the generic
      derivation of `Chain/FavKeyBasic.lean` (`keyGen`, `vaultOf`) with the sampler `keyTry`.
    * `madeAll`, `advantageMadeAll`, `madeAllProb`, `advantageGivenMadeAll`: the KEY returns
      every vault when every try succeeded and the commitments of each vault are pairwise
      distinct, as `pqv_derive` checks them, one vault at a time. `Vault.made` (all `N`
      commitments pairwise distinct) is a special case, which the proofs use.
      `advantageMadeAll_le_add`: winning with every vault returned is winning with all the
      commitments pairwise distinct (`advantageMade`), or having two equal commitments.
    * `prEvent_experimentLeak_key`: an event of the key alone, in the leak game, is an event of
      the key generation. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## Definitions -/

section defs
variable {Mn I : Type} {N V C t : ℕ}

/-- Every vault's co-signature key is accepted within its tries `ck a c`, `c ≤ C`. -/
def ckeyOkMulti (ck : Fin V → Fin (C + 1) → I) (w : I → Answer) : Prop :=
  ∀ a, ckeyOk (ck a) w

variable [Fintype I] [Fintype Mn] [DecidableEq Mn] [DecidableEq I]

/-- The Favilla KEY for `N` entries in all, `V` co-signature keys: the words `m ← mnemonic`, the
    seed, the root, the values of the items, then the vaults. -/
noncomputable def favillaKeyMulti (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (cells : (I → Answer) → Fin N → Fin E₀) (ck : Fin V → Fin (C + 1) → I)
    (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I N C) Answer (Vault N Bytes (I → Answer)) (Fin N → Bytes) (Sel N)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
    allowed adm ht Vault.key
    (keyGen segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E₀) (freeWidth Lw E₀))
      (keySec Lw cells) (ckeyOkMulti ck) mnemonic)

end defs

/-- An event of the key alone, in the leak game, is an event of the key generation. -/
theorem prEvent_experimentLeak_key {X V K P Λ N S : Type} {t : ℕ} [Fintype X] [DecidableEq X]
    [SampleableType V] (sch : Scheme X V K P N S t) (leak : K → Λ)
    (adv : Adversary X V (P × Λ) N S t) (R : K → Prop) :
    Pr{let w ← experimentLeak sch leak adv}[R w.2.1] =
      Pr{let H ← $ᵗ (X → V); let k ← sch.keygen H}[R k] := by
  simp only [experimentLeak, prEvent_norm]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun H => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun k => ?_
  exact OracleComp.prEvent_bind_const _ _

/-! ## The KEY returns every vault -/

/-- The KEY returns every vault: every try succeeded, and the commitments of each vault (the
    entries `i` with `vault i = a`) are pairwise distinct. `pqv_derive` compares the commitments
    of one vault (`pqv.c`, lines 243-245), not those of two vaults. -/
def madeAll {N V : ℕ} {B W : Type} (vault : Fin N → Fin V) (v : Vault N B W) : Prop :=
  v.ok ∧ ∀ a, Set.InjOn v.key.2 {i | vault i = a}

section games
variable {B D Y W Λ : Type} {N V t : ℕ} [Fintype D] [DecidableEq D] [SampleableType Y]

/-- The probability that the adversary wins and the KEY returns every vault: `advantageMade`
    with the commitments pairwise distinct vault by vault. -/
noncomputable def advantageMadeAll (vault : Fin N → Fin V)
    (sch : Scheme D Y (Vault N B W) (Fin N → B) (Sel N) B t)
    (leak : Vault N B W → Λ) (adv : Adversary D Y ((Fin N → B) × Λ) (Sel N) B t) : ℝ≥0∞ :=
  Pr{let w ← experimentLeak sch leak adv}[wins sch w.1 w.2.1 w.2.2 ∧ madeAll vault w.2.1]

/-- The probability that the KEY returns every vault. -/
noncomputable def madeAllProb (vault : Fin N → Fin V)
    (sch : Scheme D Y (Vault N B W) (Fin N → B) (Sel N) B t) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (D → Y); let v ← sch.keygen H}[madeAll vault v]

/-- `Pr[win | every vault returned]`: `advantageMadeAll` over `madeAllProb`. -/
noncomputable def advantageGivenMadeAll (vault : Fin N → Fin V)
    (sch : Scheme D Y (Vault N B W) (Fin N → B) (Sel N) B t)
    (leak : Vault N B W → Λ) (adv : Adversary D Y ((Fin N → B) × Λ) (Sel N) B t) : ℝ≥0∞ :=
  advantageMadeAll vault sch leak adv / madeAllProb vault sch

omit [DecidableEq D] in
/-- Winning with every vault returned is winning with the commitments of all the vaults pairwise
    distinct, or having two equal commitments. -/
theorem advantageMadeAll_le_add (vault : Fin N → Fin V)
    (sch : Scheme D Y (Vault N B W) (Fin N → B) (Sel N) B t)
    (leak : Vault N B W → Λ) (adv : Adversary D Y ((Fin N → B) × Λ) (Sel N) B t) :
    advantageMadeAll vault sch leak adv ≤ advantageMade sch leak adv +
      Pr{let w ← experimentLeak sch leak adv}[w.2.1.ok ∧ ¬ Function.Injective w.2.1.key.2] := by
  unfold advantageMadeAll advantageMade
  refine le_trans (prEvent_mono _ _
    (fun w : (D → Y) × Vault N B W × Tree D Y (Sel N) B t =>
      (wins sch w.1 w.2.1 w.2.2 ∧ w.2.1.made) ∨ (w.2.1.ok ∧ ¬ Function.Injective w.2.1.key.2))
    fun w h => ?_) (prEvent_or_le _ _ _)
  by_cases hI : Function.Injective w.2.1.key.2
  · exact Or.inl ⟨h.1, h.2.1, hI⟩
  · exact Or.inr ⟨h.2.1, hI⟩

end games

end Introspection.PQSB
