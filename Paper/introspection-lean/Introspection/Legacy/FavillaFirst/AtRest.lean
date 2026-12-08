import Introspection.Legacy.FavillaFirst.Step
import Introspection.Legacy.FavillaFirst.Symm
import Introspection.Legacy.FavillaFirst.Blocks
import Introspection.PQSB.FavillaKeyBasic
import Introspection.Malleable.Chain.Rerun
import Introspection.PQSB.Numeric

/-! Legacy: security at rest of a PQSB-segwit lock whose secrets the Favilla hardware key
    derives from its recovery words, while a phone holds the top bits of every scalar, as first
    described in issue #7 of PQSB.

    Superseded by `PQSB/FavillaKey.lean`, which models the KEY as its code (`pqv.c`) derives a
    vault: `PQSB.favilla_key_at_rest_joint` has the bound of `favilla_at_rest_distinct` for the
    code's sampler and a larger view, and `PQSB.favilla_key_at_rest` (given that the KEY returns
    the vault) has no `2^-147` term. Kept for traceability, with the same full names and
    statements as before the move (Axel's rule: superseded Lean is moved here, not deleted);
    `Audit.lean` still prints `PQSB.favilla_at_rest` and `PQSB.favilla_at_rest_distinct`. The
    numerics that the KEY model shares (`aval`, `favDerive`, `leakOf`, `freePart`, `favBlock`,
    `FavPoint`, `favC0`, `favC1`, `favilla_block_le`, `favilla_num`, `favilla_num_coincide`,
    `inv_two_pow_add`) are in `PQSB/FavillaKeyBasic.lean`.

    Key derivation (`favilla` below; `favKeygen` and `favSecrets` in
    `Legacy/FavillaFirst/Basic.lean`). One uniform oracle on tagged points (`FavPoint`): the
    chain points of PQSB-segwit and the three levels of the key derivation, each with a tag of
    its own. The recovery words `m ← mnemonic` take each value with probability at most `κ`;
    the seed is `k₁ = H (seedPt m)` (PBKDF2 as one call, which only helps the adversary), the
    root `k₂ = H (rootPt k₁)`, and the value of item `j` is `H (itemPt k₂ j)`: the cell-order
    items `I`, then the item `(i, c)` of scalar `i` and counter `c ≤ C`. The cells (of the `E`
    cells of PQSB-segwit) are any function `cells` of the cell-order values. Scalar `i` is the
    first value of its items, read as a big-endian integer (`aval`), in the free part of its
    cell (`freePart`, an interval of `freeWidth Lw E ≥ 2^200` integers), else the value at
    counter `C`; its secret is its opening (`favDerive`). The co-signature key is outside the
    chain scheme.

    Leak. The adversary receives the commitments and `s >> 204` for every scalar `s`, read
    back from its opening (`favLeak`, `leakOf`).

    * `favilla_at_rest_distinct`: for every cap `C`, `E ≤ 110` and every adversary that
      makes at most `Q` queries,
      `advantageLeakDistinct ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152`. This is the probability
      of the joint event that the adversary wins and the commitments are pairwise
      distinct. Its key generation is a KEY that refuses a key with two equal commitments and
      stops; a KEY that derives again after a refusal has another key generation.
    * `favilla_at_rest`: `advantageLeak ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152 + 2^-147`; the
      last term bounds two equal commitments, which the Favilla builder is not known to
      refuse.

    Proof. Three KDF steps (`Fav.swap_le`, `Fav.hit_le`, `Legacy/FavillaFirst/Step.lean`): the
    seed, the root and the values are replaced by independent uniform answers, at a cost of
    `Q·κ`, `Q·2^-256` and `Q·2^-256`; the key generation is then `Chain.scheme` with the
    secrets of independent uniform values (`keyScheme_idealKeygen`). Blocks (`favBlock`): the
    top bits of the integer and the cell whose free part holds it. The point mass of the
    scalars is the same on vectors with the same blocks (`Fav.scalars_const`,
    `Legacy/FavillaFirst/Symm.lean`), so the secrets are the law of the blocks followed by
    independent uniform scalars in the blocks (`Fav.favSecrets_eq_mix`,
    `Legacy/FavillaFirst/Blocks.lean`). Given its block, the guessing probability is at most
    `epsBlock`, a sum over the entries of one over the size of their block
    (`Fav.guessBound_blockSecrets`, `Chain/FavBlock.lean`), and the leak game is at most the
    average of the bound of `advantage_distinct_le` (`Fav.leak_avg_le`), which is affine in
    `ε`. The average of `epsBlock` is at most `E·(nIn/m + nAll/2^256) ≤ 2^-190`
    (`Fav.sum_epsBlock_le`): at most `m/2^204 + 2` blocks meet a free part
    (`card_image_favBlock_le`) and there are at most `2^52·(E + 1)` blocks. The typed form adds
    the probability of two equal commitments (`Fav.advantageLeak_le`, `Fav.keyEvent_eq`,
    `pk_not_injective_le`).

    Not modelled. Queries are classical only; HMAC-SHA512 and PBKDF2 are random oracles at
    tagged points, and their outputs are 32-byte answers; each query of the adversary is one
    full evaluation at one point. This is a random-oracle statement, not the PRF argument:
    HMAC keyed by the root as a PRF covers only the last level, while the root step (public
    key, secret message) and PBKDF2 (low-entropy key) would need other assumptions in the
    standard model. The model follows the derivation as first described in issue #7, not
    the source of the KEY; `PQSB/FavillaKey.lean` follows `pqv.c`. The sampler tries the
    counters `0, 1, ..., C`, reads the 32 bytes of a try as a big-endian integer, and keeps
    the first one that lies in the free part, else the value at counter `C`; a KEY that
    masks the bytes, adds an offset or maps them to an offset in the cell has another
    sampler (`PQSB/FavillaKey.lean` proves the bound for the masking sampler of `pqv.c`). The
    adversary gets the commitments and the top bits. It is not given the co-signature
    key, other vaults made from the same words, or the KEY's answers to the phone beyond
    what the commitments and the top bits decide; whether the real answers are such
    functions is a property of the KEY's code, which Lean does not check. `κ` must cover
    the words and the passphrase. That an accepting spend contains a valid opening is in
    Lean for the lock with pins (`Script.segwit_opening`); it is composed with the model of
    `pqv.c` (`PQSB/FavillaKeyLock.lean`), not with this one. One opening is enough: the
    bounds hold for `t = 1`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav
open scoped ENNReal

/-! ## Cells and blocks -/

section cells
variable {E : ℕ} (Lw : ℕ)

/-- A free part holds `freeWidth Lw E` answers. -/
theorem le_card_freePart (c : Fin E) : freeWidth Lw E ≤ (freePart Lw c).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (freeWidth Lw E))
    (t := freePart Lw c) (fun o => ofVal (scalar Lw E c o)) (by
      intro o ho
      have ho' : o < freeWidth Lw E := Finset.mem_range.mp (Finset.mem_coe.mp ho)
      rw [Finset.mem_coe, mem_freePart, aval_ofVal (scalar_lt Lw c.2 ho')]
      unfold scalar
      omega) (by
      intro o ho o' ho' h
      have h' := congrArg aval h
      rw [aval_ofVal (scalar_lt Lw c.2 (Finset.mem_range.mp (Finset.mem_coe.mp ho))),
        aval_ofVal (scalar_lt Lw c.2 (Finset.mem_range.mp (Finset.mem_coe.mp ho')))] at h'
      unfold scalar at h'
      omega)
  simpa using h

/-- There are at most `2^52·(E + 1)` blocks. -/
theorem card_image_favBlock_univ :
    (Finset.univ.image (favBlock (E := E) Lw)).card ≤ 2 ^ 52 * (E + 1) :=
  (Finset.card_le_univ _).trans (by simp)

end cells

/-! ## The scheme -/

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E t : ℕ}

/-- The secrets of the values: the openings of the scalars. -/
def favX (Lw : ℕ) (cells : (I → Answer) → Fin E → Fin E) {C : ℕ} (v : Item I E C → Answer) :
    Fin E → Bytes :=
  fun i => favDerive (scalars (freePart Lw) cells v i)

/-- PQSB-segwit with the secrets of Favilla: recovery words `m ← mnemonic`, the seed, the
    root, the values of the cell-order items and of the scalar items with counters up to
    `C`, the cells `cells` of the cell-order values, and the openings of the scalars drawn by
    rejection sampling in the free parts of their cells. -/
noncomputable def favilla (Lw : ℕ) (cells : (I → Answer) → Fin E → Fin E) (C : ℕ)
    (mnemonic : ProbComp Mn) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer ((Fin E → Bytes) × (Fin E → Bytes)) (Fin E → Bytes)
      (Sel E) Bytes t :=
  keyScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) allowed adm ht
    (favKeygen segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) mnemonic)

/-- The leak to the phone: the top bits `s >> 204` of every scalar, read from its opening. -/
noncomputable def favLeak (k : (Fin E → Bytes) × (Fin E → Bytes)) : Fin E → Fin (2 ^ 52) :=
  fun i => leakOf (k.1 i)

omit [DecidableEq I] in
/-- The secrets of Favilla are the law of their blocks followed by uniform scalars in the
    blocks. -/
theorem favilla_mix (Lw : ℕ) (cells : (I → Answer) → Fin E → Fin E) (C : ℕ) :
    favX Lw cells <$> draw (Item I E C) Answer =ᵈ
      (blockLaw (favBlock (E := E) Lw) (freePart Lw) cells C >>=
        blockSecrets (favBlock (E := E) Lw) favDerive) :=
  favSecrets_eq_mix (favBlock (E := E) Lw) (freePart Lw) cells C favDerive
    fun s s' h => scalars_const (freePart Lw) cells (favBlock (E := E) Lw) (favBlock_free Lw) s s' h

omit [DecidableEq I] in
/-- The leak of secrets in the blocks `b` is the top bits of the blocks. -/
theorem favilla_hlam (Lw : ℕ) (cells : (I → Answer) → Fin E → Fin E) (C : ℕ) :
    ∀ b ∈ support (blockLaw (favBlock (E := E) Lw) (freePart Lw) cells C),
      ∀ x ∈ support (blockSecrets (favBlock (E := E) Lw) favDerive b),
        (fun i => leakOf (x i)) = fun i => (b i).1 := by
  intro b hb x hx
  obtain ⟨s, rfl, rfl⟩ := mem_support_blockSecrets (favBlock (E := E) Lw)
    (mem_support_blockLaw (favBlock (E := E) Lw) (freePart Lw) cells hb) hx
  funext i
  exact leakOf_favDerive (s i)

omit [DecidableEq I] in
/-- The average guessing probability of the scalars given their blocks is at most
    `2^-190`. -/
theorem favilla_avg (hE : E ≤ 110) (Lw : ℕ) (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (C : ℕ) :
    ∑ b, Pr{let b' ← blockLaw (favBlock (E := E) Lw) (freePart Lw) cells C}[b' = b] *
      epsBlock (favBlock (E := E) Lw) b ≤ (2 ^ 190)⁻¹ := by
  refine (sum_epsBlock_le (favBlock (E := E) Lw) (freePart Lw) cells
    (freeWidth Lw E)
    (freeWidth Lw E / 2 ^ 204 + 2) (2 ^ 52 * (E + 1))
    (scalars_mass_le (freePart Lw) cells (freeWidth Lw E) (le_card_freePart Lw))
    (card_image_favBlock_le Lw) (card_image_favBlock_univ Lw)).trans ?_
  rw [card_answer]
  calc _ ≤ 110 * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹ +
          ((2 ^ 52 * 111 : ℕ) : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := by
        gcongr
        all_goals first | exact_mod_cast hE | exact nIn_le hm | omega
    _ ≤ _ := by toReal_le

/-! ## Security at rest -/

/-- Favilla on PQSB-segwit at rest, with the top bits of every scalar on the phone, keys with
    pairwise distinct commitments: about 152 bits, plus `Q·κ` for the recovery words.

    For `E ≤ 110` entries, any cell order (`cells`, any function of the cell-order values),
    free parts of at least `2^200` scalars, any cap `C` on the counters, recovery words that
    take each value with probability at most `κ`, any `allowed` and `adm`, and every
    adversary that makes at most `Q` queries:
    `advantageLeakDistinct ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152`. The event is joint: the
    adversary wins and the commitments are pairwise distinct. -/
theorem favilla_at_rest_distinct (hE : E ≤ 110) (Lw : ℕ) (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (C : ℕ) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × (Fin E → Fin (2 ^ 52)))
      (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageLeakDistinct (favilla Lw cells C mnemonic allowed adm ht) favLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have e1 := swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) mnemonic
    (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C)) allowed adm ht (fun _ _ _ _ => rfl)
    (fun m _ e k b => seedPt_ne (enc segwitTag) m e k b)
    (fun u => keySeed segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) (u ()))
    (readsOff_keySeed segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells)) favLeak adv
    (fun k => Function.Injective k.2)
  have e2 := swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) unitDraw
    (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C)) allowed adm ht (fun _ _ _ _ => rfl)
    (fun r _ e k b => rootPt_ne (enc segwitTag) r e k b)
    (fun u => keyRoot segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) (u ()))
    (readsOff_keyRoot segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells)) favLeak adv
    (fun k => Function.Injective k.2)
  have e3 := swap_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) unitDraw
    (itemPt : Answer → Item I E C → FavPoint Mn I E C) allowed adm ht
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (fun r j e k b => itemPt_ne (enc segwitTag) r j e k b)
    (keyOf segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells))
    (readsOff_keyOf segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells)) favLeak adv
    (fun k => Function.Injective k.2)
  rw [idealKeygen_seed] at e1
  rw [idealKeygen_root] at e2
  rw [keyScheme_idealKeygen] at e3
  have h1 := hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) mnemonic
    (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C)) allowed adm ht seedPt_injective κ hκ
    (fun u => keySeed segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) (u ())) favLeak
    adv Q hQ
  have h2 := hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) unitDraw
    (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C)) allowed adm ht rootPt_injective _
    (fun c => (prEvent_unitDraw c).le)
    (fun u => keyRoot segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) (u ())) favLeak
    adv Q hQ
  have h3 := hit_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (favX Lw cells <$> draw (Item I E C) Answer) unitDraw
    (itemPt : Answer → Item I E C → FavPoint Mn I E C) allowed adm ht itemPt_injective _
    (fun c => (prEvent_unitDraw c).le)
    (keyOf segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells)) favLeak adv Q hQ
  have hl := leak_avg_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm ht
    (favX Lw cells <$> draw (Item I E C) Answer)
    (blockLaw (favBlock (E := E) Lw) (freePart Lw) cells C)
    (blockSecrets (favBlock (E := E) Lw) favDerive) (favilla_mix Lw cells C)
    (fun x i => leakOf (x i)) (fun b i => (b i).1) (favilla_hlam Lw cells C) adv
    (fun k => Function.Injective k.2) (favC0 E Q) (favC1 E Q) (epsBlock (favBlock (E := E) Lw))
    fun b hb => favilla_block_le Lw C allowed adm ht adv Q hQ b
      (mem_support_blockLaw (favBlock (E := E) Lw) (freePart Lw) cells hb)
  calc advantageLeakDistinct (favilla Lw cells C mnemonic allowed adm ht) favLeak adv
      ≤ favC0 E Q + favC1 E Q *
            ∑ b, Pr{let b' ← blockLaw (favBlock (E := E) Lw) (freePart Lw) cells C}[b' = b] *
              epsBlock (favBlock (E := E) Lw) b +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ +
          (Q : ℝ≥0∞) * (Fintype.card Answer : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) * κ :=
        e1.trans (add_le_add (e2.trans (add_le_add (e3.trans (add_le_add hl h3)) h2)) h1)
    _ ≤ favC0 E Q + favC1 E Q * (2 ^ 190)⁻¹ + (Q : ℝ≥0∞) * (2 ^ 256)⁻¹ +
          (Q : ℝ≥0∞) * (2 ^ 256)⁻¹ + (Q : ℝ≥0∞) * κ := by
        rw [card_answer, Nat.cast_pow, Nat.cast_ofNat]
        gcongr
        exact favilla_avg hE Lw hm cells C
    _ = (Q : ℝ≥0∞) * (κ + ((2 ^ 256)⁻¹ + (2 ^ 256)⁻¹)) +
          (favC0 E Q + favC1 E Q * (2 ^ 190)⁻¹) := by ring
    _ ≤ _ := by
        rw [inv_two_pow_add]
        gcongr
        exact favilla_num hE Q

/-- Favilla on PQSB-segwit at rest, with the top bits of every scalar on the phone: the
    bound of `favilla_at_rest_distinct` (the joint event: win and distinct commitments)
    plus `2^-147` for a key with two equal
    commitments, which the Favilla builder is not known to refuse.

    `advantageLeak ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152 + 2^-147`. -/
theorem favilla_at_rest (hE : E ≤ 110) (Lw : ℕ) (hm : 2 ^ 200 ≤ freeWidth Lw E)
    (cells : (I → Answer) → Fin E → Fin E) (C : ℕ) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × (Fin E → Fin (2 ^ 52)))
      (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageLeak (favilla Lw cells C mnemonic allowed adm ht) favLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ + (2 ^ 147)⁻¹ := by
  refine (advantageLeak_le _ favLeak adv).trans (add_le_add (favilla_at_rest_distinct hE Lw hm
    cells C mnemonic κ hκ allowed adm ht adv Q hQ) ?_)
  have k1 := keyEvent_eq mnemonic (fun m (_ : Unit) => (seedPt m : FavPoint Mn I E C))
    (fun _ _ _ _ => rfl)
    (fun u => keySeed segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) (u ()))
    (readsOff_keySeed segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells))
    fun k => ¬ Function.Injective k.2
  have k2 := keyEvent_eq unitDraw (fun k (_ : Unit) => (rootPt k : FavPoint Mn I E C))
    (fun _ _ _ _ => rfl)
    (fun u => keyRoot segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells) (u ()))
    (readsOff_keyRoot segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells))
    fun k => ¬ Function.Injective k.2
  have k3 := keyEvent_eq unitDraw (itemPt : Answer → Item I E C → FavPoint Mn I E C)
    (fun r j j' h => congrArg Prod.snd (itemPt_injective (a₁ := (r, j)) (a₂ := (r, j')) h))
    (keyOf segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells))
    (readsOff_keyOf segwitLen (enc segwitTag) (dec segwitTag) (favX Lw cells))
    fun k => ¬ Function.Injective k.2
  rw [idealKeygen_seed] at k1
  rw [idealKeygen_root] at k2
  rw [prEvent_idealKeygen_keyOf] at k3
  calc _ = _ := k1.trans (k2.trans k3)
    _ ≤ _ := pk_not_injective_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) _ segwit_hL
        segwit_hlen hcoh_favilla (2 ^ 96) (hinj_of segwit_shaped) (hfib _ _)
    _ ≤ ((E.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
          ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) *
            ((∑ e : Fin E, segwitLen e : ℕ) : ℝ≥0∞) / Fintype.card Answer +
          ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer := by
        gcongr
        exact (not_injective_avg_le _ _ _ (favilla_mix Lw cells C) _ fun b hb =>
          guessBound_blockSecrets (favBlock (E := E) Lw) favDerive_injective b
            (mem_support_blockLaw (favBlock (E := E) Lw) (freePart Lw) cells hb)).trans
          (by gcongr; exact favilla_avg hE Lw hm cells C)
    _ ≤ _ := favilla_num_coincide hE

end main

end Introspection.PQSB
