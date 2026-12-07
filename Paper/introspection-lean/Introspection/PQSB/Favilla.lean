import Introspection.Malleable.Chain.FavSwap
import Introspection.Malleable.Chain.FavHit
import Introspection.Malleable.Chain.FavLeak
import Introspection.Malleable.Chain.FavBlock
import Introspection.Malleable.Chain.FavGuess
import Introspection.Malleable.Chain.FavSymm
import Introspection.Malleable.Chain.FavMass
import Introspection.PQSB.Sampling
import Introspection.Malleable.Chain.Rerun

/-! Security at rest of a PQSB-segwit lock whose secrets the Favilla hardware key derives
    from its recovery words, while a phone holds the top bits of every scalar (issue #7 of
    PQSB). This model follows the derivation as first described in issue #7.
    `PQSB/FavillaKey.lean` models the KEY as its code (`pqv.c`) derives a vault, and
    supersedes this file for the KEY's code.

    Key derivation (`favilla` below; `favKeygen` and `favSecrets` in `Chain/FavBasic.lean`).
    One uniform oracle on tagged points
    (`FavPoint`): the chain points of PQSB-segwit and the three levels of the key derivation,
    each with a tag of its own. The recovery words `m ← mnemonic` take each value with
    probability at most `κ`; the seed is `k₁ = H (seedPt m)` (PBKDF2 as one call, which only
    helps the adversary), the root `k₂ = H (rootPt k₁)`, and the value of item `j` is
    `H (itemPt k₂ j)`: the cell-order items `I`, then the item `(i, c)` of scalar `i` and
    counter `c ≤ C`. The cells (of the `E` cells of PQSB-segwit) are any function `cells`
    of the cell-order values. Scalar `i` is the first value of its items, read as a
    big-endian integer (`aval`), in the free part of its cell (`freePart`, an interval of
    `freeWidth Lw E ≥ 2^200` integers), else the value at counter `C`; its secret is its
    opening (`favDerive`). The co-signature key is outside the chain scheme.

    Leak. The adversary receives the commitments and `s >> 204` for every scalar `s`, read
    back from its opening (`favLeak`, `leakOf`).

    * `favilla_at_rest_distinct`: for every cap `C`, `E ≤ 110` and every adversary that
      makes at most `Q` queries,
      `advantageLeakDistinct ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152`. This is the probability
      of the joint event that the adversary wins and the commitments are pairwise
      distinct. It covers a KEY that refuses a key with two equal commitments and stops;
      a KEY that derives again after a refusal is not covered.
    * `favilla_at_rest`: `advantageLeak ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152 + 2^-147`; the
      last term bounds two equal commitments, which the Favilla builder is not known to
      refuse.

    Proof. Three KDF steps (`Fav.swap_le`, `Fav.hit_le`): the seed, the root and the values
    are replaced by independent uniform answers, at a cost of `Q·κ`, `Q·2^-256` and
    `Q·2^-256`; the key generation is then `Chain.scheme` with the secrets of independent
    uniform values (`keyScheme_idealKeygen`). Blocks (`favBlock`): the top bits of the
    integer and the cell whose free part holds it. The point mass of the scalars is the same
    on vectors with the same blocks (`Fav.scalars_const`), so the secrets are the law of the
    blocks followed by independent uniform scalars in the blocks (`Fav.favSecrets_eq_mix`).
    Given its block, the guessing probability is at most `epsBlock`, a sum over the entries
    of one over the size of their block (`Fav.guessBound_blockSecrets`),
    and the leak game is at most the average of the bound of `advantage_distinct_le`
    (`Fav.leak_avg_le`), which is affine in `ε`. The average of `epsBlock` is at most
    `E·(nIn/m + nAll/2^256) ≤ 2^-190` (`Fav.sum_epsBlock_le`): at most `m/2^204 + 2`
    blocks meet a free part (`card_image_favBlock_le`) and there are at most
    `2^52·(E + 1)` blocks. The typed form adds the probability of two equal commitments
    (`Fav.advantageLeak_le`, `Fav.keyEvent_eq`, `pk_not_injective_le`).

    Not modelled. Queries are classical only; HMAC-SHA512 and PBKDF2 are random oracles at
    tagged points, and their outputs are 32-byte answers; each query of the adversary is one
    full evaluation at one point. This is a random-oracle statement, not the PRF argument:
    HMAC keyed by the root as a PRF covers only the last level, while the root step (public
    key, secret message) and PBKDF2 (low-entropy key) would need other assumptions in the
    standard model. The model follows the derivation as first described in issue #7, not
    the source of the KEY; `PQSB/FavillaKey.lean` follows `pqv.c`. The sampler tries the
    counters `0, 1, ..., C`, reads the 32 bytes of a try as a big-endian integer, and keeps
    the first one that lies in the free part, else the value at counter `C`; a KEY that
    masks the bytes, adds an offset or maps them to an offset in the cell is not covered
    here (`PQSB/FavillaKey.lean` covers the masking sampler of `pqv.c`). The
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

/-- Proves an inequality between finite values of `ℝ≥0∞` built from numerals and casts of
    natural numbers by reading it in `ℝ` (as in `AtRest.lean`). -/
local macro "toReal_le" : tactic => `(tactic| (
  refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])).mp ?_
  simp [ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.div_eq_top]
  linarith))

/-! ## Scalars read from answers -/

/-- An answer read as a big-endian integer. -/
def aval (y : Answer) : ℕ := finFunctionFinEquiv fun i => y (Fin.rev i)

theorem aval_lt (y : Answer) : aval y < 2 ^ 256 :=
  lt_of_lt_of_eq (finFunctionFinEquiv fun i => y (Fin.rev i)).isLt (by norm_num)

theorem aval_injective : Function.Injective aval := by
  intro y y' h
  have h' := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  simpa using congrFun h' (Fin.rev i)

/-- The answer of an integer: its 32 big-endian bytes. -/
def ofVal (n : ℕ) : Answer :=
  fun i => finFunctionFinEquiv.symm (Fin.ofNat (256 ^ 32) n) (Fin.rev i)

theorem aval_ofVal {n : ℕ} (hn : n < 2 ^ 256) : aval (ofVal n) = n := by
  simp only [aval, ofVal, Fin.rev_rev, Equiv.apply_symm_apply, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq hn (by norm_num))

/-- The secret of an answer: the opening of its integer. -/
def favDerive (y : Answer) : Bytes := opening (aval y)

theorem favDerive_injective : Function.Injective favDerive :=
  fun y y' h => aval_injective (opening_injOn (aval_lt y) (aval_lt y') h)

theorem length_favDerive (y : Answer) : (favDerive y).val.length ≠ 20 := by
  have := length_opening (aval y)
  unfold favDerive
  omega

/-- The integer below `2^256` whose opening is `b` (`0` when there is none). -/
noncomputable def unopen (b : Bytes) : ℕ := Function.invFunOn opening (Set.Iio (2 ^ 256)) b

theorem unopen_opening {s : ℕ} (hs : s < 2 ^ 256) : unopen (opening s) = s :=
  opening_injOn.leftInvOn_invFunOn hs

/-- `s >> 204`: the top bits of a scalar below `2^256`, which the phone learns. -/
def topBits (s : ℕ) : Fin (2 ^ 52) := Fin.ofNat (2 ^ 52) (s / 2 ^ 204)

/-- The leak of a secret: the top bits of the scalar whose opening it is. -/
noncomputable def leakOf (b : Bytes) : Fin (2 ^ 52) := topBits (unopen b)

theorem leakOf_favDerive (y : Answer) : leakOf (favDerive y) = topBits (aval y) := by
  rw [leakOf, favDerive, unopen_opening (aval_lt y)]

/-! ## Cells and blocks -/

/-- The top bits of the integers of an interval of length `m` take at most `m/d + 2`
    values. -/
theorem card_image_div_le (a m d : ℕ) :
    ((Finset.Ico a (a + m)).image (· / d)).card ≤ m / d + 2 := by
  calc _ ≤ (Finset.Icc (a / d) ((a + m) / d)).card := by
        refine Finset.card_le_card fun t ht => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
        rw [Finset.mem_Ico] at hy
        exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hy.1, Nat.div_le_div_right hy.2.le⟩
    _ = (a + m) / d + 1 - a / d := Nat.card_Icc _ _
    _ ≤ m / d + 2 := by
        have := Nat.add_div_le_div_add_div_add_one a m d
        generalize (a + m) / d = x at this ⊢
        generalize a / d = x' at this ⊢
        generalize m / d = x'' at this ⊢
        omega

section cells
variable {E : ℕ} (Lw : ℕ)

/-- The free part of cell `c` of `E`: the answers whose integer is `scalar Lw E c o` for an
    offset `o < freeWidth Lw E`. Irreducible: unfolding it unfolds the enumeration of all
    answers. -/
@[irreducible] def freePart (c : Fin E) : Finset Answer :=
  Finset.univ.filter fun y =>
    scalar Lw E c 0 ≤ aval y ∧ aval y < scalar Lw E c 0 + freeWidth Lw E

theorem mem_freePart {c : Fin E} {y : Answer} :
    y ∈ freePart Lw c ↔ scalar Lw E c 0 ≤ aval y ∧ aval y < scalar Lw E c 0 + freeWidth Lw E := by
  unfold freePart
  rw [Finset.mem_filter_univ]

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

/-- The free parts of distinct cells are disjoint. -/
theorem freePart_eq {c c' : Fin E} {y : Answer} (h : y ∈ freePart Lw c)
    (h' : y ∈ freePart Lw c') : c = c' := by
  rw [mem_freePart] at h h'
  refine Fin.ext (scalar_cell_eq Lw (n := E) (o := aval y - scalar Lw E c 0)
    (o' := aval y - scalar Lw E c' 0) (by omega) (by omega) ?_)
  unfold scalar at h h' ⊢
  omega

/-- The cell whose free part holds the answer, if any. -/
noncomputable def cellOf (y : Answer) : Option (Fin E) :=
  @dite _ (∃ c : Fin E, y ∈ freePart Lw c) (Classical.propDecidable _) (fun h => some h.choose)
    fun _ => none

theorem cellOf_eq {c : Fin E} {y : Answer} (h : y ∈ freePart Lw c) : cellOf Lw y = some c := by
  have hex : ∃ c' : Fin E, y ∈ freePart Lw c' := ⟨c, h⟩
  rw [cellOf, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (freePart_eq Lw hex.choose_spec h)

theorem mem_of_cellOf {c : Fin E} {y : Answer} (h : cellOf Lw y = some c) :
    y ∈ freePart Lw c := by
  by_cases hex : ∃ c' : Fin E, y ∈ freePart Lw c'
  · rw [cellOf, dite_eq_left_of_eq_true (eq_true hex)] at h
    cases h
    exact hex.choose_spec
  · simp [cellOf, hex] at h

/-- The block of an answer: the top bits of its integer, and the cell whose free part holds
    it. -/
noncomputable def favBlock (y : Answer) : Fin (2 ^ 52) × Option (Fin E) :=
  (topBits (aval y), cellOf Lw y)

/-- A block lies inside or outside each free part. -/
theorem favBlock_free (γ : Fin E) (y y' : Answer) (h : favBlock (E := E) Lw y = favBlock Lw y') :
    y ∈ freePart Lw γ ↔ y' ∈ freePart Lw γ := by
  have hc : cellOf Lw y = cellOf Lw y' := congrArg Prod.snd h
  exact ⟨fun hy => mem_of_cellOf Lw (hc.symm.trans (cellOf_eq Lw hy)),
    fun hy => mem_of_cellOf Lw (hc.trans (cellOf_eq Lw hy))⟩

/-- At most `m/2^204 + 2` blocks meet a free part. -/
theorem card_image_favBlock_le (γ : Fin E) :
    ((freePart Lw γ).image (favBlock (E := E) Lw)).card ≤ freeWidth Lw E / 2 ^ 204 + 2 := by
  calc _ ≤ (((Finset.Ico (scalar Lw E γ 0) (scalar Lw E γ 0 + freeWidth Lw E)).image
          (· / 2 ^ 204)).image
            fun t => (Fin.ofNat (2 ^ 52) t, (some γ : Option (Fin E)))).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨aval y / 2 ^ 204, Finset.mem_image.mpr ⟨aval y,
          Finset.mem_Ico.mpr ((mem_freePart Lw).mp hy), rfl⟩, ?_⟩
        rw [favBlock, cellOf_eq Lw hy]
        rfl
    _ ≤ _ := Finset.card_image_le
    _ ≤ _ := card_image_div_le _ _ _

/-- There are at most `2^52·(E + 1)` blocks. -/
theorem card_image_favBlock_univ :
    (Finset.univ.image (favBlock (E := E) Lw)).card ≤ 2 ^ 52 * (E + 1) :=
  (Finset.card_le_univ _).trans (by simp)

/-- `(m/2^204 + 2)/m ≤ 2^-204 + 2·2^-200` for `m ≥ 2^200`. -/
theorem nIn_le {m : ℕ} (hm : 2 ^ 200 ≤ m) :
    ((m / 2 ^ 204 + 2 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ ≤ (2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹ := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by
    have : 0 < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this.ne'
  have h1 : ((m / 2 ^ 204 : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) / 2 ^ 204 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast Nat.div_mul_le_self m (2 ^ 204)
  push_cast
  rw [add_mul]
  gcongr
  · calc ((m / 2 ^ 204 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹
          ≤ (m : ℝ≥0∞) / 2 ^ 204 * (m : ℝ≥0∞)⁻¹ := by gcongr
      _ = (2 ^ 204)⁻¹ := by
          rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel hm0 (by simp), mul_one]
  · exact_mod_cast hm

end cells

/-! ## The scheme -/

/-- The points of the oracle of Favilla on PQSB-segwit. -/
abbrev FavPoint (Mn I : Type) (E C : ℕ) := Pt Point Mn Answer (Item I E C)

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

/-- The terms of the bound of `advantage_distinct_le` for PQSB-segwit that do not depend on
    `ε`. -/
noncomputable def favC0 (E Q : ℕ) : ℝ≥0∞ :=
  (Q : ℝ≥0∞) * ((∑ e : Fin E, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) : ℕ) : ℝ≥0∞) /
      Fintype.card Answer +
    ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer +
    ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) /
      Fintype.card Answer) +
    ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) * ((∑ e : Fin E, segwitLen e : ℕ) : ℝ≥0∞) /
      Fintype.card Answer

/-- The factor of `ε` in the bound of `advantage_distinct_le`, with two equal secrets
    bounded by `(E choose 2)·ε`. -/
noncomputable def favC1 (E Q : ℕ) : ℝ≥0∞ :=
  ((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) + ((E.choose 2 : ℕ) : ℝ≥0∞)

omit [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] in
theorem hcoh_favilla {C : ℕ} : ∀ (e : Fin E) (k : ℕ) (b : Bytes) (e' : Fin E) (k' : ℕ) (b' : Bytes),
    (chainPt (enc segwitTag) e k b : FavPoint Mn I E C) = chainPt (enc segwitTag) e' k' b' →
      b = b' ∧ dec segwitTag e k = dec segwitTag e' k' :=
  fun e k b e' k' b' h => enc_coh segwitTag e k b e' k' b' (Sum.inl_injective h)

/-- Given the blocks `b`, the game is the game of `advantage_distinct_le` with the secrets of
    uniform scalars in the blocks. -/
theorem favilla_block_le (Lw C : ℕ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × (Fin E → Fin (2 ^ 52)))
      (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (b : Fin E → Fin (2 ^ 52) × Option (Fin E)) (hb : ∃ s, blkV (favBlock (E := E) Lw) s = b) :
    Pr{let w ← experiment (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (blockSecrets (favBlock (E := E) Lw) favDerive b) allowed adm ht)
        (fun p => adv (p, fun i => (b i).1))}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (blockSecrets (favBlock (E := E) Lw) favDerive b) allowed adm ht) w.1 w.2.1 w.2.2 ∧
        Function.Injective w.2.1.2] ≤
      favC0 E Q + favC1 E Q * epsBlock (favBlock (E := E) Lw) b := by
  have hε := guessBound_blockSecrets (favBlock (E := E) Lw) favDerive_injective b hb
  have h20 : ∀ x ∈ support (blockSecrets (favBlock (E := E) Lw) favDerive b), ∀ e,
      (x e).val.length ≠ 20 := by
    intro x hx e
    obtain ⟨s, _, rfl⟩ := mem_support_blockSecrets (favBlock (E := E) Lw) hb hx
    exact length_favDerive (s e)
  refine (advantage_distinct_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (blockSecrets (favBlock (E := E) Lw) favDerive b) allowed adm ht segwit_hL segwit_hlen
    hcoh_favilla
    (2 ^ 96) (hinj_of segwit_shaped) (hfib _ _) (hdisj_of segwit_shaped _ h20)
    (epsBlock (favBlock (E := E) Lw) b) hε (fun p => adv (p, fun i => (b i).1)) Q
    fun p a ha => hQ _ a ha).trans ?_
  calc _ ≤ (Q : ℝ≥0∞) *
          ((∑ e : Fin E, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) : ℕ) : ℝ≥0∞) /
            Fintype.card Answer +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer +
        ((Q + 1 : ℕ) : ℝ≥0∞) * ((E : ℝ≥0∞) * epsBlock (favBlock (E := E) Lw) b +
          ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Answer) +
        (((E.choose 2 : ℕ) : ℝ≥0∞) * epsBlock (favBlock (E := E) Lw) b +
          ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) *
            ((∑ e : Fin E, segwitLen e : ℕ) : ℝ≥0∞) / Fintype.card Answer) := by
        gcongr
        exact CommitReveal.not_injective_le _ _ hε
    _ = _ := by unfold favC0 favC1; ring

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

end main

/-! ## Numbers -/

theorem favilla_sums {E : ℕ} (hE : E ≤ 110) :
    ∑ e : Fin E, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) ≤ 110 * (1 + 2 ^ 96) ∧
      ∑ e : Fin E, (segwitLen e - 1) ≤ 110 ∧ ∑ e : Fin E, segwitLen e ≤ 220 ∧
      E.choose 2 ≤ 5995 ∧ E * (E - 1) / 2 ≤ 5995 := by
  have hρ : E * (E - 1) / 2 ≤ 5995 :=
    (Nat.div_le_div_right (Nat.mul_le_mul hE (Nat.sub_le_sub_right hE 1))).trans (by norm_num)
  refine ⟨?_, ?_, ?_, by rw [Nat.choose_two_right]; exact hρ, hρ⟩
  · simp only [segwitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul hE (by norm_num)
  · simp [segwitLen]; omega
  · simp [segwitLen]; omega

/-- The terms of the leak game: at most `(Q + 1)·2^-152` for `E ≤ 110` and the average
    guessing probability `2^-190`. -/
theorem favilla_num {E : ℕ} (hE : E ≤ 110) (Q : ℕ) :
    favC0 E Q + favC1 E Q * (2 ^ 190)⁻¹ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨hW, hA, hE', hC, -⟩ := favilla_sums hE
  unfold favC0 favC1
  rw [card_answer]
  calc _ ≤ (Q : ℝ≥0∞) * ((110 * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((110 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((110 : ℕ) : ℝ≥0∞) * ((220 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * 110 + ((5995 : ℕ) : ℝ≥0∞)) * (2 ^ 190)⁻¹ := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by toReal_le

/-- Two equal commitments: at most `2^-147` for `E ≤ 110`. -/
theorem favilla_num_coincide {E : ℕ} (hE : E ≤ 110) :
    ((E.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
      ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) * ((∑ e : Fin E, segwitLen e : ℕ) : ℝ≥0∞) /
        Fintype.card Answer +
      ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer ≤
      (2 ^ 147)⁻¹ := by
  obtain ⟨-, hA, hE', hC, hρ⟩ := favilla_sums hE
  rw [card_answer]
  calc _ ≤ ((5995 : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
        ((110 : ℕ) : ℝ≥0∞) * ((220 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((5995 : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ ≤ _ := by toReal_le

theorem inv_two_pow_add : (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 256)⁻¹ = (2 ^ 255)⁻¹ := by
  rw [pow_succ, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two,
    mul_one]


/-! ## Security at rest -/

section main
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E t : ℕ}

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
