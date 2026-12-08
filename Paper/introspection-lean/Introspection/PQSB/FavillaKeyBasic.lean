import Introspection.Malleable.Chain.FavBlock
import Introspection.Malleable.Chain.FavKeyBasic
import Introspection.PQSB.Sampling
import Introspection.PQSB.Numeric
import Mathlib.Data.Nat.Size

/-! The Favilla KEY on PQSB-segwit, as its code derives a vault (`pqv_derive`, `pqv_coarse` and
    `pqv_export` in `g0/src/pqv.c` of favilla-key): the definitions of the instance of
    `Chain/FavKeyBasic.lean`.

    * A try (`keyTry`) is the first 32 bytes of `HMAC-SHA512(root, "scal" | index | level | j |
      ctr)`, an answer of the oracle at an item point; the KEY reads it as a big-endian integer,
      keeps its low `keyBits` bits (`keyBits = u_bitlen(spread)` for `spread = freeWidth`), and
      accepts it when the result is below `freeWidth`. The tries of entry `j` are the counters
      `0, ..., C` (`C = 65` in the code: 66 tries, then `PQV_E_INTERNAL`).
    * The secret of entry `i` with offset `o` (`keySec`) is the opening `DER(RX, s) | 0x01` of
      `s = lo + width·cell + o` (`scalar`), the cell being `cells w i` for the values `w` of the
      other items; in the code the cells are the Fisher-Yates order of the `"perm"` items, one
      such function. `keySec`, `keySecrets` and `favillaMulti_block_le` are stated for `N`
      entries in `E` cells: one vault has `N = E`, `V` vaults of `E` commitments each have
      `N = V·E` (`PQSB/FavillaKeyMulti.lean`).
    * The co-signature key is accepted (`ckeyOk`) when one of its tries `ck c` (`"ckey"`, item
      `0`, counter `c ≤ C`) is a valid secp256k1 secret key, `0 < key < n` (`keyValid`).
    * `favillaKey` is the scheme of the KEY: `keyGen` with these, on the chain of PQSB-segwit
      (`segwitLen`, commitments `HASH160` of the openings); its secrets argument `keySecrets`
      (uniform other values, uniform offsets) is never read by the game.
    * The adversary receives the commitments and `keyLeak`: `s >> 204` of every scalar, read from
      its opening (`leakOf`), and the values of all the items other than the vault's scalar
      items.

    The numerics that this model shares with the first model of issue #7
    (`Legacy/FavillaFirst/AtRest.lean`) come first: answers as integers (`aval`, `favDerive`,
    `leakOf`), cells and blocks (`freePart`, `favBlock`, `card_image_favBlock_le`, `nIn_le`),
    the bound for the secrets of uniform scalars in given blocks (`blockGen_le` for any cut of
    the answers and any leak of a block, `favillaMulti_block_le` for the blocks `favBlock`, and
    `favilla_block_le` for `N = E`) and its numbers (`favilla_num`, `favilla_eps_le`,
    `favilla_num_coincide` with `collMulti`, `inv_two_pow_add`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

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
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N E t : ℕ}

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

/-- Given the blocks `b` of any cut `blk` of the answers, the game against the secrets of uniform
    scalars in the blocks, with the leak `lamb` of each block, is at most the bound of
    `favilla_block_le`, with the guessing probability `epsBlock blk b`. -/
theorem blockGen_le {E C t : ℕ} {Λb Λ₁ : Type} [DecidableEq Λb] (blk : Answer → Λb)
    (lamb : Λb → Λ₁)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × (Fin E → Λ₁)) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (b : Fin E → Λb) (hb : ∃ s, blkV blk s = b) :
    Pr{let w ← experiment (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (blockSecrets blk favDerive b) allowed adm ht) (fun p => adv (p, fun i => lamb (b i)))}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (blockSecrets blk favDerive b) allowed adm ht) w.1 w.2.1 w.2.2 ∧
        Function.Injective w.2.1.2] ≤
      favC0 E Q + favC1 E Q * epsBlock blk b := by
  have hε := guessBound_blockSecrets blk favDerive_injective b hb
  have h20 : ∀ x ∈ support (blockSecrets blk favDerive b), ∀ e, (x e).val.length ≠ 20 := by
    intro x hx e
    obtain ⟨s, _, rfl⟩ := mem_support_blockSecrets blk hb hx
    exact length_favDerive (s e)
  refine (advantage_distinct_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
    (blockSecrets blk favDerive b) allowed adm ht segwit_hL segwit_hlen hcoh_favilla
    (2 ^ 96) (hinj_of segwit_shaped) (hfib _ _) (hdisj_of segwit_shaped _ h20)
    (epsBlock blk b) hε (fun p => adv (p, fun i => lamb (b i))) Q
    fun p a ha => hQ _ a ha).trans ?_
  calc _ ≤ (Q : ℝ≥0∞) *
          ((∑ e : Fin E, (segwitLen e - 1 + 2 ^ 96 * min (segwitLen e) 1) : ℕ) : ℝ≥0∞) /
            Fintype.card Answer +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer +
        ((Q + 1 : ℕ) : ℝ≥0∞) * ((E : ℝ≥0∞) * epsBlock blk b +
          ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Answer) +
        (((E.choose 2 : ℕ) : ℝ≥0∞) * epsBlock blk b +
          ((∑ e : Fin E, (segwitLen e - 1) : ℕ) : ℝ≥0∞) *
            ((∑ e : Fin E, segwitLen e : ℕ) : ℝ≥0∞) / Fintype.card Answer) := by
        gcongr
        exact CommitReveal.not_injective_le _ _ hε
    _ = _ := by unfold favC0 favC1; ring

/-- Given the blocks `b`, the game is the game of `advantage_distinct_le` with the secrets of
    uniform scalars in the blocks, for `N` entries in the `E₀` cells (`favilla_block_le` is the
    case `N = E₀`). -/
theorem favillaMulti_block_le (Lw E₀ C : ℕ)
    (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I N C) Answer ((Fin N → Bytes) × (Fin N → Fin (2 ^ 52)))
      (Sel N) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (b : Fin N → Fin (2 ^ 52) × Option (Fin E₀))
    (hb : ∃ s, blkV (favBlock (E := E₀) Lw) s = b) :
    Pr{let w ← experiment (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (blockSecrets (favBlock (E := E₀) Lw) favDerive b) allowed adm ht)
        (fun p => adv (p, fun i => (b i).1))}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (blockSecrets (favBlock (E := E₀) Lw) favDerive b) allowed adm ht) w.1 w.2.1 w.2.2 ∧
        Function.Injective w.2.1.2] ≤
      favC0 N Q + favC1 N Q * epsBlock (favBlock (E := E₀) Lw) b :=
  blockGen_le (favBlock (E := E₀) Lw) Prod.fst allowed adm ht adv Q hQ b hb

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
      favC0 E Q + favC1 E Q * epsBlock (favBlock (E := E) Lw) b :=
  favillaMulti_block_le Lw E C allowed adm ht adv Q hQ b hb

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

/-- `E·(2^-204 + 2·2^-200) ≤ 2^-190` for `E ≤ 110`: the average guessing probability of the
    blocks (`offGenMulti_le`) is at most `2^-190`. -/
theorem favilla_eps_le {E : ℕ} (hE : E ≤ 110) :
    (E : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) ≤ (2 ^ 190)⁻¹ := by
  calc _ ≤ 110 * ((2 ^ 204 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 200)⁻¹) := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top]) (by simp)).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
        norm_num

/-- The terms of `pk_not_injective_le` for `N` entries and the guessing probability `2^-190`: two
    of the `N` commitments are equal with probability at most `collMulti N`.
    `favilla_num_coincide` is the bound `2^-147` for `N ≤ 110`. -/
noncomputable def collMulti (N : ℕ) : ℝ≥0∞ :=
  ((N.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 190)⁻¹ +
    ((∑ e : Fin N, (segwitLen e - 1) : ℕ) : ℝ≥0∞) * ((∑ e : Fin N, segwitLen e : ℕ) : ℝ≥0∞) /
      Fintype.card Answer +
    ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) * ((2 ^ 96 : ℕ) : ℝ≥0∞) / Fintype.card Answer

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

/-! ## The KEY on PQSB-segwit -/

/-- `u_bitlen(spread)`: the number of bits of the free width, the bits that the KEY keeps of
    each try. -/
def keyBits (Lw E : ℕ) : ℕ := Nat.size (freeWidth Lw E)

/-- One try of the sampler: the answer read as a big-endian integer and masked to its low `k`
    bits, accepted when the result is below `m`, as an offset in `Fin m`. -/
def keyTry (k m : ℕ) (y : Answer) : Option (Fin m) :=
  if h : aval y % 2 ^ k < m then some ⟨aval y % 2 ^ k, h⟩ else none

/-- `secp256k1_ec_seckey_verify`: 32 bytes, read big-endian, are a secret key when
    `0 < key < n`. -/
def keyValid (y : Answer) : Prop := 0 < aval y ∧ aval y < curveOrder

section defs
variable {Mn I : Type} {N E C t : ℕ}

/-- The secret of entry `i` of the `N` entries with the offset `o`: the opening of the scalar
    `lo + width·cell + o`, in the cell `cells w i` of the `E` cells, for the values `w` of the
    other items. One vault has `N = E`; `V` vaults of `E` commitments each have `N = V·E`. -/
def keySec (Lw : ℕ) (cells : (I → Answer) → Fin N → Fin E) (w : I → Answer) (i : Fin N)
    (o : Fin (freeWidth Lw E)) : Bytes :=
  opening (scalar Lw E (cells w i) o)

/-- The co-signature key is accepted within its tries `ck c`, `c ≤ C`. -/
def ckeyOk (ck : Fin (C + 1) → I) (w : I → Answer) : Prop := ∃ c, keyValid (w (ck c))

variable [Fintype I]

/-- The secrets of uniform other values and independent uniform offsets. -/
noncomputable def keySecrets (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin N → Fin E) : ProbComp (Fin N → Bytes) :=
  Redraw.oneShot (draw I Answer) (keySec Lw cells)

variable [Fintype Mn] [DecidableEq Mn] [DecidableEq I]

/-- The Favilla KEY on PQSB-segwit: the words `m ← mnemonic`, the seed, the root, the values of
    the items, then the vault: the scalars sampled with `keyTry` within `C + 1` tries, the
    secrets `keySec`, the commitments, and the co-signature key accepted with `ckeyOk`. -/
noncomputable def favillaKey (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme (FavPoint Mn I E C) Answer (Vault E Bytes (I → Answer)) (Fin E → Bytes) (Sel E)
      Bytes t :=
  coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells) allowed
    adm ht Vault.key
    (keyGen segwitLen (enc segwitTag) (dec segwitTag) (keyTry (keyBits Lw E) (freeWidth Lw E))
      (keySec Lw cells) (ckeyOk ck) mnemonic)

end defs

/-- What the adversary receives beside the commitments: `s >> 204` of every scalar, read from
    its opening, and the values of all the items other than the vault's scalar items. -/
noncomputable def keyLeak {I : Type} {E : ℕ} (v : Vault E Bytes (I → Answer)) :
    (Fin E → Fin (2 ^ 52)) × (I → Answer) :=
  (fun i => leakOf (v.key.1 i), v.other)

end Introspection.PQSB
