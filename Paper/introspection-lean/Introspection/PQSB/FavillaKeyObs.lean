import Introspection.PQSB.FavillaKeyBlock
import Introspection.PQSB.FavillaKeyView

/-! The Favilla KEY on PQSB-segwit: the leak game with an observation of each offset.

    * `offGenObs_le`: the game of `offGen_le` (`PQSB/FavillaKeyBlock.lean`) in which the
      adversary also receives, for every entry `i`, an observation `π (o i)` of the offset `o i`
      of its scalar, for any `π : ℕ → Ω` with at most `33` values (`offGenObs`; `withView` is in
      `Chain/FavKeySample.lean` and `viewLeak` in `PQSB/FavillaKeyView.lean`). The adversary,
      which receives the commitments, `s >> 204` of every scalar, the values of all the other
      items and these observations, wins with pairwise distinct commitments with probability at
      most `favC0 E Q + favC1 E Q·2^-187`.

    Proof plan. `offGen_le` is not a black box here: `π (o i)` is a function of the secret that
    `s >> 204` does not determine. Its proof is run again with finer blocks.
    * `cellLeak_le`: the leak game for fixed cells `c`, as the `hw` part of `offGen_le`, for any
      cut `blk` of the answers into blocks and any leak `lamb` of a block: the case `N = E₀` of
      `cellLeakMulti_le` (`PQSB/FavillaKeyBlock.lean`). The secrets are the mixture over the
      blocks `blk` of uniform scalars in the blocks (`eq_blockMix`); `leak_avg_le` averages
      `blockGen_le` (`PQSB/FavillaKeyBasic.lean`); the average of `epsBlock` is at most `E·N/m`
      when at most `N` blocks meet a free part (`sum_inv_card_fibre_le`).
    * The refined block `obsBlock Lw π y = (favBlock Lw y, obsOf Lw π y)`, where `obsOf` is `π`
      of the offset of `y` in its cell. It decides the membership in every free part
      (`obsBlock_free`), the leak of the secret of a scalar of the free part of `c i` (its top
      bits and `π` of its offset, `obsBlock_leak`) is a function of it, and at most
      `(m/2^204 + 2)·33` of the blocks meet a free part (`card_image_obsBlock_le`).
    * `obs_num`: `E·33·(m/2^204 + 2)/m ≤ 2^-187` for `E ≤ 110` and `m ≥ 2^200` (`nIn_le`).
    * `offGenObs_le`: draw the other values `w` first (`prEvent_bind_bind_swap`). For each `w`,
      the adversary of the statement runs inside the leak game of `cellLeak_le` as
      `fun p => adv (p.1, (fun i => (p.2 i).1, (w, fun i => some (p.2 i).2)))`, which makes at
      most `Q` queries; the offset read from the secret of entry `i` is `o i` (`obs_keySec`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## Refined blocks -/

section blocks
variable {E : ℕ} (Lw : ℕ) {Ω : Type} (π : ℕ → Ω)

/-- The observation of the offset of an answer: `π` of the offset of its scalar in its cell
    (`π 0` when no cell holds it). -/
noncomputable def obsOf (y : Answer) : Ω :=
  match cellOf (E := E) Lw y with
  | some γ => π (aval y - scalar Lw E γ 0)
  | none => π 0

/-- The refined block of an answer: its block and the observation of its offset. -/
noncomputable def obsBlock (y : Answer) : (Fin (2 ^ 52) × Option (Fin E)) × Ω :=
  (favBlock Lw y, obsOf (E := E) Lw π y)

/-- On the free part of cell `γ`, the observation of an answer is `π` of its offset. -/
theorem obsOf_eq {γ : Fin E} {y : Answer} (hy : y ∈ freePart Lw γ) :
    obsOf (E := E) Lw π y = π (aval y - scalar Lw E γ 0) := by
  simp only [obsOf, cellOf_eq Lw hy]

/-- The refined block of an answer decides the membership in every free part. -/
theorem obsBlock_free (γ : Fin E) (y y' : Answer)
    (h : obsBlock (E := E) Lw π y = obsBlock Lw π y') :
    y ∈ freePart Lw γ ↔ y' ∈ freePart Lw γ :=
  favBlock_free Lw γ y y' (congrArg Prod.fst h)

/-- At most `(m/2^204 + 2)·|Ω|` refined blocks meet a free part. -/
theorem card_image_obsBlock_le [Fintype Ω] [DecidableEq Ω] (γ : Fin E) :
    ((freePart Lw γ).image (obsBlock (E := E) Lw π)).card ≤
      (freeWidth Lw E / 2 ^ 204 + 2) * Fintype.card Ω := by
  calc _ ≤ (((freePart Lw γ).image (favBlock (E := E) Lw)) ×ˢ
          (Finset.univ : Finset Ω)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hy, Finset.mem_univ _⟩
    _ = ((freePart Lw γ).image (favBlock (E := E) Lw)).card * Fintype.card Ω := by
        rw [Finset.card_product, Finset.card_univ]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_image_favBlock_le Lw γ)

/-- On the free part of cell `γ`, the leak of the secret of an answer (its top bits and `π` of
    its offset) is a function of its refined block. -/
theorem obsBlock_leak (γ : Fin E) {y : Answer} (hy : y ∈ freePart Lw γ) :
    (leakOf (favDerive y), π (unopen (favDerive y) - scalar Lw E γ 0)) =
      ((obsBlock (E := E) Lw π y).1.1, (obsBlock (E := E) Lw π y).2) := by
  show _ = (topBits (aval y), obsOf (E := E) Lw π y)
  rw [obsOf_eq Lw π hy, leakOf_favDerive, favDerive, unopen_opening (aval_lt y)]

end blocks

/-- The offset read from the secret `keySec Lw cells w i o` is `o`. -/
theorem obs_keySec {I : Type} {E : ℕ} (Lw : ℕ) (cells : (I → Answer) → Fin E → Fin E)
    (w : I → Answer) (i : Fin E) (o : Fin (freeWidth Lw E)) :
    unopen (keySec Lw cells w i o) - scalar Lw E (cells w i) 0 = o.val := by
  rw [keySec, unopen_opening (scalar_lt Lw (cells w i).2 o.2)]
  unfold scalar
  omega

/-- `E·((m/2^204 + 2)·K)/m ≤ 2^-187` for `E ≤ 110`, `K ≤ 33` and `m ≥ 2^200`. -/
theorem obs_num {E K m : ℕ} (hE : E ≤ 110) (hK : K ≤ 33) (hm : 2 ^ 200 ≤ m) :
    (E : ℝ≥0∞) * ((((m / 2 ^ 204 + 2) * K : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) ≤ (2 ^ 187)⁻¹ := by
  calc _ = (E : ℝ≥0∞) * K * (((m / 2 ^ 204 + 2 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) := by
        rw [Nat.cast_mul]
        ring
    _ ≤ (110 : ℝ≥0∞) * 33 * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) :=
        mul_le_mul' (mul_le_mul' (by exact_mod_cast hE) (by exact_mod_cast hK)) (nIn_le hm)
    _ ≤ _ := by
        refine (ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top]) (by simp)).mp ?_
        simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
        norm_num

/-! ## The leak game for fixed cells -/

section leakgame
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}
  {Λb Λ₁ : Type} [DecidableEq Λb]

/-- For fixed cells `c`, the leak game against the secrets `sec i o = opening (scalar Lw E (c i) o)`
    of uniform offsets: the adversary receives the commitments and a leak `Lam i` of every
    secret, which on the free part of the cell `c i` is the function `lamb` of the block `blk` of
    its scalar. If the blocks decide the membership in every free part (`hfree`) and at most `N`
    of them meet a free part (`hN`), it wins with pairwise distinct commitments with probability
    at most `favC0 E Q + favC1 E Q·(E·N/m)`: the `hw` part of `offGen_le` (`cellLeakMulti_le`,
    for `N` entries in `E₀` cells). -/
theorem cellLeak_le [Fintype Λb] (Lw : ℕ) [NeZero (freeWidth Lw E)] (c : Fin E → Fin E)
    (blk : Answer → Λb) (lamb : Λb → Λ₁)
    (hfree : ∀ (γ : Fin E) (y y' : Answer), blk y = blk y' →
      (y ∈ freePart Lw γ ↔ y' ∈ freePart Lw γ))
    (sec : Fin E → Fin (freeWidth Lw E) → Bytes)
    (hsec : ∀ i o, sec i o = opening (scalar Lw E (c i) o))
    (Lam : Fin E → Bytes → Λ₁)
    (hLam : ∀ (i : Fin E) (y : Answer), y ∈ freePart Lw (c i) →
      Lam i (favDerive y) = lamb (blk y))
    (N : ℕ) (hN : ∀ γ : Fin E, ((freePart Lw γ).image blk).card ≤ N)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × (Fin E → Λ₁)) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let z ← experimentLeak (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        ((fun o i => sec i (o i)) <$> ($ᵗ (Fin E → Fin (freeWidth Lw E)))) allowed adm ht)
        (fun k i => Lam i (k.1 i)) adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        ((fun o i => sec i (o i)) <$> ($ᵗ (Fin E → Fin (freeWidth Lw E)))) allowed adm ht)
        z.1 z.2.1 z.2.2 ∧ Function.Injective z.2.1.2] ≤
      favC0 E Q + favC1 E Q * ((E : ℝ≥0∞) * ((N : ℝ≥0∞) * ((freeWidth Lw E : ℕ) : ℝ≥0∞)⁻¹)) :=
  cellLeakMulti_le Lw E c blk lamb hfree sec hsec Lam hLam N hN allowed adm ht adv Q hQ

end leakgame

section obs
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- `offGen` for the offsets below `m`, with `π` of every offset among the other values of the
    vault: uniform other values and independent uniform offsets, the adversary learns the
    observation `π (o i)` of each offset `o i`. -/
noncomputable def offGenObs {B D Y Ω : Type} {m : ℕ} [NeZero m] [SampleableType Y]
    (π : ℕ → Ω) (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
    (sec : (I → Y) → Fin E → Fin m → B) (okc : (I → Y) → Prop)
    (H : Pt D Mn Y (Item I E C) → Y) :
    ProbComp (Vault E B ((I → Y) × (Fin E → Option Ω))) := do
  let w ← draw I Y
  let o ← $ᵗ (Fin E → Fin m)
  return withView (offVault len enc dec sec okc w o H) fun i => some (π (o i).val)

/-- With uniform other values and uniform offsets, and the observation `π` of each offset
    (at most `33` values) given to the adversary, it wins with pairwise distinct commitments
    with probability at most `favC0 E Q + favC1 E Q·2^-187`. -/
theorem offGenObs_le (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (okc : (I → Answer) → Prop) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (hΩ : Fintype.card Ω ≤ 33) (π : ℕ → Ω)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × ((I → Answer) × (Fin E → Option Ω))))
      (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGenObs π segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc))
        viewLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] ≤
      favC0 E Q + favC1 E Q * (2 ^ 187)⁻¹ := by
  -- the secrets for the other values `w`
  let S : (I → Answer) → ProbComp (Fin E → Bytes) := fun w =>
    (fun o i => keySec Lw cells w i (o i)) <$> ($ᵗ (Fin E → Fin (freeWidth Lw E)))
  -- for each `w`, the leak game with the observations: `cellLeak_le` with the refined blocks
  have hw : ∀ w : I → Answer,
      Pr{let z ← experimentLeak (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          (S w) allowed adm ht) (fun k => fun i => (leakOf (k.1 i),
            π (unopen (k.1 i) - scalar Lw E (cells w i) 0)))
          (fun p => adv (p.1, (fun i => (p.2 i).1, (w, fun i => some (p.2 i).2))))}[
        wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (S w) allowed adm
          ht) z.1 z.2.1 z.2.2 ∧ Function.Injective z.2.1.2] ≤
        favC0 E Q + favC1 E Q * (2 ^ 187)⁻¹ := by
    intro w
    refine (cellLeak_le Lw (cells w) (obsBlock (E := E) Lw π) (fun b => (b.1.1, b.2))
      (obsBlock_free Lw π) (keySec Lw cells w) (fun _ _ => rfl)
      (fun i x => (leakOf x, π (unopen x - scalar Lw E (cells w i) 0)))
      (fun i y hy => obsBlock_leak Lw π (cells w i) hy)
      ((freeWidth Lw E / 2 ^ 204 + 2) * Fintype.card Ω) (card_image_obsBlock_le Lw π)
      allowed adm ht (fun p => adv (p.1, (fun i => (p.2 i).1, (w, fun i => some (p.2 i).2)))) Q
      fun p a ha => hQ _ a ha).trans ?_
    have hnum := obs_num hE hΩ hm
    gcongr
  have hk : ∀ (s : ProbComp (Fin E → Bytes)) (H : FavPoint Mn I E C → Answer),
      (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) s allowed adm ht).keygen
        H = (do let x ← s; return (x, pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          H x)) := fun _ _ => rfl
  have hpk : ∀ (s : ProbComp (Fin E → Bytes)) (k : (Fin E → Bytes) × (Fin E → Bytes)),
      (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) s allowed adm ht :
        Scheme (FavPoint Mn I E C) Answer _ _ (Sel E) Bytes t).pk k = k.2 := fun _ _ => rfl
  -- draw the other values first, then the game for each of them is `hw`
  simp only [experimentLeak, prEvent_norm, coreScheme_keygen, coreScheme_pk, offGenObs, offVault,
    withView, viewLeak, hk, hpk, S, obs_keySec] at hw ⊢
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun w _ => le_of_eq_of_le ?_ (hw w)
  simp only [Kdf.wins_scheme_secrets segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed
    adm ht (keySecrets Lw cells)
    ((fun o i => keySec Lw cells w i (o i)) <$> ($ᵗ (Fin E → Fin (freeWidth Lw E))))]

end obs

end Introspection.PQSB
