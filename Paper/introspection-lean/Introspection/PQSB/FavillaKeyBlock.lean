import Introspection.PQSB.FavillaKeyBasic
import Introspection.Malleable.Chain.Rerun

/-! The Favilla KEY on PQSB-segwit: the game with uniform other values and uniform offsets.

    * `offGenMulti_le`: the adversary, which receives the commitments, `s >> 204` of every
      scalar and the values of all the other items, wins with pairwise distinct commitments
      with probability at most `favC0 N Q + favC1 N Q·ε`, `ε = N·(2^-204 + 2·2^-200)`, for `N`
      entries in `E₀` cells (`V` vaults of `E₀` commitments each: `N = V·E₀`,
      `PQSB/FavillaKeyMulti.lean`), as in `favilla_at_rest_distinct`. `offGen_le` is the case
      `N = E₀ = E ≤ 110`, where `ε ≤ 2^-190` (`favilla_eps_le`).
    * `offGenMulti_not_injective`: two commitments are equal with probability at most
      `collMulti N`; `offGen_not_injective` is the case `N = E₀ = E ≤ 110`: at most `2^-147`.

    Proof plan, written for `E` entries in `E` cells (for `N` entries in `E₀` cells read `Fin N`
    for the entries and `Fin E₀` for the cells).
    * `offGenMulti_le`.
      1. Unfold `experimentLeak`, `coreScheme`, `offGen`, `offVault`, `keyLeak` (`prEvent_norm`):
         the game draws `H`, `w`, `o` and the tree of `adv (pk, (leak, w))`. Draw `w` first
         (`prEvent_bind_bind_swap`) and bound each `w` (`CommitReveal.prEvent_bind_le`).
      2. For fixed `w`, with `c = cells w`, the game is the leak game of `Chain.scheme` with the
         secrets `cellSecrets c = (fun o i => opening (scalar Lw E (c i) (o i))) <$> $ᵗ _`, the
         leak `fun k i => leakOf (k.1 i)` and the adversary `fun p => adv (p.1, (p.2, w))`, which
         makes at most `Q` queries (`Kdf.wins_scheme_secrets` changes the secrets argument of
         `wins`).
      3. Blocks. With `μ = (fun o i => ofVal (scalar Lw E (c i) (o i))) <$> $ᵗ _`,
         `cellSecrets c = (fun s i => favDerive (s i)) <$> μ` (`favDerive`, `aval_ofVal`,
         `scalar_lt`). The point mass of `μ` is the same on vectors with the same blocks
         `favBlock Lw` (both are `0` unless each `s i` lies in `freePart Lw (c i)`, which the
         block decides, `favBlock_free`; then both are `1/m^E`), so `eq_blockMix` gives
         `cellSecrets c =ᵈ (blkV (favBlock Lw) <$> μ) >>= blockSecrets (favBlock Lw) favDerive`.
      4. `leak_avg_le` with `f b i = (b i).1` (the leak of `blockSecrets b` is the top bits of
         `b`: `mem_support_blockSecrets`, `leakOf_favDerive`, as `favilla_hlam`) and the
         per-block bound `favillaMulti_block_le` (its hypothesis `∃ s, blkV _ s = b` holds on the
         support of the block law).
      5. The average of `epsBlock`: as `Fav.sum_epsBlock_le` (`Legacy/FavillaFirst/Blocks.lean`,
         with its lemmas `sum_prEvent_mul` and `sum_inv_card_fibre_le` of `Chain/FavBlock.lean`)
         with the point mass
         `Pr[μ i = y] ≤ (if y ∈ freePart Lw (c i) then 1/m else 0)` (`prEvent_uniform_le`: the
         offset of entry `i` is uniform and `ofVal ∘ scalar` is injective), so the average is
         at most `E·(m/2^204 + 2)/m` (`card_image_favBlock_le`, `nIn_le`)
         `≤ E·(2^-204 + 2·2^-200)`, at most `2^-190` for `E ≤ 110` (`favilla_eps_le`).
    * `offGenMulti_not_injective`. Unfold `offGen`, `offVault`: the event is
      `Pr{H; x ← keySecrets Lw cells}[¬ Injective (pkOf … H x)]` (`Redraw.oneShot`).
      `pk_not_injective_le` (as in `favilla_at_rest`), then
      `CommitReveal.not_injective_le` with `Redraw.guessBound_oneShot` and `2^-200`
      (the proof of `segwit_hguess` with the cell `cells w i` in place of `a j`), and the
      numbers of `collMulti` (`(2^200)⁻¹ ≤ (2^190)⁻¹`; `favilla_num_coincide`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {N E C t : ℕ}

/-- With uniform other values and uniform offsets, the adversary wins with pairwise distinct
    commitments with at most the probability of `advantage_distinct_le` after the KDF steps,
    for `N` entries in cells of width `freeWidth Lw E₀`. -/
theorem offGenMulti_le (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin N → Fin E₀)
    (okc : (I → Answer) → Prop) (allowed : (Fin t → Option (Sel N)) → Fin t → Sel N → Bool)
    (adm : (Fin t → Sel N) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I N C) Answer
      ((Fin N → Bytes) × ((Fin N → Fin (2 ^ 52)) × (I → Answer))) (Sel N) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc))
        keyLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] ≤
      favC0 N Q + favC1 N Q * ((N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹)) := by
  -- the secrets for the other values `w`
  let S : (I → Answer) → ProbComp (Fin N → Bytes) := fun w =>
    (fun o i => keySec Lw cells w i (o i)) <$> ($ᵗ (Fin N → Fin (freeWidth Lw E₀)))
  have hw : ∀ w : I → Answer,
      Pr{let z ← experimentLeak (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          (S w) allowed adm ht) (fun k => fun i => leakOf (k.1 i))
          (fun p => adv (p.1, (p.2, w)))}[
        wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (S w) allowed adm
          ht) z.1 z.2.1 z.2.2 ∧ Function.Injective z.2.1.2] ≤
        favC0 N Q + favC1 N Q * ((N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹)) := by
    intro w
    classical
    let c := cells w
    let blk := favBlock (E := E₀) Lw
    let g : (Fin N → Fin (freeWidth Lw E₀)) → Fin N → Answer :=
      fun o i => ofVal (scalar Lw E₀ (c i) (o i))
    let μ := g <$> ($ᵗ (Fin N → Fin (freeWidth Lw E₀)))
    have hofv : ∀ y, ofVal (aval y) = y := fun y => aval_injective (aval_ofVal (aval_lt y))
    have hgm : ∀ o i, g o i ∈ freePart Lw (c i) := fun o i => by
      show ofVal (scalar Lw E₀ (c i) (o i)) ∈ freePart Lw (c i)
      rw [mem_freePart, aval_ofVal (scalar_lt Lw (c i).2 (o i).2)]
      unfold scalar
      omega
    have hg1 : ∀ {o o' : Fin N → Fin (freeWidth Lw E₀)} {i}, g o i = g o' i → o i = o' i := by
      intro o o' i h
      have h' := congrArg aval h
      simp only [g] at h'
      rw [aval_ofVal (scalar_lt Lw (c i).2 (o i).2),
        aval_ofVal (scalar_lt Lw (c i).2 (o' i).2)] at h'
      unfold scalar at h'
      exact Fin.ext (by omega)
    have hginj : Function.Injective g := fun o o' h => funext fun i => hg1 (congrFun h i)
    -- the point mass of `μ`: uniform on the vectors whose entries lie in the free parts
    have hpt : ∀ s, Pr{let x ← μ}[x = s] = if ∀ i, s i ∈ freePart Lw (c i) then
        (Fintype.card (Fin N → Fin (freeWidth Lw E₀)) : ℝ≥0∞)⁻¹ else 0 := by
      intro s
      simp only [μ, prEvent_map]
      split_ifs with hs
      · obtain ⟨o₀, rfl⟩ : ∃ o₀, g o₀ = s := ⟨fun i => ⟨aval (s i) - scalar Lw E₀ (c i) 0, by
            have := (mem_freePart Lw).1 (hs i)
            omega⟩, funext fun i => by
          have := (mem_freePart Lw).1 (hs i)
          have h2 : scalar Lw E₀ (c i) (aval (s i) - scalar Lw E₀ (c i) 0) = aval (s i) := by
            unfold scalar at this ⊢
            omega
          show ofVal (scalar Lw E₀ (c i) (aval (s i) - scalar Lw E₀ (c i) 0)) = s i
          rw [h2, hofv]⟩
        rw [← SampleableType.prEvent_uniformSample_eq_singleton o₀]
        exact prEvent_congr _ _ _ fun o => hginj.eq_iff
      · exact prEvent_eq_zero_of_forall_mem_support _ _ fun o _ h =>
          hs fun i => h ▸ hgm o i
    have hconst : ∀ s s' : Fin N → Answer, blkV blk s = blkV blk s' →
        Pr{let x ← μ}[x = s] = Pr{let x ← μ}[x = s'] := by
      intro s s' h
      have hss : ∀ i, s i ∈ freePart Lw (c i) ↔ s' i ∈ freePart Lw (c i) := fun i =>
        favBlock_free Lw (c i) (s i) (s' i) (congrFun h i)
      rw [hpt, hpt]
      by_cases hs : ∀ i, s i ∈ freePart Lw (c i)
      · rw [ite_eq_left hs, ite_eq_left fun i => (hss i).1 (hs i)]
      · rw [ite_eq_right hs, ite_eq_right fun h' => hs fun i => (hss i).2 (h' i)]
    have hS : S w = (fun s i => favDerive (s i)) <$> μ := by
      simp only [S, μ, Functor.map_map]
      refine congrArg (· <$> ($ᵗ (Fin N → Fin (freeWidth Lw E₀))))
        (funext fun o => funext fun i => ?_)
      simp only [g, favDerive, keySec, aval_ofVal (scalar_lt Lw (c i).2 (o i).2)]
      rfl
    have hmix : S w =ᵈ ((blkV blk <$> μ) >>= blockSecrets blk favDerive) := by
      have h := (eq_blockMix μ (blkV blk) hconst).map fun s i => favDerive (s i)
      rw [map_bind] at h
      rw [hS]
      exact h
    have hsupp : ∀ l ∈ support (blkV blk <$> μ), ∃ s, blkV blk s = l := fun l hl => by
      simp only [support_map, Set.mem_image] at hl
      obtain ⟨s, _, rfl⟩ := hl
      exact ⟨s, rfl⟩
    -- the entry `i` of `μ` takes each value of its free part with probability at most `1/m`
    have hpt1 : ∀ i y, Pr{let o ← $ᵗ (Fin N → Fin (freeWidth Lw E₀))}[g o i = y] ≤
        if y ∈ freePart Lw (c i) then ((freeWidth Lw E₀ : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
      intro i y
      split_ifs with hy
      · refine (prEvent_uniform_le (M := Fin (freeWidth Lw E₀)) (fun o => g o i = y)
          (fun p => Function.update p.2.1 i p.1) ?_).trans_eq (by rw [Fintype.card_fin])
        rintro ⟨a, o, ho⟩ ⟨a', o', ho'⟩ h
        obtain rfl : a = a' := by simpa using congrFun h i
        obtain rfl : o = o' := funext fun j => by
          by_cases hj : j = i
          · subst hj
            exact hg1 ((show g o j = y from ho).trans (show g o' j = y from ho').symm)
          · simpa [Function.update_of_ne hj] using congrFun h j
        rfl
      · exact (prEvent_eq_zero_of_forall_mem_support _ (fun o => g o i = y)
          fun o _ h => hy (h ▸ hgm o i)).le
    have havg : ∑ b, Pr{let b' ← blkV blk <$> μ}[b' = b] * epsBlock blk b ≤
        (N : ℝ≥0∞) * ((2 ^ 204)⁻¹ + 2 * (2 ^ 200)⁻¹) := by
      simp only [μ, prEvent_map]
      rw [sum_prEvent_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, epsBlock, blkV, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ _i : Fin N, ((2 ^ 204 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 200)⁻¹) :=
            Finset.sum_le_sum fun i _ => ?_
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs := sum_prEvent_mul ($ᵗ (Fin N → Fin (freeWidth Lw E₀))) (fun y o => g o i = y)
        fun y => ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
      rw [← hs]
      calc _ ≤ ∑ y, if y ∈ freePart Lw (c i) then ((freeWidth Lw E₀ : ℕ) : ℝ≥0∞)⁻¹ *
            ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ else 0 :=
            Finset.sum_le_sum fun y _ => by
              have := hpt1 i y
              split_ifs at this ⊢
              · exact mul_le_mul_of_nonneg_right this zero_le
              · rw [nonpos_iff_eq_zero.1 this, zero_mul]
        _ = ((freeWidth Lw E₀ : ℕ) : ℝ≥0∞)⁻¹ *
            ∑ y ∈ freePart Lw (c i), ((fibre blk (blk y)).card : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        _ ≤ ((freeWidth Lw E₀ : ℕ) : ℝ≥0∞)⁻¹ *
            ((freeWidth Lw E₀ / 2 ^ 204 + 2 : ℕ) : ℝ≥0∞) := by
            gcongr
            exact (sum_inv_card_fibre_le blk _).trans
              (by exact_mod_cast card_image_favBlock_le Lw (c i))
        _ ≤ _ := by rw [mul_comm]; exact nIn_le hm
    refine (leak_avg_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed adm ht (S w)
      (blkV blk <$> μ) (blockSecrets blk favDerive) hmix (fun x i => leakOf (x i))
      (fun b i => (b i).1) (fun l hl x hx => ?_) (fun p => adv (p.1, (p.2, w)))
      (fun k => Function.Injective k.2) (favC0 N Q) (favC1 N Q) (epsBlock blk)
      fun l hl => favillaMulti_block_le Lw E₀ C allowed adm ht (fun p => adv (p.1, (p.2, w))) Q
        (fun p a ha => hQ _ a ha) l (hsupp l hl)).trans ?_
    · obtain ⟨s, rfl, rfl⟩ := mem_support_blockSecrets blk (hsupp l hl) hx
      funext i
      exact leakOf_favDerive (s i)
    · gcongr
  have hk : ∀ (s : ProbComp (Fin N → Bytes)) (H : FavPoint Mn I N C → Answer),
      (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) s allowed adm ht).keygen
        H = (do let x ← s; return (x, pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
          H x)) := fun _ _ => rfl
  have hpk : ∀ (s : ProbComp (Fin N → Bytes)) (k : (Fin N → Bytes) × (Fin N → Bytes)),
      (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) s allowed adm ht :
        Scheme (FavPoint Mn I N C) Answer _ _ (Sel N) Bytes t).pk k = k.2 := fun _ _ => rfl
  -- draw the other values first, then the game for each of them is `hw`
  simp only [experimentLeak, prEvent_norm, coreScheme_keygen, coreScheme_pk, offGen, offVault,
    keyLeak, hk, hpk, S] at hw ⊢
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun w _ => le_of_eq_of_le ?_ (hw w)
  simp only [Kdf.wins_scheme_secrets segwitLen (chainPt (enc segwitTag)) (dec segwitTag) allowed
    adm ht (keySecrets Lw cells)
    ((fun o i => keySec Lw cells w i (o i)) <$>
      ($ᵗ (Fin N → Fin (freeWidth Lw E₀))))]

/-- With uniform other values and uniform offsets, the adversary wins with pairwise distinct
    commitments with at most the probability of `favilla_at_rest_distinct` after the KDF
    steps. -/
theorem offGen_le (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (okc : (I → Answer) → Prop) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer
      ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) × (I → Answer))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc)) keyLeak adv}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] ≤
      favC0 E Q + favC1 E Q * (2 ^ 190)⁻¹ :=
  (offGenMulti_le Lw E hm cells okc allowed adm ht adv Q hQ).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (favilla_eps_le hE)))

/-- With uniform other values and uniform offsets, two commitments are equal with probability
    at most `collMulti N`. -/
theorem offGenMulti_not_injective (Lw E₀ : ℕ) [NeZero (freeWidth Lw E₀)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E₀) (cells : (I → Answer) → Fin N → Fin E₀)
    (okc : (I → Answer) → Prop) :
    Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer);
        let v ← offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells)
          okc H}[¬ Function.Injective v.key.2] ≤ collMulti N := by
  have hg : CommitReveal.GuessBound (keySecrets (I := I) Lw cells) (2 ^ 200 : ℝ≥0∞)⁻¹ :=
    Redraw.guessBound_oneShot _ _ _ fun w i v => by
      refine (prEvent_uniform_le (M := Fin (freeWidth Lw E₀)) _ (fun p => p.1) ?_).trans ?_
      · rintro ⟨o, r, hr⟩ ⟨o', r', hr'⟩ heq
        obtain rfl : o = o' := heq
        obtain rfl : r = r' := opening_scalar_injective Lw (cells w i).2 (hr.trans hr'.symm)
        rfl
      · rw [Fintype.card_fin]
        exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hm)
  calc _ = Pr{let H ← $ᵗ (FavPoint Mn I N C → Answer); let x ← keySecrets Lw cells}[
        ¬ Function.Injective (pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag) H x)] := by
        simp [offGen, offVault, keySecrets, Redraw.oneShot]
    _ ≤ _ := pk_not_injective_le segwitLen (chainPt (enc segwitTag)) (dec segwitTag) _ segwit_hL
        segwit_hlen hcoh_favilla (2 ^ 96) (hinj_of segwit_shaped) (hfib _ _)
    _ ≤ collMulti N := by
        unfold collMulti
        gcongr
        exact (CommitReveal.not_injective_le _ _ hg).trans (mul_le_mul' le_rfl
          (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num : 190 ≤ 200))))

/-- With uniform other values and uniform offsets, two commitments are equal with probability
    at most `2^-147`. -/
theorem offGen_not_injective (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (okc : (I → Answer) → Prop) :
    Pr{let H ← $ᵗ (FavPoint Mn I E C → Answer);
        let v ← offGen segwitLen (enc segwitTag) (dec segwitTag) (keySec Lw cells) okc H}[
      ¬ Function.Injective v.key.2] ≤ (2 ^ 147)⁻¹ :=
  (offGenMulti_not_injective (Mn := Mn) (C := C) Lw E hm cells okc).trans
    (favilla_num_coincide hE)

end Introspection.PQSB
