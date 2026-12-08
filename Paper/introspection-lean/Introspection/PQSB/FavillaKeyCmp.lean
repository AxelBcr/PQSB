import Introspection.PQSB.FavillaKeyObs

/-! Security at rest of a PQSB-segwit vault that the Favilla KEY derives, when the adversary
    also learns, for every scalar, how many tries the sampler ran and where the comparison of
    each try with `spread` stopped. This removes the comparison part of the side-channel limit of
    `PQSB/FavillaKey.lean`; the counters alone are `PQSB/FavillaKeyTiming.lean`, whose statements
    this file extends (the shared machinery is in `Chain/FavKeySample.lean` and
    `PQSB/FavillaKeyView.lean`).

    The channel. The acceptance test of the sampler of `pqv_derive` (`g0/src/pqv.c` of
    favilla-key, commit 09174b0, line 235) is `u_cmp(x, spread) < 0`, and `u_cmp` is
    `memcmp(a, b, 32)` (line 19), run on the try `x` after the masking of lines 232-234. A
    `memcmp` that stops at the first byte where its arguments differ runs for a time that
    depends on the index of that byte, so the running time (or the power) of `pqv_derive` shows
    that index for every try that ran: all the tries of a scalar up to the accepted one.

    Model. That of `PQSB/FavillaKeyTiming.lean`, with a larger view of the run of the sampler of
    each scalar (`keyRun`, of type `RunView E C`): the accepted counter, and `cmpObs` of every try
    that ran, the rejected ones (`rejView`) and the accepted one (`accView`). `cmpObs k m y` is
    `cmpFirst (aval y % 2^k) m`: the index in `0..31` of the first of the 32 big-endian bytes at
    which the masked try differs from `spread = m`, `none` when they are equal. The view is a
    function of the item values, exact, and given separately for each try; it determines the
    view of the timing file (the counters). A `memcmp` that compares word by word shows the
    index of a word, a function of ours; one that does not stop early shows nothing. As in the
    timing file, a scalar whose tries are all rejected makes the KEY return an error.

    * `keyTry_cmp_factor`, `keyTry_cmp_leak`, from `viewSamples_factor`: for the masked sampler
      `keyTry k m` (`k = keyBits Lw E`, `m = freeWidth Lw E = spread` for the KEY), the view of
      the rejected part (the counters and the comparisons of the rejected tries) is independent
      of the offsets, which are uniform on `[0, m)^E` given it; the comparison of the accepted
      tries is a function of the offsets (`cmpFirst (o i) m`). So the law of the whole view and
      the offsets is
      `Pr[view = (θ, ω) ∧ offsets = o] = [ω = cmpFirst ∘ o]·Pr[θ ∧ accepted]·m^-E`: given the
      whole view, the offsets are uniform on the vectors whose comparison is `ω`.
    * `favilla_key_cmp_joint`: for `E ≤ 110`, free parts of at least `2^200` scalars, any cell
      order, any `C`, and every adversary that receives the commitments, `s >> 204` of every
      scalar, the values of the other items and the view of the run, and makes at most `Q`
      queries, `Pr[win ∧ made] ≤ Q·(κ + 2^-255) + (Q + 1)·2^-152`: the bound of
      `favilla_key_at_rest_joint`.
    * `favilla_key_cmp_made_key`, `favilla_key_cmp`: the KEY with the view returns the vault with
      the probability of the KEY (`madeProb_cmp`), so for the KEY as built (79 commitments, 66
      tries) `Pr[made] ≥ 1 - 2^-82` and
      `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`: the bound of
      `favilla_key_at_rest`.

    Proof. As in the timing file: the KDF steps for the vault with a view
    (`favilla_view_kdf_le`), then `idealView_le` replaces the offsets by uniform offsets and the
    rejected part of the view by one that the adversary draws itself from tries of its own
    (`cmpSim`, `favillaKeyCmp_ideal_le`): a permutation of the tries of each scalar that
    exchanges two accepted offsets and fixes the rejected tries keeps the rejected part
    (`viewInv_rejView`). What is left is the game with uniform offsets in which the adversary
    also receives `cmpFirst (o i) spread` for every offset (`offGenObs`), bounded by
    `offGenObs_le` (`PQSB/FavillaKeyObs.lean`): that bound is the one of `offGen_le` with the
    blocks of the top bits and the cell refined by this value, which takes at most 33 values, so
    that a free part meets at most `33·(m/2^204 + 2)` blocks, and the average guessing
    probability is at most `110·33·(2^-204 + 2·2^-200) ≤ 2^-187` in place of `2^-190`.
    `favilla_num_cmp` shows `favC0 + favC1·2^-187 ≤ (Q + 1)·2^-152`: the extra term of the
    comparison is below the margin of the stated bound, which does not change.

    Not modelled. The comparison shows the index of the first differing byte and nothing else:
    not the values of the bytes (power, electromagnetic traces) nor any effect of the platform
    `memcmp` that is not a function of where it stops. The other timing is as in the timing
    file. As read from `pqv.c` (not checked in Lean): after the acceptance, `u_mul_small`
    multiplies the constant `width` by the cell, a function of the other values, and `u_add`
    adds the try in a loop of 32 steps without a branch on the data; `der_int`, in `der_sig`,
    branches on the leading zero bytes of `s` and on the top bit of its first non-zero byte,
    which for `s ≥ lo = 2^247` are bits of `s >> 204`, part of the leak; the running time of
    `hash160` was not read. The comparisons of `exact_test` (line 490, in `pqv_spend`) use the
    scalar when the KEY answers a request: a spend, outside the at-rest model. Cache behaviour,
    power and electromagnetic traces of the arithmetic and of the HMAC computations, `pqv_stage`
    (line 197) and faults stay out, as do the limits of
    `PQSB/FavillaKey.lean` (quantum queries, spends of the vault, a PRF or standard-model
    argument, a union over the vaults of the same words, the 64-byte seed and root modelled as
    32 bytes, that the code is this model). The lock versions are in
    `PQSB/FavillaKeyViewLock.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey
  Introspection.Malleable.Chain.Derive
open scoped ENNReal

/-! ## What the comparison of a try with `spread` shows -/

/-- The index of the first byte at which `a` and `b` (below `2^256`, as 32 big-endian bytes)
    differ, `none` when all 32 bytes agree: the number of bytes that `memcmp(a, b, 32)` reads
    when it stops at the first difference. -/
def cmpFirst (a b : ℕ) : Option (Fin 32) :=
  (List.finRange 32).find? fun j =>
    a / 256 ^ (31 - j.val) % 256 ≠ b / 256 ^ (31 - j.val) % 256

/-- What the comparison `u_cmp(x, spread)` shows of the try `y`: the first byte where the try,
    read big-endian and masked to its low `k` bits, differs from `spread = m`. -/
def cmpObs (k m : ℕ) (y : Answer) : Option (Fin 32) := cmpFirst (aval y % 2 ^ k) m

section run
variable {Y R Ω : Type} {E C : ℕ} (decode : Y → Option R) (obs : Y → Ω)

open Classical in
/-- The observation of the tries of one scalar that ran and were rejected: try `c` ran and was
    rejected when it and every try before it was rejected. -/
noncomputable def rejObs (w : Fin (C + 1) → Y) : Fin (C + 1) → Option Ω :=
  fun c => if ∀ c', c' ≤ c → decode (w c') = none then some (obs (w c)) else none

/-- What the run of the sampler of every scalar shows of its rejected tries: the accepted
    counter, and the observation of each try that ran and was rejected. -/
noncomputable def rejView (z : Fin E × Fin (C + 1) → Y) :
    Fin E → Option (Fin (C + 1)) × (Fin (C + 1) → Option Ω) :=
  fun i => (firstCtr decode fun c => z (i, c), rejObs decode obs fun c => z (i, c))

/-- The observation of the accepted try of every scalar (`none` for a scalar that accepts
    none). -/
def accView (z : Fin E × Fin (C + 1) → Y) : Fin E → Option Ω :=
  fun i => (firstCtr decode fun c => z (i, c)).map fun c => obs (z (i, c))

/-- The whole view of the run of the sampler of every scalar: the accepted counter, the
    observation of every try that ran. -/
noncomputable def runView (z : Fin E × Fin (C + 1) → Y) :
    (Fin E → Option (Fin (C + 1)) × (Fin (C + 1) → Option Ω)) × (Fin E → Option Ω) :=
  (rejView decode obs z, accView decode obs z)

/-- The rejected tries are fixed and the accepted ones stay accepted: the view of the rejected
    tries is unchanged. -/
theorem viewInv_rejView : ViewInv decode (rejView (E := E) (C := C) decode obs) := by
  intro σ hfix hacc z
  funext i
  refine Prod.ext (firstCtr_perm decode (hacc i) _) ?_
  funext c
  have hnone : ∀ y, decode (σ i y) = none ↔ decode y = none := fun y => by
    have := hacc i y
    cases h1 : decode (σ i y) <;> cases h2 : decode y <;> simp_all
  simp only [rejView, rejObs]
  by_cases h : ∀ c', c' ≤ c → decode (z (i, c')) = none
  · rw [ite_eq_left fun c' hc' => (hnone _).2 (h c' hc'), ite_eq_left h, hfix i _ (h c le_rfl)]
  · rw [ite_eq_right fun h' => h fun c' hc' => (hnone _).1 (h' c' hc'), ite_eq_right h]

/-- The observation of the accepted try is that of the accepted offset when the observation of
    every accepted try is a function `π` of its value. -/
theorem accView_of_samples {π : R → Ω} (hacc : ∀ y v, decode y = some v → obs y = π v)
    {z : Fin E × Fin (C + 1) → Y} {o : Fin E → R} (h : samples decode z = some o) :
    accView decode obs z = fun i => some (π (o i)) := by
  funext i
  have h1 := allSome_eq_some.mp h i
  rw [firstTry_eq_bind] at h1
  simp only [accView]
  cases hc : firstCtr decode fun c => z (i, c) with
  | none => rw [hc] at h1; simp at h1
  | some c =>
    rw [hc] at h1
    simp only [Option.bind_some] at h1
    simp [hacc _ _ h1]

end run

/-! ## The comparison of the KEY's tries -/

/-- The observation of the accepted try is the observation of its offset, for the KEY's
    comparison: the masked try is the offset, so its first difference with `spread` is that of
    the offset. -/
theorem cmpObs_of_keyTry {k m : ℕ} {y : Answer} {v : Fin m} (h : keyTry k m y = some v) :
    cmpObs k m y = cmpFirst v.val m := by
  unfold keyTry at h
  split_ifs at h with hy
  obtain rfl := Option.some.inj h
  rfl

/-- The view of the run of a vault whose scalars give the offsets `o`: the view of the rejected
    tries, and the comparison of each offset with `spread`. -/
theorem runView_of_samples {E C k m : ℕ} {z : Fin E × Fin (C + 1) → Answer} {o : Fin E → Fin m}
    (h : samples (keyTry k m) z = some o) :
    runView (keyTry k m) (cmpObs k m) z =
      (rejView (keyTry k m) (cmpObs k m) z, fun i => some (cmpFirst (o i).val m)) :=
  Prod.ext rfl (accView_of_samples (keyTry k m) (cmpObs k m)
    (π := fun v : Fin m => cmpFirst v.val m) (fun _ _ => cmpObs_of_keyTry) h)

/-- The view of the run of the scalar sampler of every scalar: for each scalar, the accepted
    counter and the comparison of every try that ran and was rejected (`rejView`), and the
    comparison of the accepted try (`accView`). -/
abbrev RunView (E C : ℕ) :=
  (Fin E → Option (Fin (C + 1)) × (Fin (C + 1) → Option (Option (Fin 32)))) ×
    (Fin E → Option (Option (Fin 32)))

/-- The view of the run of the KEY's sampler (`keyTry`, `cmpObs`). -/
noncomputable def keyRun (Lw E C : ℕ) (z : Fin E × Fin (C + 1) → Answer) : RunView E C :=
  runView (keyTry (keyBits Lw E) (freeWidth Lw E)) (cmpObs (keyBits Lw E) (freeWidth Lw E)) z

/-- The factorization on the rejected part of the run: for every value `θ` of the counters and
    the comparisons of the rejected tries, and every vector of offsets `o`,
    `Pr[θ ∧ offsets = o] = Pr[θ ∧ every scalar accepts]·m^-E`. -/
theorem keyTry_cmp_factor {E C k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k)
    (θ : Fin E → Option (Fin (C + 1)) × (Fin (C + 1) → Option (Option (Fin 32))))
    (o : Fin E → Fin m) :
    Pr{let z ← draw (Fin E × Fin (C + 1)) Answer}[
        rejView (keyTry k m) (cmpObs k m) z = θ ∧ samples (keyTry k m) z = some o] =
      Pr{let z ← draw (Fin E × Fin (C + 1)) Answer}[
        rejView (keyTry k m) (cmpObs k m) z = θ ∧ (samples (keyTry k m) z).isSome] *
        ((m ^ E : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [viewSamples_factor (keyTry k m) (keyTry_symmetricFix hk hm)
    (viewInv_rejView (keyTry k m) (cmpObs k m)) (fun θ' => θ' = θ) o, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The law of the whole view of the run: for every value `(θ, ω)` of the view and every vector
    of offsets `o`, the probability that the view is `(θ, ω)` and the offsets are `o` is
    `Pr[θ ∧ every scalar accepts]·m^-E` if `ω` is the comparison of `o` (the first differing
    byte of each `o i` with `spread`), and `0` otherwise. Given the whole view, the offsets are
    uniform on the vectors whose comparison is `ω`. -/
theorem keyTry_cmp_leak {E C k m : ℕ} (hk : k ≤ 256) (hm : m ≤ 2 ^ k)
    (θ : Fin E → Option (Fin (C + 1)) × (Fin (C + 1) → Option (Option (Fin 32))))
    (ω : Fin E → Option (Option (Fin 32))) (o : Fin E → Fin m) :
    Pr{let z ← draw (Fin E × Fin (C + 1)) Answer}[
        runView (keyTry k m) (cmpObs k m) z = (θ, ω) ∧ samples (keyTry k m) z = some o] =
      if ω = (fun i => some (cmpFirst (o i).val m)) then
        Pr{let z ← draw (Fin E × Fin (C + 1)) Answer}[
          rejView (keyTry k m) (cmpObs k m) z = θ ∧ (samples (keyTry k m) z).isSome] *
          ((m ^ E : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  split_ifs with hω
  · rw [← keyTry_cmp_factor hk hm θ o]
    refine prEvent_congr _ _ _ fun z => ?_
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨(Prod.ext_iff.mp h).1, hs⟩
    · rintro ⟨h, hs⟩
      have h2 := runView_of_samples hs
      exact ⟨by rw [h2, h, hω], hs⟩
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h => hω ?_
    have h2 := runView_of_samples h.2
    rw [h2] at h
    exact (Prod.ext_iff.mp h.1).2.symm

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C t : ℕ}

/-- The Favilla KEY (`favillaKey`) whose vault also holds the view `keyRun` of the run of its
    scalar sampler: the accepted counters and the comparisons of the tries. -/
noncomputable abbrev favillaKeyCmp (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :=
  favillaKeyView Lw cells ck mnemonic (keyRun Lw E C) allowed adm ht

/-- The adversary that draws the counters and the comparisons of the rejected tries itself,
    from tries of its own, in place of receiving them: it receives the comparison of the
    accepted tries only. -/
noncomputable def cmpSim (Lw : ℕ)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × RunView E C))) (Sel E) Bytes t) :
    Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × (Fin E → Option (Option (Fin 32)))))) (Sel E) Bytes t :=
  fun p => draw (Fin E × Fin (C + 1)) Answer >>= fun z =>
    adv (p.1, (p.2.1, (p.2.2.1, (rejView (keyTry (keyBits Lw E) (freeWidth Lw E))
      (cmpObs (keyBits Lw E) (freeWidth Lw E)) z, p.2.2.2))))

omit [DecidableEq Mn] in
/-- The KEY on uniform item values, with the view of the run, is at most the game with uniform
    other values and uniform offsets, in which the adversary receives the comparison of the
    accepted tries (`offGenObs`) and draws the rest of the view itself. -/
theorem favillaKeyCmp_ideal_le (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × RunView E C))) (Sel E) Bytes t) :
    idealViewAdv Lw cells ck (keyRun Lw E C) allowed adm ht adv ≤
    Pr{let w ← experimentLeak (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht Vault.key
        (offGenObs (fun x => cmpFirst x (freeWidth Lw E)) segwitLen (enc segwitTag)
          (dec segwitTag) (keySec Lw cells) (ckeyOk ck)))
        viewLeak (cmpSim Lw adv)}[
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) w.1 w.2.1.key w.2.2 ∧
        Function.Injective w.2.1.key.2] := by
  have hw : ∀ {W : Type}
      (kg : (FavPoint Mn I E C → Answer) → ProbComp (Vault E Bytes W)) H k a,
      wins (coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag) (keySecrets Lw cells)
        allowed adm ht Vault.key kg) H k a ↔
      wins (Chain.scheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
        (keySecrets Lw cells) allowed adm ht) H k.key a :=
    fun kg => wins_coreScheme segwitLen (chainPt (enc segwitTag)) (dec segwitTag)
      (keySecrets Lw cells) allowed adm ht Vault.key kg (keySecrets Lw cells)
  unfold idealViewAdv
  simp only [experimentLeak, prEvent_norm, coreScheme_keygen, coreScheme_pk, hw, cmpSim]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun H _ => ?_
  refine (idealView_le (keyTry (keyBits Lw E) (freeWidth Lw E)) segwitLen (enc segwitTag)
    (dec segwitTag) (keySec Lw cells) (ckeyOk ck)
    (keyTry_symmetricFix (keyBits_le Lw E) (freeWidth_lt_keyBits Lw E).le)
    (viewInv_rejView _ (cmpObs (keyBits Lw E) (freeWidth Lw E)))
    (fun κ o => (κ, fun i => some (cmpFirst (o i).val (freeWidth Lw E)))) (keyRun Lw E C)
    (fun _ _ h => runView_of_samples h)
    H _ fun v hv => ?_).trans ?_
  · simp [Vault.made, hv]
  · simp only [offGenObs, bind_assoc, pure_bind]
    refine CommitReveal.prEvent_bind_mono _ _ _ fun w _ =>
      CommitReveal.prEvent_bind_mono _ _ _ fun o _ =>
        CommitReveal.prEvent_bind_mono _ _ _ fun z _ => ?_
    exact prEvent_mono _ _ _ fun a h => ⟨h.1, h.2.2⟩

/-- The terms of the game with the comparison of the accepted tries: at most `(Q + 1)·2^-152`
    for `E ≤ 110` and the average guessing probability `2^-187` of `offGenObs_le`. -/
theorem favilla_num_cmp {E : ℕ} (hE : E ≤ 110) (Q : ℕ) :
    favC0 E Q + favC1 E Q * (2 ^ 187)⁻¹ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  obtain ⟨hW, hA, hE', hC, -⟩ := favilla_sums hE
  unfold favC0 favC1
  rw [card_answer]
  calc _ ≤ (Q : ℝ≥0∞) * ((110 * (1 + 2 ^ 96) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 2 : ℕ) : ℝ≥0∞) * ((2 * 2 ^ 96 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((110 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
        ((110 : ℕ) : ℝ≥0∞) * ((220 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * 110 + ((5995 : ℕ) : ℝ≥0∞)) * (2 ^ 187)⁻¹ := by
        gcongr
        exact_mod_cast hE
    _ ≤ _ := by toReal_le

/-- The Favilla KEY on PQSB-segwit at rest, with the accepted counter of every scalar and the
    comparison of every try that ran among what the adversary receives (joint form of
    `favilla_key_at_rest_joint`): the adversary wins and the KEY returns the vault with
    probability at most `Q·(κ + 2^-255) + (Q + 1)·2^-152`, the same bound. -/
theorem favilla_key_cmp_joint (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (hm : 2 ^ 200 ≤ freeWidth Lw E) (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (κ : ℝ≥0∞)
    (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I E C) Answer ((Fin E → Bytes) × ((Fin E → Fin (2 ^ 52)) ×
      ((I → Answer) × RunView E C))) (Sel E) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageMade (favillaKeyCmp Lw cells ck mnemonic allowed adm ht) viewLeak adv ≤
      (Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹ := by
  have hQ' : ∀ p, ∀ a ∈ support (cmpSim Lw adv p), a.Within Q := by
    intro p a ha
    simp only [cmpSim, mem_support_bind_iff] at ha
    obtain ⟨z, _, ha⟩ := ha
    exact hQ _ a ha
  have h4 := (favillaKeyCmp_ideal_le Lw cells ck allowed adm ht adv).trans
    (offGenObs_le hE Lw hm cells (ckeyOk ck) allowed adm ht (Ω := Option (Fin 32))
      (by simp) (fun x => cmpFirst x (freeWidth Lw E)) (cmpSim Lw adv) Q hQ')
  refine (favilla_view_kdf_le Lw cells ck mnemonic κ hκ allowed adm ht _ adv Q hQ).trans ?_
  rw [add_comm]
  gcongr
  exact h4.trans (favilla_num_cmp hE Q)

omit [DecidableEq Mn] [DecidableEq I] in
/-- The KEY with the view of the run returns the vault with the probability of the KEY. -/
theorem madeProb_cmp (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    madeProb (favillaKeyCmp Lw cells ck mnemonic allowed adm ht) =
      madeProb (favillaKey Lw cells ck mnemonic allowed adm ht) :=
  madeProb_view Lw cells ck mnemonic _ allowed adm ht

end key

/-! ## The KEY as built -/

section built
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {t : ℕ}

/-- With the view of the run in its vault, the KEY as built returns it with probability at least
    `1 - 2^-82`. -/
theorem favilla_key_cmp_made_key (cells : (I → Answer) → Fin 79 → Fin 79)
    (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t) :
    1 - (2 ^ 82 : ℝ≥0∞)⁻¹ ≤
      madeProb (favillaKeyCmp (2 ^ 247 - 1) cells ck mnemonic allowed adm ht) := by
  rw [madeProb_cmp]
  exact favilla_key_made_key cells ck mnemonic allowed adm ht

/-- The Favilla KEY as built (79 commitments, `L = 2^247 - 1`, 66 tries per scalar and for the
    co-signature key) at rest, when the adversary also receives the accepted counter of every
    scalar and the comparison of every try that ran, given that the KEY returns the vault:
    `Pr[win | made] ≤ (Q·(κ + 2^-255) + (Q + 1)·2^-152)·(1 + 2^-81)`, the bound of
    `favilla_key_at_rest`. -/
theorem favilla_key_cmp (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I)
    (mnemonic : ProbComp Mn) (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ)
    (allowed : (Fin t → Option (Sel 79)) → Fin t → Sel 79 → Bool)
    (adm : (Fin t → Sel 79) → Bool) (ht : 0 < t)
    (adv : Adversary (FavPoint Mn I 79 65) Answer ((Fin 79 → Bytes) × ((Fin 79 → Fin (2 ^ 52)) ×
      ((I → Answer) × RunView 79 65))) (Sel 79) Bytes t)
    (Q : ℕ) (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantageGivenMade (favillaKeyCmp (2 ^ 247 - 1) cells ck mnemonic allowed adm ht)
        viewLeak adv ≤
      ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
        (1 + (2 ^ 81)⁻¹) := by
  unfold advantageGivenMade
  calc _ ≤ ((Q : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) /
        (1 - (2 ^ 82 : ℝ≥0∞)⁻¹) :=
        ENNReal.div_le_div (favilla_key_cmp_joint (by norm_num) _ hm_key cells ck mnemonic κ
          hκ allowed adm ht adv Q hQ) (favilla_key_cmp_made_key cells ck mnemonic allowed adm ht)
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_one_sub_key

end built

end Introspection.PQSB
