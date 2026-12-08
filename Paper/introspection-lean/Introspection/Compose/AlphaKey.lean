import Introspection.Compose.AlphaBasic

/-! The signers' key conditions hold for every key that the builders return (slice K).

    `segwitKeyOk_of_support`: a key of `segwitBase` (the builder of `segwit_at_rest` with the
    half-width `Lw ≥ L_{D ℓ - 28}` of every position) has `SegwitKeyOk D`: 20-byte commitments,
    every secret the opening of a scalar `0 < s < q`, and at each position the honest
    acceptance sets of its scalars of equal size `4 (L_{D-28} - L_{D-29})` and pairwise
    disjoint. So `segwitSearch` signs with every key of the builder as the deployed signer does:
    the guard of `segwitOrd` removes nothing.

    `legacy_scalar_of_support`: every scalar secret of a key of `legacyBase` is the opening of a
    scalar `0 < s < q` (the second part of `LegacyKeyOk`).

    Proof. `mem_support_retry` and `mem_support_oneShot` (`Sampling.lean`): the secrets are
    `segwitF Lw a e (r e) = opening (scalar Lw E (a e) (r e))`; commitments: the walk of
    `walk_segwit` (as `segwitChain_pk_length`). A scalar lies in `[lo, hi] = [Lw + 1,
    (q - 1)/2 - Lw]` (`scalar_facts`; `curveOrder = secpQ` by `rfl`), so `0 < s < q` and
    `scalarOf` returns it (`scalarOf_opening`, `opening_injOn`). Card: `card_accSet_sdiff`
    with `2 L < q` and the self-disjointness of `W_L - s` and `W_L + s` (`window_self_disjoint`:
    `2 s` is not within `2 L` of `0` mod `q`, since `2 L + 2 ≤ 2 s ≤ q - 1 - 2 L`).
    Disjointness for `e ≠ e'`: their cells differ (`a` is a permutation), so `|s - s'| ≥
    2 Lw + 2` (`scalar_sep`), and `s + s' ≤ q - 1 - 2 Lw`; no integer of absolute value at
    most `2 L` reaches `s - s'` or `s + s'` modulo `q`, so no translate `W_L ± s` meets one
    of `W_L ± s'` (`shift_disjoint`, `accSet_disjoint`).
    `legacy_scalar_of_support`: the same for `Redraw.deployedA`'s keygen, which returns draws
    of `legacyF Lw n cell` (`mem_support_bind_iff` through `bigSecrets` and `deployedKey`,
    which only picks among the draws); a scalar entry's secret is `opening (lo + c · width +
    o)` (`Sampling.lean`), with `0 < s < q` from `scalar_facts`. No bound on `freeWidth` is
    needed: an offset `o : Fin (freeWidth ..)` already has `o < freeWidth ..`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

local notation "qS" => _root_.PQSB.secpQ

/-! ### The cells -/

/-- A scalar of a cell lies in `[Lw + 1, (q - 1)/2 - Lw]`. -/
theorem scalar_facts {Lw n c o : ℕ} (hc : c < n) (ho : o < freeWidth Lw n) :
    Lw + 1 ≤ scalar Lw n c o ∧ scalar Lw n c o + Lw ≤ (curveOrder - 1) / 2 := by
  have h1 : (c + 1) * width Lw n ≤ n * width Lw n := Nat.mul_le_mul_right _ hc
  have h2 : n * width Lw n ≤ hi Lw - lo Lw + 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have h3 : lo Lw = Lw + 1 := rfl
  have h4 : hi Lw = (curveOrder - 1) / 2 - Lw := rfl
  rw [Nat.succ_mul] at h1
  unfold freeWidth at ho
  unfold scalar
  omega

/-- Scalars of distinct cells are at least `2 Lw + 2` apart. -/
theorem scalar_sep {Lw n c c' o o' : ℕ} (hc : c < c') (ho : o < freeWidth Lw n) :
    scalar Lw n c o + 2 * Lw + 2 ≤ scalar Lw n c' o' := by
  have h1 : (c + 1) * width Lw n ≤ c' * width Lw n := Nat.mul_le_mul_right _ hc
  rw [Nat.succ_mul] at h1
  unfold freeWidth at ho
  unfold scalar
  omega

/-- The scalar of the opening of `s`, for `0 < s < q`. -/
theorem scalarOf_opening {s : ℕ} (h0 : 0 < s) (hs : s < qS) :
    scalarOf (opening s) = some s := by
  have hq256 : qS < 2 ^ 256 := _root_.PQSB.secpQ_range.2
  unfold scalarOf
  split_ifs with hex
  · have hc := hex.choose_spec
    exact congrArg some (opening_injOn (lt_trans hc.2.1 hq256) (lt_trans hs hq256) hc.2.2)
  · exact absurd ⟨s, h0, hs, rfl⟩ hex

/-! ### Windows -/

/-- An element of a window is a small integer. -/
private theorem window_int {q L : ℕ} {x : ZMod q} (hx : x ∈ _root_.PQSB.window q L) :
    ∃ m : ℤ, |m| ≤ L ∧ (m : ZMod q) = x := by
  obtain ⟨i, -, hi, (rfl | rfl)⟩ := _root_.PQSB.mem_window.mp hx
  · exact ⟨i, by simpa using hi, by simp⟩
  · exact ⟨-i, by simpa using hi, by simp⟩

private theorem cast_ne {Q : ℕ} {n : ℤ} (h0 : n ≠ 0) (h1 : -(Q : ℤ) < n) (h2 : n < Q) :
    (n : ZMod Q) ≠ 0 := fun h =>
  h0 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n Q).mp h)
    (abs_lt.mpr ⟨h1, h2⟩))

/-- Two translates of a window are disjoint when the translations differ by a residue `t`
    that no integer of absolute value at most `2 L` reaches. -/
private theorem shift_disjoint {L : ℕ} {a b : ZMod qS} (t : ℤ) (hab : a - b = (t : ZMod qS))
    (h1 : t < -(2 * (L : ℤ)) ∨ 2 * (L : ℤ) < t) (h2 : -(qS : ℤ) + 2 * L < t ∧ t < qS - 2 * L) :
    Disjoint ((_root_.PQSB.window qS L).image fun w => w + a)
      ((_root_.PQSB.window qS L).image fun w => w + b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxa
  obtain ⟨w', hw', hww⟩ := Finset.mem_image.mp hxb
  obtain ⟨m, hm, rfl⟩ := window_int hw
  obtain ⟨m', hm', rfl⟩ := window_int hw'
  have hww' : ((m' : ℤ) : ZMod qS) + b = ((m : ℤ) : ZMod qS) + a := hww
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  obtain ⟨hm1', hm2'⟩ := abs_le.mp hm'
  refine cast_ne (Q := qS) (n := t + m - m') (by omega) (by omega) (by omega) ?_
  push_cast
  linear_combination (-1 : ZMod qS) * hab - hww'

/-- The acceptance sets of two scalars that are far apart and far from `0` and `q` are
    disjoint. -/
theorem accSet_disjoint {L s s' : ℕ} (hd : s' + 2 * L < s) (hq : s + s' + 2 * L < qS) :
    Disjoint (_root_.PQSB.accSet qS L (s : ZMod qS)) (_root_.PQSB.accSet qS L (s' : ZMod qS)) := by
  unfold _root_.PQSB.accSet
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  simp only [sub_eq_add_neg]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact shift_disjoint ((s' : ℤ) - s) (by push_cast; ring) (Or.inl (by omega))
      ⟨by omega, by omega⟩
  · exact shift_disjoint (-((s : ℤ) + s')) (by push_cast; ring) (Or.inl (by omega))
      ⟨by omega, by omega⟩
  · exact shift_disjoint ((s : ℤ) + s') (by push_cast; ring) (Or.inr (by omega))
      ⟨by omega, by omega⟩
  · exact shift_disjoint ((s : ℤ) - s') (by push_cast; ring) (Or.inr (by omega))
      ⟨by omega, by omega⟩

/-- `W_L - s` and `W_L + s` are disjoint for `L < s` and `2 s + 2 L < q`. -/
theorem window_self_disjoint {L s : ℕ} (hL : L < s) (hq : 2 * s + 2 * L < qS) :
    Disjoint ((_root_.PQSB.window qS L).image fun w => w - (s : ZMod qS))
      ((_root_.PQSB.window qS L).image fun w => w + (s : ZMod qS)) := by
  simp only [sub_eq_add_neg]
  exact shift_disjoint (-(2 * (s : ℤ))) (by push_cast; ring) (Or.inl (by omega))
    ⟨by omega, by omega⟩

/-- The honest acceptance set of a scalar `lo + c width + o` of a cell has the size
    `legA D = 4 (L_{D-28} - L_{D-29})`. -/
theorem scalar_accExact_card {Lw n c o D : ℕ} (hc : c < n) (ho : o < freeWidth Lw n)
    (hL : _root_.PQSB.Lmax (D - 28) ≤ Lw) :
    (accExact D ((scalar Lw n c o : ℕ) : ZMod qS)).card = legA D := by
  have hQ : curveOrder = qS := rfl
  have h1 := scalar_facts hc ho
  exact _root_.PQSB.card_accSet_sdiff (by omega) (_root_.PQSB.Lmax_mono (by omega)) _
    (window_self_disjoint (by omega) (by omega))

/-- The honest acceptance sets of the scalars of two distinct cells of one width are disjoint. -/
theorem scalar_accExact_disjoint {Lw n n' c c' o o' D : ℕ} (hnn : n' = n) (hcc : c ≠ c')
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

/-! ### PQSB-segwit -/

/-- A key of the builder: 20-byte commitments, and secrets `segwitF a e (r e)`. -/
private theorem segwit_key_form {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N t : ℕ) (ht : 0 < t) (H : Point → Answer)
    {k : (Fin E → Bytes) × (Fin E → Bytes)}
    (hk : k ∈ support ((segwitBase Lw aux N t ht).keygen H)) :
    (∀ e, (k.2 e).val.length = 20) ∧ ∃ (a : Equiv.Perm (Fin E)) (r : Fin E → Fin (freeWidth Lw E)),
      k.1 = fun e => segwitF Lw a e (r e) := by
  have hk1 := mem_support_retry hk
  simp only [Chain.scheme, mem_support_bind_iff, mem_support_pure_iff] at hk1
  obtain ⟨x, hx, rfl⟩ := hk1
  obtain ⟨a, r, rfl⟩ := mem_support_oneShot hx
  refine ⟨fun e => ?_, a, r, rfl⟩
  show (walk (enc segwitTag) (dec segwitTag) H e 0 2 _).val.length = 20
  rw [walk_segwit]
  exact length_read_of_ne (by decide) _

/-- Every key of the PQSB-segwit builder passes the signer's guard. -/
theorem segwitKeyOk_of_support {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N t : ℕ) (ht : 0 < t) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ ℓ, _root_.PQSB.Lmax (D ℓ - 28) ≤ Lw) (H : Point → Answer) :
    ∀ k ∈ support ((segwitBase Lw aux N t ht).keygen H), SegwitKeyOk D k := by
  intro k hk
  obtain ⟨hlen, a, r, hk1⟩ := segwit_key_form Lw aux N t ht H hk
  have hf : ∀ e, Lw + 1 ≤ scalar Lw E (a e) (r e) ∧
      scalar Lw E (a e) (r e) + Lw ≤ (curveOrder - 1) / 2 :=
    fun e => scalar_facts (a e).2 (r e).2
  have hQ : curveOrder = qS := rfl
  have hopen : ∀ e, scalarOf (k.1 e) = some (scalar Lw E (a e) (r e)) := fun e => by
    have := hf e
    rw [show k.1 e = opening (scalar Lw E (a e) (r e)) by rw [hk1]; rfl]
    exact scalarOf_opening (by omega) (by omega)
  have hscal : ∀ e, segwitScalar k.1 e = ((scalar Lw E (a e) (r e) : ℕ) : ZMod qS) := fun e => by
    rw [segwitScalar, hopen e, Option.getD_some]
  refine ⟨hlen, fun e => by rw [hopen e]; rfl, fun ℓ => ⟨fun e => ?_, fun e e' hne => ?_⟩⟩
  · rw [hscal e]
    exact scalar_accExact_card (a e).2 (r e).2 (hL ℓ)
  · rw [hscal e, hscal e']
    exact scalar_accExact_disjoint rfl (fun hc : (a e : ℕ) = a e' => hne (a.injective (Fin.ext hc)))
      (a e).2 (a e').2 (r e).2 (r e').2 (hL ℓ)

/-! ### PQSB-legacy -/

/-- The scalar secrets of the PQSB-legacy builder are openings of scalars. -/
theorem legacy_scalar_of_support {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))]
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (t : ℕ) (ht : 0 < t)
    (H : Point → Answer) :
    ∀ k ∈ support ((legacyBase L N Lw n aux cell t ht).keygen H),
      ∀ e : Fin (L.S + L.K), (e : ℕ) < L.S → (scalarOf (k.1 e)).isSome := by
  intro k hk e he
  have hk1 : k ∈ support (Redraw.bigSecrets (T := N) aux (legacyF Lw n cell) >>= fun x =>
      pure (Redraw.deployedKey (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
        (dec (legacyTag L.S L.K)) Dset H x)) := hk
  rw [mem_support_bind_iff] at hk1
  obtain ⟨x, hx, hk2⟩ := hk1
  rw [mem_support_pure_iff] at hk2
  simp only [Redraw.bigSecrets, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨a, -, r, -, rfl⟩ := hx
  subst hk2
  obtain ⟨J, hJ⟩ : ∃ J : Fin (L.S + L.K) → Fin (N + 1), (Redraw.deployedKey (legacyLen L.S L.K)
      (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) Dset H
      fun j => legacyF Lw n cell a (Redraw.ent j) (r j)).1 =
      Redraw.pick (fun j => legacyF Lw n cell a (Redraw.ent j) (r j)) J := ⟨_, rfl⟩
  rw [hJ]
  show (scalarOf (legacyF Lw n cell a (Redraw.ent (Redraw.idx e (J e)))
    (r (Redraw.idx e (J e))))).isSome
  rw [Redraw.ent_idx]
  generalize r (Redraw.idx e (J e)) = rr
  simp only [legacyF, he, ↓reduceDIte]
  have := scalar_facts (Lw := Lw) (cell a ⟨e, he⟩).2 (rr.1 ⟨e, he⟩).2
  have hQ : curveOrder = qS := rfl
  rw [scalarOf_opening (by omega) (by omega)]
  rfl

end Introspection.PQSB
