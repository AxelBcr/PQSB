import Introspection.Compose.AlphaLegacyBasic
import Introspection.Compose.AlphaKey

/-! The keys and oracles without `LegacyKeyOk` are rare (slice AL).

    * `legacy_alias_le` (AL): the oracle makes some list commitment an alias opening of itself
      (`SHA1(C_e) = C_e`, read as the first 20 bytes) with probability at most `K · 2^-160`.
    * `prob_not_legacyKeyOk_le`: a key and an oracle without `LegacyKeyOk` have probability at
      most `legacyDelta + K · 2^-160`: a commitment that reads as strict DER (`legacyDelta`),
      no scalar secret that is not an opening (`legacy_scalar_of_support`, `AlphaKey.lean`), or
      an alias fixed point (AL).

    Proof (AL). The alias point of a list entry `e` is `(sha1, σ)` with
    `σ = walk .. e 0 3 (k.1 e) = k.2 e`, 20 bytes (`first20`). The keygen reads `H` only at the
    points of the walks of the candidates: SHA256 and RIPEMD160 points of the list entries, and
    the SHA1 point of a scalar secret, an opening of at least 29 bytes (`legacyTag`,
    `length_legacyF`), so never at a SHA1 point of a 20-byte value (`walk_mix`, `comOf_mix`,
    `deployedKey_mix`). For fixed candidates, a uniform `H` is a uniform `g` glued to an
    independent uniform `w` on these points (`prEvent_mix`): the key depends on `g` only, and `H`
    at `(sha1, k.2 e)` is `w` there, uniform and independent of the key, so `first20` of it
    equals the 20-byte `k.2 e` with probability `2^96 / 2^256 = 2^-160` (`prEvent_first20_le`).
    The union bound over the `K` list entries (`prEvent_exists_finset_le_card_mul`) and the
    average over the candidates (`bigSecrets_length_ne`) conclude. The hypothesis `hm` is not
    needed. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

/-! ## The oracle off the SHA1 points of 20-byte values -/

/-- The SHA1 points of 20-byte values: the alias points of the list commitments, which the key
    generation never reads. -/
private noncomputable def sha1Pts20 : List Point :=
  (Finset.univ.filter fun p : Point => p.1 = Tag.sha1 ∧ p.2.val.length = 20).toList

private theorem mem_sha1Pts20 {p : Point} :
    p ∈ sha1Pts20 ↔ p.1 = Tag.sha1 ∧ p.2.val.length = 20 := by
  simp [sha1Pts20]

/-- The event of `legacy_alias_le`. -/
private def AliasEv (S K : ℕ) (H : Point → Answer)
    (k : (Fin (S + K) → Bytes) × (Fin (S + K) → Bytes)) : Prop :=
  ∃ e : Fin (S + K), S ≤ (e : ℕ) ∧
    AliasOpen (legacyLen S K) (legacyAlias S K) H k.2 (e, 3)
      (walk (enc (legacyTag S K)) (dec (legacyTag S K)) H e 0 3 (k.1 e))

/-- A walk of a PQSB-legacy chain reads no SHA1 point of a 20-byte value: the links of a list
    entry are SHA256 and RIPEMD160, the only link of a scalar entry is SHA1 of its secret. So it
    is the same under `mix sha1Pts20 w g` and under `g`. -/
private theorem walk_mix {S K : ℕ} (w g : Point → Answer) (e : Fin (S + K)) (b : Bytes)
    (hb : (e : ℕ) < S → b.val.length ≠ 20) (m : ℕ) (hm : (e : ℕ) < S → m ≤ 1) :
    walk (enc (legacyTag S K)) (dec (legacyTag S K)) (CommitReveal.mix sha1Pts20 w g) e 0 m b =
      walk (enc (legacyTag S K)) (dec (legacyTag S K)) g e 0 m b := by
  refine Redraw.walk_congr (enc (legacyTag S K)) (dec (legacyTag S K)) m fun j hj => ?_
  have hnot : enc (legacyTag S K) e (0 + j)
      (walk (enc (legacyTag S K)) (dec (legacyTag S K)) g e 0 j b) ∉ sha1Pts20 := by
    rw [mem_sha1Pts20]
    rintro ⟨h1, h2⟩
    by_cases he : (e : ℕ) < S
    · obtain rfl : j = 0 := by have := hm he; omega
      exact hb he h2
    · simp only [enc, legacyTag, he, ↓reduceIte] at h1
      split_ifs at h1
  simp only [CommitReveal.mix, hnot, ↓reduceIte]

/-- The commitments of the candidates do not depend on the oracle at the SHA1 points of 20-byte
    values, when no scalar secret has 20 bytes. -/
private theorem comOf_mix {S K N : ℕ} (w g : Point → Answer)
    (x : Fin ((S + K) * (N + 1)) → Bytes)
    (hx : ∀ k, ((Redraw.ent k : Fin (S + K)) : ℕ) < S → (x k).val.length ≠ 20) :
    Redraw.comOf (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K))
        (CommitReveal.mix sha1Pts20 w g) x =
      Redraw.comOf (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) g x := by
  funext i j
  refine walk_mix w g i _ (fun hi => ?_) _ (fun hi => ?_)
  · simpa using hx (Redraw.idx i j) (by simpa using hi)
  · simp [legacyLen, hi]

/-- So does the key that the builder returns (it depends on the oracle through `comOf`). -/
private theorem deployedKey_mix {S K N : ℕ} (w g : Point → Answer)
    (x : Fin ((S + K) * (N + 1)) → Bytes)
    (hx : ∀ k, ((Redraw.ent k : Fin (S + K)) : ℕ) < S → (x k).val.length ≠ 20) :
    Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset
        (CommitReveal.mix sha1Pts20 w g) x =
      Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset g x := by
  have hpk : ∀ H : Point → Answer,
      Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset H x =
        (Redraw.pick x (Redraw.sel Dset (Redraw.comOf (legacyLen S K) (enc (legacyTag S K))
          (dec (legacyTag S K)) H x)),
        fun i => Redraw.comOf (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) H x i
          (Redraw.sel Dset (Redraw.comOf (legacyLen S K) (enc (legacyTag S K))
            (dec (legacyTag S K)) H x) i)) := fun _ => rfl
  rw [hpk, hpk, comOf_mix w g x hx]

/-- A uniform oracle answers a fixed SHA1 point with a prescribed commitment with probability at
    most `2^-160`. -/
private theorem prEvent_first20_le (c : Bytes) :
    Pr{let w ← $ᵗ (Point → Answer)}[first20 (w (Tag.sha1, c)) = c] ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  refine Script.prEvent_uniformTable_cell_le (Tag.sha1, c) _ _ fun g => ?_
  simp only [Function.update_self]
  refine ((SampleableType.prEvent_uniformSample_le_div_iff _).mpr
    (card_fibre_read_le .sha1 c)).trans ?_
  rw [card_answer]
  refine ENNReal.div_le_of_le_mul ?_
  have h2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 160 * ((2 ^ 96 : ℕ) : ℝ≥0∞) := by
    push_cast
    norm_num
  rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

private theorem card_filter_le (S K : ℕ) :
    (Finset.univ.filter fun e : Fin (S + K) => S ≤ (e : ℕ)).card ≤ K := by
  calc _ ≤ (Finset.range K).card :=
        Finset.card_le_card_of_injOn (fun e : Fin (S + K) => (e : ℕ) - S)
          (fun e he => by simp at he ⊢; omega)
          (fun e he e' he' h => by simp at he he' h; exact Fin.ext (by omega))
    _ = K := Finset.card_range K

/-- The commitments of the builder's key are 20 bytes long. -/
private theorem deployedKey_snd_length {S K N : ℕ} (H : Point → Answer)
    (x : Fin ((S + K) * (N + 1)) → Bytes) (e : Fin (S + K)) :
    ((Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset H
      x).2 e).val.length = 20 :=
  Script.legacy_pkOf_length H _ e

/-- A list entry's commitment is the walk of its secret through three links. -/
private theorem walk_deployedKey {S K N : ℕ} (H : Point → Answer)
    (x : Fin ((S + K) * (N + 1)) → Bytes) (e : Fin (S + K)) (he : S ≤ (e : ℕ)) :
    walk (enc (legacyTag S K)) (dec (legacyTag S K)) H e 0 3
        ((Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset H
          x).1 e) =
      (Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset H
        x).2 e := by
  have h3 : legacyLen S K e = 3 := by simp [legacyLen, not_lt.mpr he]
  unfold Redraw.deployedKey pkOf
  simp only [h3]

/-- For fixed candidates, the event of `legacy_alias_le` has probability at most `K · 2^-160`:
    the key is determined by the oracle off the SHA1 points of 20-byte values, and the oracle at
    the alias point `(sha1, C_e)` is uniform and independent of it. -/
private theorem alias_le_fixed {S K N : ℕ} (x : Fin ((S + K) * (N + 1)) → Bytes)
    (hx : ∀ k, ((Redraw.ent k : Fin (S + K)) : ℕ) < S → (x k).val.length ≠ 20) :
    Pr{let H ← $ᵗ (Point → Answer)}[AliasEv S K H (Redraw.deployedKey (legacyLen S K)
      (enc (legacyTag S K)) (dec (legacyTag S K)) Dset H x)] ≤ (K : ℝ≥0∞) * (2 ^ 160)⁻¹ := by
  rw [← bind_pure_comp, CommitReveal.prEvent_mix sha1Pts20, Script.prEvent_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
  rw [bind_pure_comp]
  refine (prEvent_mono _ _ (fun w => ∃ e ∈ Finset.univ.filter
    (fun e : Fin (S + K) => S ≤ (e : ℕ)), first20 (w (Tag.sha1,
      (Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset g
        x).2 e)) = (Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K))
          (dec (legacyTag S K)) Dset g x).2 e) ?_).trans ?_
  · rintro w ⟨e, he, hAO⟩
    rw [deployedKey_mix w g x hx] at hAO
    obtain ⟨-, -, h3⟩ := hAO
    have hS : ¬ (e : ℕ) < S := not_lt.mpr he
    rw [walk_mix w g e _ (fun h => absurd h hS) 3 (fun h => absurd h hS),
      walk_deployedKey g x e he] at h3
    have hmem : (Tag.sha1, (Redraw.deployedKey (legacyLen S K) (enc (legacyTag S K))
        (dec (legacyTag S K)) Dset g x).2 e) ∈ sha1Pts20 :=
      mem_sha1Pts20.mpr ⟨rfl, deployedKey_snd_length g x e⟩
    refine ⟨e, by simpa using he, ?_⟩
    simpa [legacyAlias, CommitReveal.mix, hmem] using h3
  · refine (prEvent_exists_finset_le_card_mul _ _ _ (ε := ((2 : ℝ≥0∞) ^ 160)⁻¹)
      fun e _ => prEvent_first20_le _).trans ?_
    gcongr
    exact_mod_cast card_filter_le S K

/-- No scalar secret of the builder has 20 bytes. -/
private theorem bigSecrets_length_ne {A : Type} {S K N Lw : ℕ} {n : Fin S → ℕ}
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A)
    (cell : A → (j : Fin S) → Fin (n j)) {x : Fin ((S + K) * (N + 1)) → Bytes}
    (hx : x ∈ support (Redraw.bigSecrets (T := N) aux (legacyF (K := K) Lw n cell))) :
    ∀ k, ((Redraw.ent k : Fin (S + K)) : ℕ) < S → (x k).val.length ≠ 20 := by
  simp only [Redraw.bigSecrets, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨a, -, r, -, rfl⟩ := hx
  intro k hk
  have := length_legacyF Lw n cell a (Redraw.ent k) (r k)
  simp only [hk, ↓reduceIte] at this
  show (legacyF Lw n cell a (Redraw.ent k) (r k)).val.length ≠ 20
  omega

/-- An alias fixed point of a list commitment has probability at most `K · 2^-160`. -/
theorem legacy_alias_le {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (t : ℕ) (ht : 0 < t) :
    Pr{let H ← $ᵗ (Point → Answer); let k ← (legacyBase L N Lw n aux cell t ht).keygen H}[
      ∃ e : Fin (L.S + L.K), L.S ≤ (e : ℕ) ∧
        AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H k.2 (e, 3)
          (walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H e 0 3 (k.1 e))] ≤
      (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹ := by
  have _ := hm -- not needed: a scalar secret is an opening, never 20 bytes, whatever `n` and `Lw`
  have h1 :
      Pr{let H ← $ᵗ (Point → Answer);
          let k ← (legacyBase L N Lw n aux cell t ht).keygen H}[AliasEv L.S L.K H k] =
        Pr{let H ← $ᵗ (Point → Answer);
            let x ← Redraw.bigSecrets (T := N) aux (legacyF Lw n cell)}[AliasEv L.S L.K H
              (Redraw.deployedKey (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
                (dec (legacyTag L.S L.K)) Dset H x)] := by
    simp only [legacyBase, Redraw.deployedA, prEvent_norm]
  refine h1.trans_le ?_
  rw [Script.pr_swap]
  exact CommitReveal.prEvent_bind_le _ _ fun x hx =>
    alias_le_fixed x (bigSecrets_length_ne aux cell hx)

/-- A key and an oracle without `LegacyKeyOk`: at most `legacyDelta + K · 2^-160`. -/
theorem prob_not_legacyKeyOk_le {A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (hm : ∀ j, 2 ^ 200 ≤ freeWidth Lw (n j))
    (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j)) (ht : 0 < 4 + L.tsum) :
    Pr{let H ← $ᵗ (Point → Answer);
        let k ← (legacyBase L N Lw n aux cell (4 + L.tsum) ht).keygen H}[¬ LegacyKeyOk L H k] ≤
      legacyDelta L N Lw n aux cell ht + (L.K : ℝ≥0∞) * (2 ^ 160)⁻¹ := by
  refine (CommitReveal.prEvent_bind_mono _ _ _ fun H _ => prEvent_mono_of_support _ _
    (fun k => (¬ ∀ e, isStrictDer ((legacyBase L N Lw n aux cell (4 + L.tsum) ht).pk k e).val =
      false) ∨ ∃ e : Fin (L.S + L.K), L.S ≤ (e : ℕ) ∧
        AliasOpen (legacyLen L.S L.K) (legacyAlias L.S L.K) H k.2 (e, 3)
          (walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H e 0 3 (k.1 e)))
    fun k hk h => ?_).trans ?_
  · by_contra hn
    simp only [not_or, not_not, not_exists, not_and] at hn
    exact h ⟨hn.1, legacy_scalar_of_support L N Lw n hm aux cell _ ht H k hk, hn.2⟩
  · exact (Lemmas.prEvent_bind_le_add _ _ _ _ fun H => prEvent_or_le _ _ _).trans
      (add_le_add le_rfl (legacy_alias_le L N Lw n hm aux cell _ ht))

end Introspection.PQSB
