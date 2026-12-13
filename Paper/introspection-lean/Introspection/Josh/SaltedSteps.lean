import Introspection.Script.Step1
import Introspection.Script.Step3

/-! The ideal game, Step 1 and Step 3 of Theorem 2 for a salted signer (`Josh/Salted.lean`).

    Round `j` of the signer uses the nonce `saltNonces σ e j = (σ, e j)`. In the ideal game of
    `idealAll`, every round's label holds its fresh challenge after the signing request
    (`patchAll`), so the labels of the failed rounds answer as in the real game. Step 1 couples the
    real game with it through the exchange of `Script/Step1.lean`: the two games agree unless a
    label queried before the request carries the salt, an event of probability at most
    `Qc / |Sig|` over the salt (`preHit_salt_le`). Step 3 is the Step 3 of Theorem 2 with every
    round's label patched (`step3_all`). -/

namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G Sig J : Type} {t T : Nat}

/-- The nonces of a salted signer: round `j` uses the salt `σ` with the counter `e j`. -/
def saltNonces (σ : Sig) (e : Fin T → J) : Fin T → Sig × J := fun j => (σ, e j)

/-- Distinct counters give distinct nonces. -/
theorem saltNonces_injective (σ : Sig) {e : Fin T → J} (he : Function.Injective e) :
    Function.Injective (saltNonces σ e) := fun _ _ h => he (Prod.mk.inj h).2

/-- The table after the signing request for `m` when round `j` had the label `(m, ρs j)` and the
    challenge `ws j`: each round's label holds its challenge, every other label keeps `chal`. -/
noncomputable def patchAll (chal : M × R → W) (m : M) (ρs : Fin T → R) (ws : Fin T → W) :
    M × R → W :=
  Function.extend (fun j => (m, ρs j)) ws chal

theorem patchAll_of_ne (chal : M × R → W) (m : M) (ρs : Fin T → R) (ws : Fin T → W)
    (l : M × R) (h : l.1 ≠ m) : patchAll chal m ρs ws l = chal l :=
  Function.extend_apply' _ _ _ fun ⟨_, hj⟩ => h (by rw [← hj])

/-- A label queried before the signing request for `m` is a signer's label `(m, ρs j)`. -/
def preHit (H : X → V) (chal : M × R → W) (a : Tree X V M R W G) (ρs : Fin T → R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => ∃ l ∈ a.labels H chal, ∃ j, l = (m, ρs j)

/-- A salted signer's label is queried before the request with probability at most `Qc / |Sig|`
    over the salt: such a label carries the salt, and the adversary reads at most `Qc` labels. -/
theorem preHit_salt_le [Fintype Sig] [SampleableType Sig] (H : X → V) (chal : M × (Sig × J) → W)
    (a : Tree X V M (Sig × J) W G) (e : Fin T → J) (Qc : Nat) (ha : a.Within Qc) :
    Pr{let σ ← $ᵗ Sig}[preHit H chal a (saltNonces σ e)] ≤ (Qc : ℝ≥0∞) / Fintype.card Sig := by
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun σ h => ?_) zero_le
    unfold preHit at h
    simp only [hp] at h
  | request m next =>
    obtain ⟨q', hq, -⟩ := Strategy.within_run Move.Within H chal a Qc ha
    have hlen : ((a.labels H chal).map fun l => l.2.1).length ≤ Qc := by
      rw [List.length_map]
      omega
    refine le_trans (prEvent_mono _ _ (fun σ => σ ∈ (a.labels H chal).map fun l => l.2.1)
      fun σ h => ?_) ((SampleableType.prEvent_uniformSample_mem_le _).trans ?_)
    · unfold preHit at h
      simp only [hp] at h
      obtain ⟨l, hl, j, rfl⟩ := h
      exact List.mem_map.mpr ⟨_, hl, rfl⟩
    · gcongr

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- Whether a round passes is a function `pass` of the public key and the challenge, for every
    key in the support of key generation. -/
def PublicPass (pass : P → W → Bool) : Prop :=
  ∀ H k, k ∈ support (c.base.keygen H) → ∀ w, (c.search H k w).isSome = pass (c.base.pk k) w

/-- The adversary wins the ideal game in which round `j` had the label `(m, ρs j)` and the fresh
    challenge `ws j`, the rounds had the outcome `r`, and after the request the table holds the
    challenge of every round at its label. -/
def idealAll (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G) (ρs : Fin T → R)
    (r : Option (R × G × W)) (ws : Fin T → W) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let out := (next (pub r)).run H (patchAll chal m ρs ws)
    out.1 ≠ m ∧ c.verify H (patchAll chal m ρs ws) (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- `Bad_H` of Step 2 in the ideal game of `idealAll`. -/
def badHAll (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G) (ρs : Fin T → R)
    (r : Option (R × G × W)) (ws : Fin T → W) : Prop :=
  match a.run H chal with
  | .output _ _ g => c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true
  | .request m next =>
    let out := (next (pub r)).run H (patchAll chal m ρs ws)
    c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (c.released r)

/-- The event of Step 3 in the ideal game of `idealAll`. -/
def varWinAll (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G) (ρs : Fin T → R)
    (r : Option (R × G × W)) (ws : Fin T → W) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    let out := (next (pub r)).run H (patchAll chal m ρs ws)
    out.1 ≠ m ∧ c.check (c.base.pk k) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (c.released r)

/-- A win in the ideal game is `Bad_H` or the event of Step 3. -/
theorem idealAll_cover (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G)
    (ρs : Fin T → R) (r : Option (R × G × W)) (ws : Fin T → W)
    (h : c.idealAll H chal k a ρs r ws) :
    c.badHAll H chal k a ρs r ws ∨ c.varWinAll H chal k a ρs r ws := by
  unfold idealAll at h
  unfold badHAll varWinAll
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, verify, Bool.and_eq_true] at h
    exact Or.inl h.1
  | request m next =>
    simp only [hp, verify, Bool.and_eq_true] at h
    obtain ⟨hne, hv, hc⟩ := h
    rw [patchAll_of_ne chal m ρs ws (_, _) hne] at hc
    by_cases hm : c.baseOf ((next (pub r)).run H (patchAll chal m ρs ws)).2.2 ∈
        c.base.mall H (c.base.pk k) (c.released r)
    · exact Or.inr ⟨hne, hc, hv, hm⟩
    · exact Or.inl ⟨hv, hm⟩

/-! ### Step 1: the real game on the exchanged table -/

/-- With distinct nonces, the real game on the exchanged table is the ideal game of `idealAll`,
    unless a label queried before the request is a signer's label. -/
theorem wins_exchange_all (H : X → V) (k : K) (a : Tree X V M R W G) (ρs : Fin T → R)
    (hρ : Function.Injective ρs) (chal : M × R → W) (ws : Fin T → W)
    (h : c.wins H (exchange H a ρs (chal, ws)).1 k ρs a) :
    c.idealAll H chal k a ρs (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ws ∨
      preHit H chal a ρs := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp only [exchange, hp]
    rw [e] at h
    left
    unfold wins at h
    unfold idealAll
    simpa only [hp] using h
  | request m next =>
    by_cases hg : ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
    · have hg' : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j) := ⟨hρ, hg⟩
      have e : exchange H a ρs (chal, ws) = (patchAll chal m ρs ws, fun j => chal (m, ρs j)) := by
        simp only [exchange, hp, patchAll, ite_eq_left hg']
      rw [e] at h
      have hagree : ∀ l ∈ a.labels H chal, patchAll chal m ρs ws l = chal l := fun l hl =>
        Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg l hl j hj.symm)
      obtain ⟨hrun, -⟩ := Strategy.run_congr H chal _ a hagree
      have hinj : Function.Injective (fun j => (m, ρs j)) := fun i j h => hρ (Prod.mk.inj h).2
      have hat (j : Fin T) : patchAll chal m ρs ws (m, ρs j) = ws j := hinj.extend_apply _ _ j
      have hsign : c.sign H (patchAll chal m ρs ws) k m ρs =
          pub (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) := by
        unfold sign pub
        simp only [hat]
      left
      unfold wins at h
      unfold idealAll
      simp only [hrun, hp, hsign] at h
      simpa only [hp] using h
    · right
      unfold preHit
      simp only [hp]
      push Not at hg
      obtain ⟨l, hl, j, hlj⟩ := hg
      exact ⟨l, hl, j, hlj⟩

/-- Step 1 for the salted signer. For a fixed oracle `H`, key and adversary tree with at most `Qc`
    queries to `chal`, the real game is won with probability at most that of the ideal game of
    `idealAll`, in which round `j` uses the fresh challenge `ws j`, plus `Qc / |Sig|`. -/
theorem step1_salt [Fintype M] [Fintype Sig] [Fintype J] [DecidableEq M] [DecidableEq Sig]
    [DecidableEq J] [SampleableType W] [SampleableType Sig] (H : X → V) (k : K)
    (a : Tree X V M (Sig × J) W G) (e : Fin T → J) (he : Function.Injective e) (Qc : Nat)
    (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig}[c.wins H chal k (saltNonces σ e) a] ≤
      Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
        c.idealAll H chal k a (saltNonces σ e)
          (c.rounds H k (List.ofFn fun j => (saltNonces σ e j, ws j))) ws] +
      (Qc : ℝ≥0∞) / Fintype.card Sig := by
  calc
    _ = Pr{let σ ← $ᵗ Sig; let chal ← $ᵗ (M × (Sig × J) → W)}[
          c.wins H chal k (saltNonces σ e) a] := pr_swap _ _ _
    _ = Pr{let σ ← $ᵗ Sig; let chal ← $ᵗ (M × (Sig × J) → W); let ws ← $ᵗ (Fin T → W)}[
          c.wins H (exchange H a (saltNonces σ e) (chal, ws)).1 k (saltNonces σ e) a] := by
      refine prEvent_bind_congr' _ _ _ fun σ => ?_
      have hb : Function.Bijective (Function.uncurry fun (chal : M × (Sig × J) → W)
          (ws : Fin T → W) => exchange H a (saltNonces σ e) (chal, ws)) :=
        exchange_bijective H a _
      rw [← SampleableType.prEvent_uniformSample_fst (β := Fin T → W)
        (fun chal => c.wins H chal k (saltNonces σ e) a)]
      exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
        (fun z => c.wins H z.1 k (saltNonces σ e) a)).symm
    _ ≤ Pr{let σ ← $ᵗ Sig; let chal ← $ᵗ (M × (Sig × J) → W); let ws ← $ᵗ (Fin T → W)}[
          c.idealAll H chal k a (saltNonces σ e)
            (c.rounds H k (List.ofFn fun j => (saltNonces σ e j, ws j))) ws ∨
          preHit H chal a (saltNonces σ e)] :=
      prEvent_bind_mono' _ _ _ fun σ _ => prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_mono _ _ _ fun ws h =>
          c.wins_exchange_all H k a _ (saltNonces_injective σ he) chal ws h
    _ ≤ Pr{let σ ← $ᵗ Sig; let chal ← $ᵗ (M × (Sig × J) → W); let ws ← $ᵗ (Fin T → W)}[
          c.idealAll H chal k a (saltNonces σ e)
            (c.rounds H k (List.ofFn fun j => (saltNonces σ e j, ws j))) ws] +
        Pr{let σ ← $ᵗ Sig; let chal ← $ᵗ (M × (Sig × J) → W); let ws ← $ᵗ (Fin T → W)}[
          preHit H chal a (saltNonces σ e)] := by
      have h := prEvent_or_le
        (do
          let σ ← $ᵗ Sig
          let chal ← $ᵗ (M × (Sig × J) → W)
          let ws ← $ᵗ (Fin T → W)
          pure (σ, chal, ws) : ProbComp _)
        (fun z => c.idealAll H z.2.1 k a (saltNonces z.1 e)
          (c.rounds H k (List.ofFn fun j => (saltNonces z.1 e j, z.2.2 j))) z.2.2)
        (fun z => preHit H z.2.1 a (saltNonces z.1 e))
      simpa only [prEvent_norm] using h
    _ = Pr{let chal ← $ᵗ (M × (Sig × J) → W); let σ ← $ᵗ Sig; let ws ← $ᵗ (Fin T → W)}[
          c.idealAll H chal k a (saltNonces σ e)
            (c.rounds H k (List.ofFn fun j => (saltNonces σ e j, ws j))) ws] +
        Pr{let chal ← $ᵗ (M × (Sig × J) → W); let ws ← $ᵗ (Fin T → W); let σ ← $ᵗ Sig}[
          preHit H chal a (saltNonces σ e)] := by
      rw [pr_swap_first, pr_rotate ($ᵗ Sig) ($ᵗ (M × (Sig × J) → W)) ($ᵗ (Fin T → W))
        fun σ chal _ => preHit H chal a (saltNonces σ e)]
    _ ≤ _ := by
      gcongr
      exact prEvent_bind_le' _ _ _ fun chal _ => prEvent_bind_le' _ _ _ fun _ _ =>
        preHit_salt_le H chal a e Qc ha

/-! ### Step 3: variants on a new message -/

/-- The value that the adversary receives for a read `u` of the table at `l`, after the signing
    request for `m`, when each round's label holds its challenge. -/
noncomputable def patchValAll (m : M) (ρs : Fin T → R) (ws : Fin T → W) (l : M × R) (u : W) : W :=
  patchAll (fun _ => u) m ρs ws l

theorem patchAll_eq_patchValAll (chal : M × R → W) (m : M) (ρs : Fin T → R) (ws : Fin T → W) :
    patchAll chal m ρs ws = fun l => patchValAll m ρs ws l (chal l) := rfl

/-- The ideal game of `idealAll` as a program that reads `chal` through an oracle and ends with
    the verifier's read of the output label. -/
noncomputable def programAll (H : X → V) (ρs : Fin T → R) (ws : Fin T → W)
    (r : Option (R × G × W)) (a : Tree X V M R W G) : OracleComp ((M × R) →ₒ W) Unit :=
  a.prog H (fun _ u => u) fun
    | .output m ρ _ => finalRead (m, ρ)
    | .request m next =>
      (next (pub r)).prog H (patchValAll m ρs ws) fun out => finalRead (out.1, out.2.1)

theorem programAll_budget (H : X → V) (ρs : Fin T → R) (ws : Fin T → W)
    (r : Option (R × G × W)) (a : Tree X V M R W G) (q : Nat) (ha : a.Within q) :
    IsTotalQueryBound (programAll H ρs ws r a) (q+1) := by
  refine Strategy.prog_budget H _ _ Move.Within ?_ a q ha
  intro out q' hout
  cases out with
  | output m ρ g => exact finalRead_budget _ _
  | request m next =>
    exact Strategy.prog_budget H _ _ (fun _ _ => True) (fun _ _ _ => finalRead_budget _ _)
      _ _ (hout (pub r))

theorem programAll_log (H : X → V) (ρs : Fin T → R) (ws : Fin T → W)
    (r : Option (R × G × W)) (a : Tree X V M R W G) (chal : M × R → W) (m : M)
    (next : Option (R × G) → Strategy X V (M × R) W (M × R × G))
    (hp : a.run H chal = .request m next) :
    let out := (next (pub r)).run H (patchAll chal m ρs ws)
    (⟨(out.1, out.2.1), chal (out.1, out.2.1)⟩ : (_ : M × R) × W) ∈
      tableQueryLog (programAll H ρs ws r a) chal := by
  intro out
  refine Strategy.prog_log H _ _ a chal _ ?_
  rw [hp]
  refine Strategy.prog_log H _ _ _ chal _ ?_
  rw [← patchAll_eq_patchValAll]
  simp only [finalRead, tableQueryLog_query_bind, tableQueryLog_pure, List.mem_cons_self, out]

/-- Step 3 with every round's label patched. For fixed nonces, fresh challenges and outcome `r`,
    over the uniform table `chal`, the adversary outputs a variant of the released base signature
    that passes the puzzle checks on a new message with probability at most `(Qc + 1) * α`. -/
theorem step3_all [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    (α : ℝ≥0∞) (hα : c.ForgerBound α) (H : X → V) (k : K) (a : Tree X V M R W G) (Qc : Nat)
    (ha : a.Within Qc) (ρs : Fin T → R) (ws : Fin T → W) (r : Option (R × G × W))
    (hr : ∀ ρ g w, r = some (ρ, g, w) → c.search H k w = some g) :
    Pr{let chal ← $ᵗ (M × R → W)}[c.varWinAll H chal k a ρs r ws] ≤ (Qc + 1) * α := by
  rcases r with _ | ⟨ρ, g₀, w₀⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
    unfold varWinAll at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, released] at h
      rw [c.base.mall_empty] at h
      exact h.2.2.2
  · let bad (l : M × R) (chal : M × R → W) : Prop :=
      ∃ g, c.check (c.base.pk k) (chal l) g = true ∧
        c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)
    have hbad (l : M × R) (chal : M × R → W) :
        Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
      simpa only [bad, Function.update_self] using hα H k g₀ ⟨w₀, hr ρ g₀ w₀ rfl⟩
    have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × R => W)
      (programAll H ρs ws (some (ρ, g₀, w₀)) a) (Qc+1) (programAll_budget H ρs ws _ a Qc ha)
      bad α hbad
    refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
    apply prEvent_mono
    intro chal h
    unfold varWinAll at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp] at h
      exact ⟨_, programAll_log H ρs ws _ a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩

end Construction
end Introspection.Script
