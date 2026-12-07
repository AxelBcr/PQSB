import Introspection.Compose.SegwitFlight

/-! The Favilla KEY's signer that stops (`pqv.c`, `pqv_spend`): when a gate key would be the
    point at infinity, `key_of` refuses it (line 433) and the KEY returns an error (lines
    495-496) before it writes its record (line 505), so it releases nothing.

    Generic part (`Script`).
    * `AbortMove`, `AbortTree`: adversaries whose signing request is answered by `none` when the
      signer stopped, and by `some r` with the reply `r` of `Construction.sign` otherwise: the
      stop is visible.
    * `Construction.signAbort`: the signer of `Construction.sign` that stops at the released
      round when `ab` holds at its challenge and payload; `flightWinsAbort`,
      `flightAdvantageJointAbort`: the game of `flightAdvantageJoint` with this signer, a stop
      counted as a forgery.
    * `flightAdvantageJointAbort_le`: a win or a stop has probability at most that of a win of
      the same adversary without the stop (`AbortTree.toTree`, the reply `r` read as `some r`)
      plus `T·(β + Qc/|R|)`, where `β` bounds the probability that the search succeeds at a
      uniform challenge with a payload at which the signer stops. The two games are identical
      until the signer stops (`flightWinsAbort_cover`). The stop has probability at most `β` at
      each round whose label the adversary did not query (the table is exchanged at that label
      with a fresh challenge, `exchange`, as in Step 1 of Theorem 2), and the label of round
      `j` was queried with probability at most `Qc/|R|` (`aborted_le`).

    The KEY (`PQSB`).
    * `keyStops`, `favStops`, `favillaStop`: the KEY stops at a position `i < h` when
      `c - z1 = 0` or `-c - z0 = 0` modulo the group order, with `c = e·s·(n + 1)/2`, `s` the
      scalar of the position's opening, `e` the sign of the phone's request (`sgn`, any
      function of the public key and the challenge, like the order `ord`), `z1 = z_i` and
      `z0 = z_(i+1)` the digests of the transaction (`dig`).
    * `pqv_loop_iff`, `favStops_eq_false_iff`: `keyStops` is the whole stop of the loop. Its
      other two errors, `exact_test` (line 490) and the length of `T` (line 492), never happen
      once the coarse test of the position has passed (`pqvExact_of_coarse`,
      `pqv_len_of_exact`), and `key_of` refuses exactly `x = 0` (`pqv_mul_rinv_ne_zero`).
    * `favillaStop_le`: with each digest uniform on 256 bits (`hdig`, the paper's random-oracle
      model of the BIP 143 digests), a round stops with probability at most
      `(h + 1)·2E·2·2^-256`: a stop puts one of the `h + 1` digests at one of the `2E` values
      `±s·k` of the vault's scalars. The selection depends on the digests, so the bound takes
      every scalar, not only the selected ones.
    * `favilla_key_lock_in_flight_stop`, `favilla_key_lock_in_flight_stop_num`: the KEY as built
      (`favilla_key_lock_in_flight_keys`) with this signer; at `T ≤ 2^64` the stop adds less
      than `2^-177 + 2·Qc·T/|R|`.

    A stop counts as a loss, so what the phone does after a stop, such as a second request (the
    KEY writes no record), does not affect the bound. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t : ℕ}

/-! ## Strategies with another output -/

namespace Strategy

/-- The strategy `s` with its output passed through `f`. -/
def mapOut (f : α → β) : Strategy X V L W α → Strategy X V L W β
  | .done out => .done (f out)
  | .chal l next => .chal l fun w => mapOut f (next w)
  | .hash x next => .hash x fun v => mapOut f (next v)

theorem run_mapOut (f : α → β) (H : X → V) (chal : L → W) (s : Strategy X V L W α) :
    (s.mapOut f).run H chal = f (s.run H chal) := by
  induction s with
  | done out => rfl
  | chal l next ih => exact ih (chal l)
  | hash x next ih => exact ih (H x)

theorem labels_mapOut (f : α → β) (H : X → V) (chal : L → W) (s : Strategy X V L W α) :
    (s.mapOut f).labels H chal = s.labels H chal := by
  induction s with
  | done out => rfl
  | chal l next ih => simp only [mapOut, labels, ih]
  | hash x next ih => exact ih (H x)

theorem within_mapOut (f : α → β) {leaf : α → ℕ → Prop} {leaf' : β → ℕ → Prop}
    (hf : ∀ out q, leaf out q → leaf' (f out) q) {s : Strategy X V L W α} {q : ℕ}
    (h : s.Within leaf q) : (s.mapOut f).Within leaf' q := by
  induction h with
  | done out q hl => exact .done _ _ (hf out q hl)
  | chal l next q _ ih => exact .chal _ _ _ ih
  | hash x next q _ ih => exact .hash _ _ _ ih

theorem hashWithin_mapOut (f : α → β) {leaf : α → ℕ → Prop} {leaf' : β → ℕ → Prop}
    (hf : ∀ out q, leaf out q → leaf' (f out) q) {s : Strategy X V L W α} {q : ℕ}
    (h : s.HashWithin leaf q) : (s.mapOut f).HashWithin leaf' q := by
  induction h with
  | done out q hl => exact .done _ _ (hf out q hl)
  | chal l next q _ ih => exact .chal _ _ _ ih
  | hash x next q _ ih => exact .hash _ _ _ ih

end Strategy

/-! ## Adversaries that see the stop -/

/-- The end of the first phase of an adversary of a signer that may stop: its output, or its
    single signing request with the strategy that continues from the reply, `none` when the
    signer stopped and `some r` when it replied `r` (`r = none` when it gave up). -/
inductive AbortMove (X V M R W G : Type) where
  | output (m : M) (ρ : R) (g : G)
  | request (m : M) (next : Option (Option (R × G)) → Strategy X V (M × R) W (M × R × G))

/-- A deterministic one-time adversary of a signer that may stop. -/
abbrev AbortTree (X V M R W G : Type) := Strategy X V (M × R) W (AbortMove X V M R W G)

/-- The budget of the second phase: at most `q` queries to `chal`, for every reply. -/
def AbortMove.Within : AbortMove X V M R W G → ℕ → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).Within (fun _ _ => True) q

/-- The budget of the second phase: at most `q` queries to `H`, for every reply. -/
def AbortMove.HashWithin : AbortMove X V M R W G → ℕ → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

/-- At most `q` queries to `chal` on every path, both phases together. -/
def AbortTree.Within (a : AbortTree X V M R W G) (q : ℕ) : Prop :=
  Strategy.Within AbortMove.Within a q

/-- At most `q` queries to `H` on every path, both phases together. -/
def AbortTree.HashWithin (a : AbortTree X V M R W G) (q : ℕ) : Prop :=
  Strategy.HashWithin AbortMove.HashWithin a q

/-- The move for a signer that never stops: the reply `r` is passed on as `some r`. -/
def AbortMove.toMove : AbortMove X V M R W G → Move X V M R W G
  | .output m ρ g => .output m ρ g
  | .request m next => .request m fun r => next (some r)

/-- The adversary `a` against a signer that never stops. -/
def AbortTree.toTree (a : AbortTree X V M R W G) : Tree X V M R W G :=
  a.mapOut AbortMove.toMove

theorem AbortTree.toTree_within {a : AbortTree X V M R W G} {q : ℕ} (h : a.Within q) :
    a.toTree.Within q :=
  Strategy.within_mapOut _ (fun m q hm => by
    cases m with
    | output => trivial
    | request m next => exact fun r => hm (some r)) h

theorem AbortTree.toTree_hashWithin {a : AbortTree X V M R W G} {q : ℕ} (h : a.HashWithin q) :
    a.toTree.HashWithin q :=
  Strategy.hashWithin_mapOut _ (fun m q hm => by
    cases m with
    | output => trivial
    | request m next => exact fun r => hm (some r)) h

namespace Construction
variable (c : Construction X V K P N S t W G)

/-! ## The signer that stops -/

/-- The signer of `sign` that stops at the released round when `ab` holds at its challenge
    and payload: the reply is `none` (the stop), `some none` when every round failed, and
    `some (some (ρ, g))` for a released payload `g` with the nonce `ρ`. -/
def signAbort (ab : K → W → G → Bool) (H : X → V) (chal : M × R → W) (k : K) (m : M)
    {T : ℕ} (ρs : Fin T → R) : Option (Option (R × G)) :=
  match c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) with
  | none => some none
  | some (ρ, g, w) => if ab k w g then none else some (some (ρ, g))

/-- `flightWins` with the signer that stops. -/
def flightWinsAbort (ab : K → W → G → Bool) (Acc : (X → V) → P → W → G → Prop) (H : X → V)
    (chal : M × R → W) (k : K) {T : ℕ} (ρs : Fin T → R) (a : AbortTree X V M R W G) : Prop :=
  match a.run H chal with
  | .output m ρ g => Acc H (c.base.pk k) (chal (m, ρ)) g
  | .request m next =>
    let out := (next (c.signAbort ab H chal k m ρs)).run H chal
    out.1 ≠ m ∧ Acc H (c.base.pk k) (chal (out.1, out.2.1)) out.2.2

/-- The signer stops at the released round of the request of `a`. -/
def aborted (ab : K → W → G → Bool) (H : X → V) (chal : M × R → W) (k : K) {T : ℕ}
    (ρs : Fin T → R) (a : Tree X V M R W G) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => ∃ ρ g w,
    c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) = some (ρ, g, w) ∧ ab k w g = true

/-- The search succeeds at the challenge `w` with a payload at which the signer stops. -/
def abortsAt (ab : K → W → G → Bool) (H : X → V) (k : K) (w : W) : Prop :=
  ∃ g, c.search H k w = some g ∧ ab k w g = true

/-- The signer would stop at the label `(m, ρ)` of the request message `m` of `a`. -/
def abortsLabel (ab : K → W → G → Bool) (H : X → V) (k : K) (a : Tree X V M R W G)
    (chal : M × R → W) (ρ : R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => c.abortsAt ab H k (chal (m, ρ))

/-- `abortsLabel` at a label that the first phase of `a` did not query. -/
def abortsFresh (ab : K → W → G → Bool) (H : X → V) (k : K) (a : Tree X V M R W G)
    (chal : M × R → W) (ρ : R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => (∀ l ∈ a.labels H chal, l ≠ (m, ρ)) ∧ c.abortsAt ab H k (chal (m, ρ))

/-- The first phase of `a` queried the label `(m, ρ)` of its request message `m`. -/
def labelHit (H : X → V) (a : Tree X V M R W G) (chal : M × R → W) (ρ : R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => ∃ l ∈ a.labels H chal, l = (m, ρ)

/-- **Identical until the stop.** A win against the signer that stops is a win of the same
    adversary against the signer that never stops, or the stop. -/
theorem flightWinsAbort_cover (ab : K → W → G → Bool) (Acc : (X → V) → P → W → G → Prop)
    (H : X → V) (chal : M × R → W) (k : K) {T : ℕ} (ρs : Fin T → R)
    (a : AbortTree X V M R W G) (h : c.flightWinsAbort ab Acc H chal k ρs a) :
    c.flightWins Acc H chal k ρs a.toTree ∨ c.aborted ab H chal k ρs a.toTree := by
  unfold flightWinsAbort at h
  unfold flightWins aborted AbortTree.toTree
  rw [Strategy.run_mapOut]
  cases hp : a.run H chal with
  | output m ρ g =>
    rw [hp] at h
    exact Or.inl h
  | request m next =>
    rw [hp] at h
    simp only [AbortMove.toMove, sign]
    cases hr : c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) with
    | none =>
      simp only [signAbort, hr] at h
      exact Or.inl h
    | some x =>
      obtain ⟨ρ, g, w⟩ := x
      by_cases hab : ab k w g = true
      · exact Or.inr ⟨ρ, g, w, rfl, hab⟩
      · simp only [signAbort, hr, hab, Bool.false_eq_true, ↓reduceIte] at h
        exact Or.inl h

/-- The released round is one of the rounds: a stop is a stop at the label of some round. -/
theorem aborted_label (ab : K → W → G → Bool) (H : X → V) (chal : M × R → W) (k : K) {T : ℕ}
    (ρs : Fin T → R) (a : Tree X V M R W G) (h : c.aborted ab H chal k ρs a) :
    ∃ j, c.abortsLabel ab H k a chal (ρs j) := by
  unfold aborted at h
  unfold abortsLabel
  cases hp : a.run H chal with
  | output m ρ g => rw [hp] at h; exact h.elim
  | request m next =>
    rw [hp] at h
    obtain ⟨ρ, g, w, hr, hab⟩ := h
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (c.rounds_mem H k _ ρ g w hr)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    exact ⟨j, g, c.rounds_search H k _ _ g _ hr, hab⟩

/-- For a fixed table, the first phase queried the label of a uniform nonce with probability
    at most `Qc/|R|`. -/
theorem labelHit_le [Fintype R] [SampleableType R] (H : X → V) (a : Tree X V M R W G)
    (chal : M × R → W) (Qc : ℕ) (ha : a.Within Qc) :
    Pr{let ρ ← $ᵗ R}[labelHit H a chal ρ] ≤ (Qc : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨q', hq, -⟩ := Strategy.within_run Move.Within H chal a Qc ha
  refine le_trans (prEvent_mono _ _ (fun ρ => ρ ∈ (a.labels H chal).map Prod.snd)
    fun ρ h => ?_) ((SampleableType.prEvent_uniformSample_mem_le _).trans ?_)
  · unfold labelHit at h
    cases hp : a.run H chal with
    | output m ρ' g => rw [hp] at h; exact h.elim
    | request m next =>
      rw [hp] at h
      obtain ⟨l, hl, rfl⟩ := h
      exact List.mem_map.mpr ⟨_, hl, rfl⟩
  · gcongr
    simp only [List.length_map]
    exact_mod_cast (show (a.labels H chal).length ≤ Qc by omega)

variable [DecidableEq M] [DecidableEq R]

/-- At a fixed nonce `ρ`, the signer stops at a label that the first phase did not query
    with probability at most that of a uniform challenge: exchange the table at that label
    with a fresh challenge (`exchange` with one round). -/
theorem abortsFresh_le [Fintype M] [Fintype R] [SampleableType W] (ab : K → W → G → Bool)
    (H : X → V) (k : K) (a : Tree X V M R W G) (ρ : R) :
    Pr{let chal ← $ᵗ (M × R → W)}[c.abortsFresh ab H k a chal ρ] ≤
      Pr{let w ← $ᵗ W}[c.abortsAt ab H k w] := by
  classical
  let ρs : Fin 1 → R := fun _ => ρ
  have hinj : Function.Injective ρs := fun i j _ => Subsingleton.elim i j
  have hb : Function.Bijective (Function.uncurry fun (chal : M × R → W) (ws : Fin 1 → W) =>
      exchange H a ρs (chal, ws)) := exchange_bijective H a ρs
  rw [← SampleableType.prEvent_uniformSample_fst (β := Fin 1 → W)
    (fun chal => c.abortsFresh ab H k a chal ρ),
    ← SampleableType.prEvent_uniformSample_pair_of_bijective hb
      (fun z => c.abortsFresh ab H k a z.1 ρ)]
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin 1 → W)}[c.abortsAt ab H k (ws 0)] := by
      refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ws hF => ?_
      unfold abortsFresh at hF
      cases hp : a.run H chal with
      | output m ρ' g =>
        have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp only [exchange, hp]
        rw [e, hp] at hF
        exact hF.elim
      | request m next =>
        by_cases hg : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
        · have e : exchange H a ρs (chal, ws) =
              (Function.extend (fun j => (m, ρs j)) ws chal, fun j => chal (m, ρs j)) := by
            simp only [exchange, hp, ite_eq_left hg]
          set chal' := Function.extend (fun j => (m, ρs j)) ws chal with hchal'
          have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
            Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg.2 l hl j hj.symm)
          obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
          rw [e] at hF
          simp only [hrun, hp] at hF
          have hw : chal' (m, ρ) = ws 0 :=
            (show Function.Injective fun j : Fin 1 => (m, ρs j) from
              fun i j _ => Subsingleton.elim i j).extend_apply ws chal 0
          rw [← hw]
          exact hF.2
        · have e : exchange H a ρs (chal, ws) = (chal, ws) := by
            simp only [exchange, hp, ite_eq_right hg]
          rw [e, hp] at hF
          exact absurd ⟨hinj, fun l hl j => hF.1 l hl⟩ hg
    _ ≤ Pr{let ws ← $ᵗ (Fin 1 → W)}[c.abortsAt ab H k (ws 0)] := by
      rw [pr_swap]
      exact pr_drop_le _ _ _
    _ ≤ _ := prEvent_uniformTable_cell_le 0 _ _ fun ws => by simp

/-- **The stop.** For a fixed oracle, key and adversary tree with at most `Qc` queries to
    `chal`, the signer stops with probability at most `T·(β + Qc/|R|)`, when the search
    succeeds at a uniform challenge with a payload at which it stops with probability at most
    `β`. -/
theorem aborted_le [Fintype M] [Fintype R] [SampleableType W] [SampleableType R]
    (ab : K → W → G → Bool) (H : X → V) (k : K) (a : Tree X V M R W G) (Qc : ℕ)
    (ha : a.Within Qc) (β : ℝ≥0∞) (hβ : Pr{let w ← $ᵗ W}[c.abortsAt ab H k w] ≤ β) (T : ℕ) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[c.aborted ab H chal k ρs a] ≤
      T * (β + (Qc : ℝ≥0∞) / Fintype.card R) := by
  have hround (j : Fin T) :
      Pr{let z ← (do let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); pure (chal, ρs))}[
        c.abortsLabel ab H k a z.1 (z.2 j)] ≤ β + (Qc : ℝ≥0∞) / Fintype.card R := by
    simp only [prEvent_norm]
    calc
      _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[c.abortsLabel ab H k a chal ρ] :=
        prEvent_bind_mono' _ _ _ fun chal _ => by
          simpa only [prEvent_norm] using prEvent_uniformTable_cell_le j
            (fun ρs => c.abortsLabel ab H k a chal (ρs j)) _ fun ρs => by simp
      _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[
            c.abortsFresh ab H k a chal ρ ∨ labelHit H a chal ρ] := by
        refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρ h => ?_
        unfold abortsLabel at h
        unfold abortsFresh labelHit
        cases hp : a.run H chal with
        | output m ρ' g => rw [hp] at h; exact h.elim
        | request m next =>
          rw [hp] at h
          by_cases hl : ∀ l ∈ a.labels H chal, l ≠ (m, ρ)
          · exact Or.inl ⟨hl, h⟩
          · simp only [not_forall, not_not, exists_prop] at hl
            exact Or.inr hl
      _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[c.abortsFresh ab H k a chal ρ] +
          Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R}[labelHit H a chal ρ] := by
        have h := prEvent_or_le
          (do let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; pure (chal, ρ) : ProbComp _)
          (fun z => c.abortsFresh ab H k a z.1 z.2) (fun z => labelHit H a z.1 z.2)
        simpa only [prEvent_norm] using h
      _ ≤ _ := by
        gcongr
        · rw [pr_swap]
          exact prEvent_bind_le' _ _ _ fun ρ _ => (c.abortsFresh_le ab H k a ρ).trans hβ
        · exact prEvent_bind_le' _ _ _ fun chal _ => labelHit_le H a chal Qc ha
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[
          ∃ j, c.abortsLabel ab H k a chal (ρs j)] :=
      prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρs h =>
        c.aborted_label ab H chal k ρs a h
    _ ≤ _ := by
      have h := prEvent_exists_le_card_mul
        (do let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); pure (chal, ρs) : ProbComp _)
        (fun j z => c.abortsLabel ab H k a z.1 (z.2 j)) hround
      simpa only [prEvent_norm, Fintype.card_fin] using h

section games
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R]
  [SampleableType W] [SampleableType R]

/-- `flightAdvantageJoint` with the signer that stops (`signAbort`): the adversary sees the
    stop, and wins on a message other than the one it had asked for. A stop counts as a
    forgery: the event is a win jointly with `ev`, or a stop. -/
noncomputable def flightAdvantageJointAbort (ab : K → W → G → Bool) (ev : K → Prop) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : P → ProbComp (AbortTree X V M R W G)) :
    ℝ≥0∞ :=
  prEvent (do
    let H ← $ᵗ (X → V)
    let chal ← $ᵗ (M × R → W)
    let k ← c.base.keygen H
    let a ← adv (c.base.pk k)
    let ρs ← $ᵗ (Fin T → R)
    pure ((c.flightWinsAbort ab Acc H chal k ρs a ∧ ev k) ∨ c.aborted ab H chal k ρs a.toTree))

/-- **The signer that stops.** A win against it, or a stop, has probability at most that of a
    win of the same adversary against the signer that never stops, plus `T·(β + Qc/|R|)`. -/
theorem flightAdvantageJointAbort_le (ab : K → W → G → Bool) (ev : K → Prop) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : P → ProbComp (AbortTree X V M R W G))
    (β : ℝ≥0∞) (hβ : ∀ H k, Pr{let w ← $ᵗ W}[c.abortsAt ab H k w] ≤ β) (Qc : ℕ)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.flightAdvantageJointAbort ab ev T Acc adv ≤
      c.flightAdvantageJoint ev T Acc (fun p => AbortTree.toTree <$> adv p) +
        T * (β + (Qc : ℝ≥0∞) / Fintype.card R) := by
  have hj : c.flightAdvantageJoint ev T Acc (fun p => AbortTree.toTree <$> adv p) =
      prEvent (do
        let H ← $ᵗ (X → V)
        let chal ← $ᵗ (M × R → W)
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let ρs ← $ᵗ (Fin T → R)
        pure (c.flightWins Acc H chal k ρs a.toTree ∧ ev k)) := by
    simp only [flightAdvantageJoint, experiment, prEvent_norm]
  have hab : prEvent (do
        let H ← $ᵗ (X → V)
        let chal ← $ᵗ (M × R → W)
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let ρs ← $ᵗ (Fin T → R)
        pure (c.aborted ab H chal k ρs a.toTree)) ≤
      T * (β + (Qc : ℝ≥0∞) / Fintype.card R) := by
    simp only [prEvent_norm]
    refine prEvent_bind_le' _ _ _ fun H _ => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.aborted ab H chal ka.1 ρs ka.2.toTree) <$>
        ($ᵗ (Fin T → R)))
    simp only [prEvent_norm] at h
    rw [h]
    refine prEvent_bind_le' _ _ _ fun k _ => prEvent_bind_le' _ _ _ fun a ha => ?_
    simpa only [prEvent_norm] using
      c.aborted_le ab H k a.toTree Qc (AbortTree.toTree_within (hadv _ a ha)) β (hβ H k) T
  have hor := prEvent_or_le
    (do
      let H ← $ᵗ (X → V)
      let chal ← $ᵗ (M × R → W)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let ρs ← $ᵗ (Fin T → R)
      pure (H, chal, k, ρs, a) : ProbComp _)
    (fun z => c.flightWins Acc z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.toTree ∧ ev z.2.2.1)
    (fun z => c.aborted ab z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.toTree)
  simp only [prEvent_norm] at hor hab
  rw [hj]
  simp only [prEvent_norm]
  refine le_trans ?_ (hor.trans (add_le_add le_rfl hab))
  unfold flightAdvantageJointAbort
  simp only [prEvent_norm]
  refine prEvent_bind_mono' _ _ _ fun H _ => prEvent_bind_mono' _ _ _ fun chal _ =>
    prEvent_bind_mono' _ _ _ fun k _ => prEvent_bind_mono' _ _ _ fun a _ =>
      prEvent_mono _ _ _ fun ρs h => ?_
  rcases h with ⟨hw, he⟩ | hs
  · rcases c.flightWinsAbort_cover ab Acc H chal k ρs a hw with hw | hs
    · exact Or.inl ⟨hw, he⟩
    · exact Or.inr hs
  · exact Or.inr hs

end games

end Construction
end Introspection.Script

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

/-! ## The stop of the Favilla KEY -/

/-- `c = e·s·k` of `pqv_spend` (`pqv.c` line 494) modulo the group order `n`, with the scalar
    `s`, the sign `e` (`-1` when `true`, line 385) and `k = (n + 1) / 2`. -/
def keyC (n s : ℕ) (e : Bool) : ZMod n :=
  (if e then -1 else 1) * (s : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n)

/-- The KEY stops at a position: `key_of` (lines 431-438) refuses `x = 0` for the key `A`
    (`x = c - z1`, line 495) or `B` (`x = -c - z0`, line 496), where `z1` and `z0` are the
    digests of the position reduced modulo `n` (lines 492-493). -/
def keyStops (n z0 z1 s : ℕ) (e : Bool) : Prop :=
  keyC n s e - (z1 : ZMod n) = 0 ∨ -keyC n s e - (z0 : ZMod n) = 0

/-- The KEY stops at the request whose witness is `g` at the challenge `w`: some position
    `i < h` stops with the scalar of the opening that `g` carries for it (`unopen`), the sign
    `sgn p w i` of the phone's request and the digests `dig w i` (`z1`) and `dig w (i + 1)`
    (`z0`) of the transaction (lines 451, 458). -/
noncomputable def favStops {P W : Type} (n h c : ℕ) (dig : W → ℕ → Fin (2 ^ 256))
    (sgn : P → W → ℕ → Bool) (p : P) (w : W) (g : Script.Stack) : Bool :=
  @decide (∃ i < h, keyStops n (dig w (i + 1)) (dig w i)
      (unopen (g.getD (Script.grp c i + 2) Script.empty)) (sgn p w i))
    (Classical.propDecidable _)

/-- A digest that takes each of the `2^256` values with probability at most `2^-256` takes
    each residue modulo `n ≥ 2^255` with probability at most `2·2^-256`. -/
theorem prEvent_digest_mod_le {W : Type} [SampleableType W] {n : ℕ} [NeZero n]
    (hn : 2 ^ 256 ≤ 2 * n) (d : W → Fin (2 ^ 256))
    (hd : ∀ z, Pr{let w ← $ᵗ W}[d w = z] ≤ (2 ^ 256)⁻¹) (v : ZMod n) :
    Pr{let w ← $ᵗ W}[((d w : ℕ) : ZMod n) = v] ≤ 2 * (2 ^ 256)⁻¹ := by
  have hone (a : ℕ) : Pr{let w ← $ᵗ W}[(d w : ℕ) = a] ≤ (2 ^ 256)⁻¹ := by
    by_cases ha : a < 2 ^ 256
    · exact le_of_eq_of_le (prEvent_congr _ _ _ fun w => by rw [Fin.ext_iff]) (hd ⟨a, ha⟩)
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w h =>
        ha (h ▸ (d w).isLt)) zero_le
  calc
    _ ≤ Pr{let w ← $ᵗ W}[(d w : ℕ) = v.val ∨ (d w : ℕ) = v.val + n] := by
      refine prEvent_mono _ _ _ fun w h => ?_
      have hm : (d w : ℕ) % n = v.val := by rw [← ZMod.val_natCast, h]
      have h2 : (d w : ℕ) / n < 2 := Nat.div_lt_of_lt_mul (by have := (d w).isLt; omega)
      have hdm := Nat.div_add_mod (d w : ℕ) n
      rw [hm] at hdm
      generalize (d w : ℕ) / n = q at h2 hdm
      interval_cases q <;> omega
    _ ≤ _ := (prEvent_or_le _ _ _).trans (by rw [two_mul]; exact add_le_add (hone _) (hone _))

/-! ## The two other errors of the loop

The loop of `pqv_spend` (`pqv.c` lines 488-496) returns an error at three places: `exact_test`
(line 490), the length of `T` (line 492) and `key_of` (lines 495-496). The first two never
happen once the coarse test of the same position has passed (line 461), and `key_of` refuses
exactly `x = 0`, so `keyStops` is the whole stop (`pqv_loop_iff`). The functions below read the
32-byte arrays of `pqv.c` as big-endian numbers. The proofs use only `2^255 < n`,
`RX·RINV = 1` modulo `n` and the coarse value `s >> 204` of the scalar itself: nothing of the
cells of the vault (`lo`, `hi`, `width`, `spread`). -/

/-- `RX` (`pqv.c` line 13): `r = X(kG)`, 21 bytes. -/
def pqvRX : ℕ := 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63

/-- `RINV` (lines 15-17): the inverse of `RX` modulo `n`. -/
def pqvRINV : ℕ := 0x8eb3eaf183366f8dec875d3d1a86c367b75ca84a06febfc7bd1b542981399a44

/-- `a = 2^(8b - 9)` of `bounds` (lines 70-75), with `b = D - 28`. -/
def pqvA (D : ℕ) : ℕ := 2 ^ (8 * (D - 28) - 9)

/-- `L = 2^(8b - 1) - 1` of `bounds` (lines 70-75), with `b = D - 28`. -/
def pqvL (D : ℕ) : ℕ := 2 ^ (8 * (D - 28) - 1) - 1

/-- `d` of `pqv_spend` (lines 458-459): `2·(z0 - z1)` modulo `n`, `z0` and `z1` reduced. -/
def pqvD (n z0 z1 : ℕ) : ℕ := 2 * ((z0 % n + n - z1 % n) % n) % n

/-- `t = d + e·s` modulo `n` (`m_add`, `m_sub`, lines 32-35), `e = -1` when `true`. -/
def pqvT (n d s : ℕ) (e : Bool) : ℕ := if e then (d + n - s) % n else (d + s) % n

/-- `u = min(t, n - t)` of `exact_test` (lines 297-304), with `m_neg 0 = 0` (lines 36-39). -/
def pqvU (n d s : ℕ) (e : Bool) : ℕ := min (pqvT n d s e) ((n - pqvT n d s e) % n)

/-- `exact_test` (lines 297-304) holds: `a ≤ u ≤ L`. -/
def pqvExact (n d s D : ℕ) (e : Bool) : Prop := pqvA D ≤ pqvU n d s e ∧ pqvU n d s e ≤ pqvL D

/-- `slo = (s >> 204)·2^204` of `pqv_coarse_test` (lines 281-282), from the coarse value
    `s >> 204` of the scalar (`pqv_coarse`, lines 261-265; line 460). -/
def pqvSlo (s : ℕ) : ℕ := s / 2 ^ 204 * 2 ^ 204

/-- `tlo` of `pqv_coarse_test` (line 286): `d + slo`, or `d - shi` with
    `shi = slo + 2^204 - 1`, modulo `n`. -/
def pqvTlo (n d s : ℕ) (e : Bool) : ℕ :=
  if e then (d + n - (pqvSlo s + (2 ^ 204 - 1))) % n else (d + pqvSlo s) % n

/-- `pqv_coarse_test` (lines 278-294) answers `1`: `55 ≤ D ≤ 59`, `shi < n`, the values of `t`
    for the scalars from `slo` to `shi` run from `tlo` to `thi = tlo + 2^204 - 1` without
    passing `n`, and lie all in `[a, L]` or all in `[n - L, n - a]`. -/
def pqvCoarse (n d s D : ℕ) (e : Bool) : Prop :=
  55 ≤ D ∧ D ≤ 59 ∧ pqvSlo s + (2 ^ 204 - 1) < n ∧ pqvTlo n d s e + (2 ^ 204 - 1) < n ∧
    (pqvA D ≤ pqvTlo n d s e ∧ pqvTlo n d s e + (2 ^ 204 - 1) ≤ pqvL D ∨
      n - pqvL D ≤ pqvTlo n d s e ∧ pqvTlo n d s e + (2 ^ 204 - 1) ≤ n - pqvA D)

/-- Bytes of `der_int` (lines 94-99) for the number `v`: its minimal big-endian bytes, with a
    zero byte in front when the first has its top bit set. -/
def derIntLen (v : ℕ) : ℕ :=
  Nat.log 256 v + 1 + if 128 ≤ v / 256 ^ Nat.log 256 v then 1 else 0

/-- Bytes of `der_sig` (lines 100-107) for the pair `(r, u)`, with the type byte. -/
def derSigLen (r u : ℕ) : ℕ := 7 + derIntLen r + derIntLen u

/-- One position of the loop goes through: `exact_test` holds (line 490), `T` has `D` bytes
    (line 492), and `key_of` accepts `x = c - z1` (line 495) and `x = -c - z0` (line 496).
    `key_of` refuses `x = 0` (line 433), and libsecp256k1 refuses `x·RINV` (lines 434-435)
    when it is zero (`x` and `RINV` lie below `n`). -/
def pqvStep (n z0 z1 s D : ℕ) (e : Bool) : Prop :=
  pqvExact n (pqvD n z0 z1) s D e ∧ derSigLen pqvRX (pqvU n (pqvD n z0 z1) s e) = D ∧
    (keyC n s e - (z1 : ZMod n) ≠ 0 ∧ (keyC n s e - (z1 : ZMod n)) * (pqvRINV : ZMod n) ≠ 0) ∧
    (-keyC n s e - (z0 : ZMod n) ≠ 0 ∧ (-keyC n s e - (z0 : ZMod n)) * (pqvRINV : ZMod n) ≠ 0)

/-- A number with `2^(8j + 7) ≤ v < 2^(8j + 15)` takes `j + 2` bytes in DER: `T = (r, u)` has
    exactly `D` bytes when `a ≤ u ≤ L` (line 70). -/
theorem derIntLen_eq {j v : ℕ} (h1 : 2 ^ (8 * j + 7) ≤ v) (h2 : v < 2 ^ (8 * j + 15)) :
    derIntLen v = j + 2 := by
  have q0 : (256 : ℕ) ^ j = 2 ^ (8 * j) := by rw [pow_mul]; norm_num
  have q1 : (256 : ℕ) ^ (j + 1) = 2 ^ (8 * j) * 256 := by rw [pow_succ, q0]
  have q2 : (256 : ℕ) ^ (j + 1 + 1) = 2 ^ (8 * j) * 65536 := by
    rw [pow_succ, q1]; ring
  have e7 : (2 : ℕ) ^ (8 * j + 7) = 2 ^ (8 * j) * 128 := by rw [pow_add]; norm_num
  have e15 : (2 : ℕ) ^ (8 * j + 15) = 2 ^ (8 * j) * 32768 := by rw [pow_add]; norm_num
  rw [e7] at h1
  rw [e15] at h2
  have hX : 0 < 2 ^ (8 * j) := by positivity
  have hv : v ≠ 0 := by omega
  unfold derIntLen
  by_cases hs : v < 2 ^ (8 * j) * 256
  · have hl : Nat.log 256 v = j := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hv⟩), q0, q1]
      omega
    have ht : 128 ≤ v / 256 ^ j := by
      rw [Nat.le_div_iff_mul_le (by positivity), q0]
      omega
    rw [hl, ite_eq_left ht]
  · have hl : Nat.log 256 v = j + 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hv⟩), q1, q2]
      omega
    have ht : ¬ 128 ≤ v / 256 ^ (j + 1) := by
      rw [not_le, Nat.div_lt_iff_lt_mul (by positivity), q1]
      omega
    rw [hl, ite_eq_right ht]

/-- `RX` takes 21 bytes in DER. -/
theorem derIntLen_rx : derIntLen pqvRX = 21 :=
  derIntLen_eq (j := 19) (by norm_num [pqvRX]) (by norm_num [pqvRX])

/-- Between `slo` and `shi`, `t` runs from `tlo` up without passing `n`: `t = tlo + δ` with
    `δ ≤ 2^204 - 1`. -/
theorem pqvT_eq {n d s : ℕ} (e : Bool) (hshi : pqvSlo s + (2 ^ 204 - 1) < n)
    (hthi : pqvTlo n d s e + (2 ^ 204 - 1) < n) :
    ∃ δ ≤ 2 ^ 204 - 1, pqvT n d s e = pqvTlo n d s e + δ := by
  have hsm := Nat.div_add_mod s (2 ^ 204)
  have hr : s % 2 ^ 204 < 2 ^ 204 := Nat.mod_lt _ (by positivity)
  have hslo : pqvSlo s = 2 ^ 204 * (s / 2 ^ 204) := Nat.mul_comm _ _
  cases e
  · refine ⟨s % 2 ^ 204, by omega, ?_⟩
    simp only [pqvT, pqvTlo, Bool.false_eq_true, ↓reduceIte] at hthi ⊢
    rw [← Nat.mod_eq_of_lt (show (d + pqvSlo s) % n + s % 2 ^ 204 < n by omega),
      Nat.mod_add_mod]
    congr 1
    omega
  · refine ⟨2 ^ 204 - 1 - s % 2 ^ 204, by omega, ?_⟩
    simp only [pqvT, pqvTlo, ↓reduceIte] at hthi ⊢
    rw [← Nat.mod_eq_of_lt (show (d + n - (pqvSlo s + (2 ^ 204 - 1))) % n
      + (2 ^ 204 - 1 - s % 2 ^ 204) < n by omega), Nat.mod_add_mod]
    congr 1
    omega

/-- **Line 490 never returns.** `exact_test` holds once the coarse test has passed: `t` lies in
    the window that the coarse test found, `[a, L]` or `[n - L, n - a]`, and `2L < n`. -/
theorem pqvExact_of_coarse {n d s D : ℕ} {e : Bool} (hn : 2 ^ 255 < n)
    (hco : pqvCoarse n d s D e) : pqvExact n d s D e := by
  obtain ⟨hD1, hD2, hshi, hthi, hw⟩ := hco
  have hL : 2 * pqvL D < n := by
    have hp : 2 ^ (8 * (D - 28) - 1) ≤ 2 ^ 247 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 0 < 2 ^ (8 * (D - 28) - 1) := by positivity
    have h255 : (2 : ℕ) ^ 255 = 2 ^ 247 * 256 := by norm_num
    unfold pqvL
    omega
  have hA : 0 < pqvA D := by unfold pqvA; positivity
  obtain ⟨δ, hδ, ht⟩ := pqvT_eq e hshi hthi
  have ht0 : 0 < pqvT n d s e := by rcases hw with h | h <;> omega
  have hm : (n - pqvT n d s e) % n = n - pqvT n d s e := Nat.mod_eq_of_lt (by omega)
  unfold pqvExact pqvU
  rw [hm]
  rcases hw with h | h <;> omega

/-- **Line 492 never returns.** When `exact_test` holds, `T` has `D` bytes:
    `7 + 21 + (D - 28)`. -/
theorem pqv_len_of_exact {n d s D : ℕ} {e : Bool} (hD1 : 55 ≤ D) (hD2 : D ≤ 59)
    (hx : pqvExact n d s D e) : derSigLen pqvRX (pqvU n d s e) = D := by
  obtain ⟨h1, h2⟩ := hx
  unfold pqvA at h1
  unfold pqvL at h2
  rw [show 8 * (D - 28) - 9 = 8 * (D - 30) + 7 by omega] at h1
  rw [show 8 * (D - 28) - 1 = 8 * (D - 30) + 15 by omega] at h2
  have h0 : 0 < 2 ^ (8 * (D - 30) + 15) := by positivity
  unfold derSigLen
  rw [derIntLen_rx, derIntLen_eq h1 (by omega)]
  omega

/-- `RX·RINV = 1` modulo `n` (lines 13-17). -/
theorem pqv_rx_rinv : (pqvRX : ZMod curveOrder) * (pqvRINV : ZMod curveOrder) = 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  norm_num [pqvRX, pqvRINV, curveOrder]

/-- `key_of` refuses exactly `x = 0`: `x·RINV` is not zero when `x` is not. -/
theorem pqv_mul_rinv_ne_zero {x : ZMod curveOrder} (hx : x ≠ 0) :
    x * (pqvRINV : ZMod curveOrder) ≠ 0 := by
  intro h
  apply hx
  calc x = x * (pqvRINV : ZMod curveOrder) * pqvRX := by
        rw [mul_assoc, mul_comm (pqvRINV : ZMod curveOrder), pqv_rx_rinv, mul_one]
    _ = 0 := by rw [h, zero_mul]

/-- One position goes through exactly when it does not stop, once its coarse test has
    passed. -/
theorem pqvStep_iff {z0 z1 s D : ℕ} {e : Bool}
    (hco : pqvCoarse curveOrder (pqvD curveOrder z0 z1) s D e) :
    pqvStep curveOrder z0 z1 s D e ↔ ¬ keyStops curveOrder z0 z1 s e := by
  have hx := pqvExact_of_coarse (by norm_num [curveOrder]) hco
  have hl := pqv_len_of_exact hco.1 hco.2.1 hx
  unfold pqvStep keyStops
  constructor
  · rintro ⟨-, -, ⟨h1, -⟩, ⟨h2, -⟩⟩ (h | h)
    exacts [h1 h, h2 h]
  · intro h
    obtain ⟨h1, h2⟩ := not_or.mp h
    exact ⟨hx, hl, ⟨h1, pqv_mul_rinv_ne_zero h1⟩, ⟨h2, pqv_mul_rinv_ne_zero h2⟩⟩

/-- **`keyStops` is the whole stop.** When every position of the request has passed the
    coarse test (line 461; otherwise the KEY answers `PQV_E_UNDECIDED` and opens nothing), the
    loop of lines 488-496 goes through every position exactly when no position stops. -/
theorem pqv_loop_iff (h : ℕ) (z s D : ℕ → ℕ) (e : ℕ → Bool)
    (hco : ∀ i < h, pqvCoarse curveOrder (pqvD curveOrder (z (i + 1)) (z i)) (s i) (D i) (e i)) :
    (∀ i < h, pqvStep curveOrder (z (i + 1)) (z i) (s i) (D i) (e i)) ↔
      ¬ ∃ i < h, keyStops curveOrder (z (i + 1)) (z i) (s i) (e i) := by
  simp only [not_exists, not_and]
  exact forall₂_congr fun i hi => pqvStep_iff (hco i hi)

/-- `favStops` is the whole stop of the KEY's loop at the request whose witness is `g`, with
    the lengths `D` of the layout, once the coarse test has passed at every position. -/
theorem favStops_eq_false_iff {P W : Type} (h c : ℕ) (dig : W → ℕ → Fin (2 ^ 256))
    (sgn : P → W → ℕ → Bool) (p : P) (w : W) (g : Script.Stack) (D : ℕ → ℕ)
    (hco : ∀ i < h, pqvCoarse curveOrder (pqvD curveOrder (dig w (i + 1)) (dig w i))
      (unopen (g.getD (Script.grp c i + 2) Script.empty)) (D i) (sgn p w i)) :
    favStops curveOrder h c dig sgn p w g = false ↔
      ∀ i < h, pqvStep curveOrder (dig w (i + 1)) (dig w i)
        (unopen (g.getD (Script.grp c i + 2) Script.empty)) (D i) (sgn p w i) := by
  rw [pqv_loop_iff h (fun i => dig w i) _ D (sgn p w) hco]
  simp only [favStops, decide_eq_false_iff_not]

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The stop of the KEY's spend `favillaConPool`, at the public key of the vault. -/
noncomputable abbrev favillaStop {W : Type} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (h c : ℕ) (ht : 0 < h + c) (dig : W → ℕ → Fin (2 ^ 256))
    (sgn : FavPub I E → W → ℕ → Bool) (v : Vault E Bytes (I → Answer)) (w : W)
    (g : Script.Stack) : Bool :=
  favStops curveOrder h c dig sgn ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w g

/-- The KEY stops at a uniform challenge with probability at most `(h + 1)·2E·2·2^-256`: a
    stop puts one of the `h + 1` digests, modulo `n`, at one of the `2E` values `±s·k` of
    the vault's scalars `s`, since the opening of each position is that of a scalar. -/
theorem favillaStop_le {W : Type} [SampleableType W] (hE0 : 0 < E) (hE : E ≤ 110) (Lw : ℕ)
    [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I)
    (mnemonic : ProbComp Mn) (h c : ℕ) (hc : c ≤ h) (ht : 0 < h + c) (chk : Checks W)
    (lims : List ℕ) (ord : FavPub I E → W → Option (Fin h → Fin E))
    (gate : FavPub I E → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (dig : W → ℕ → Fin (2 ^ 256))
    (hdig : ∀ j ≤ h, ∀ z, Pr{let w ← $ᵗ W}[dig w j = z] ≤ (2 ^ 256)⁻¹)
    (sgn : FavPub I E → W → ℕ → Bool) (G : FavPoint Mn I E C → Answer)
    (v : Vault E Bytes (I → Answer)) :
    Pr{let w ← $ᵗ W}[(favillaConPool hE0 hE Lw cells ck mnemonic h c hc ht chk lims ord
      gate).abortsAt (favillaStop Lw cells ck mnemonic h c ht dig sgn) G v w] ≤
      ((h + 1 : ℕ) : ℝ≥0∞) * ((2 * E : ℕ) * (2 * (2 ^ 256)⁻¹)) := by
  classical
  have : NeZero curveOrder := ⟨by norm_num [curveOrder]⟩
  -- the values `±s·k` of the vault's scalars
  let B : Finset (ZMod curveOrder) := Finset.univ.image fun x : Bool × Fin E =>
    keyC curveOrder (unopen (v.key.1 x.2)) x.1
  have hB : B.card ≤ 2 * E := Finset.card_image_le.trans (by simp)
  calc
    _ ≤ Pr{let w ← $ᵗ W}[∃ j ∈ Finset.range (h + 1), ∃ z ∈ B,
          ((dig w j : ℕ) : ZMod curveOrder) = z] := by
      refine prEvent_mono _ _ _ fun w hw => ?_
      obtain ⟨g, hg, hab⟩ := hw
      obtain ⟨nsel, hsel, rfl⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨o, -, hn⟩ := Option.bind_eq_some_iff.mp hsel
      obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp hn
      simp only [favillaStop, favStops, decide_eq_true_eq] at hab
      obtain ⟨i, hi, hst⟩ := hab
      -- the opening of position `i` is the secret of its entry
      have hop : (segwitFill hE0 h c gate ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w
          (segwitSel hE0 h c (List.ofFn o) r.1)
          fun j => (favillaBase Lw cells ck mnemonic (h + c) ht).sign G v j
            (segwitSel hE0 h c (List.ofFn o) r.1 j)).getD (Script.grp c i + 2) Script.empty =
          v.key.1 ((List.ofFn o).getD i ⟨0, hE0⟩) := by
        rw [segwitFill, segwitItems_getD _ _ _ hi (by split <;> omega)]
        simp only [segwitOps, show i < h + c by omega, ↓reduceDIte, segwitSel, hi, ↓reduceIte]
        rfl
      rw [hop] at hst
      generalize sgn ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w i = e at hst
      rcases hst with hA | hB'
      · exact ⟨i, Finset.mem_range.mpr (by omega), _,
          Finset.mem_image.mpr ⟨(e, (List.ofFn o).getD i ⟨0, hE0⟩), Finset.mem_univ _,
            rfl⟩, (sub_eq_zero.mp hA).symm⟩
      · refine ⟨i + 1, Finset.mem_range.mpr (by omega), _,
          Finset.mem_image.mpr ⟨(!e, (List.ofFn o).getD i ⟨0, hE0⟩),
            Finset.mem_univ _, rfl⟩, ?_⟩
        rw [← sub_eq_zero.mp hB']
        cases e <;> simp [keyC]
    _ ≤ ((h + 1 : ℕ) : ℝ≥0∞) * ((2 * E : ℕ) * (2 * (2 ^ 256)⁻¹)) := by
      have h1 := prEvent_exists_finset_le_card_mul (Finset.range (h + 1)) ($ᵗ W)
        (fun j w => ∃ z ∈ B, ((dig w j : ℕ) : ZMod curveOrder) = z)
        (ε := (2 * E : ℕ) * (2 * (2 ^ 256)⁻¹)) fun j hj => by
          refine (prEvent_exists_finset_le_card_mul B ($ᵗ W)
            (fun z w => ((dig w j : ℕ) : ZMod curveOrder) = z) fun z _ =>
              prEvent_digest_mod_le (by norm_num [curveOrder]) (fun w => dig w j)
                (hdig j (by simpa [Nat.lt_succ_iff] using hj)) z).trans ?_
          gcongr
      simpa using h1

/-- **The Favilla KEY as built in flight, with its stop**, given that it returns the vault:
    `favilla_key_lock_in_flight_keys` for the signer that stops when a gate key would be the
    point at infinity (`favillaStop`, `pqv.c` lines 433, 495-496; the whole stop of its loop,
    `favStops_eq_false_iff`), the stop visible to the adversary and counted as a loss, for the
    phone's signs `sgn` and the digests `dig` of each transaction uniform on 256 bits (`hdig`,
    the paper's random-oracle model of the BIP 143 digests). The stop adds
    `T·((h + 1)·2·79·2·2^-256 + Qc/|R|)·(1 + 2^-81)`. -/
theorem favilla_key_lock_in_flight_stop {W M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType W] [SampleableType R]
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (lims : List ℕ) (hlims : lims.length = h)
    (ord : FavPub I 79 → W → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → W → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → W → ℕ → Bool)
    (dig : W → ℕ → Fin (2 ^ 256))
    (hdig : ∀ j ≤ h, ∀ z, Pr{let w ← $ᵗ W}[dig w j = z] ≤ (2 ^ 256)⁻¹) (α : ℝ≥0∞)
    (hα : (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc
      ht chk lims ord gate).ForgerBound α)
    (T Qc Qh : ℕ)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R W
      Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht chk
          lims ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht dig sgn) Vault.made T
          (favillaFlight chk lims c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
        T * (((h + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹)) +
          (Qc : ℝ≥0∞) / Fintype.card R) * (1 + (2 ^ 81)⁻¹) := by
  have hmade := favilla_key_made_key cells ck mnemonic (t := h + c) (fun _ _ _ => true)
    (fun _ => true) ht
  have hj := (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c
    hc ht chk lims ord gate).flightAdvantageJointAbort_le
    (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht dig sgn) Vault.made T
    (favillaFlight chk lims c) adv _
    (fun G v => favillaStop_le (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c
      hc ht chk lims ord gate dig hdig sgn G v) Qc fun p a ha => (hadv p a ha).1
  have hk := favilla_key_lock_in_flight_keys cells ck mnemonic κ hκ h c hh hc hn ht chk henv
    lims hlims ord gate α hα T Qc Qh (fun p => Script.AbortTree.toTree <$> adv p)
    fun p a ha => by
      simp only [support_map, Set.mem_image] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact ⟨Script.AbortTree.toTree_within (hadv p a' ha').1,
        Script.AbortTree.toTree_hashWithin (hadv p a' ha').2⟩
  refine (ENNReal.div_le_div_right hj _).trans ?_
  rw [ENNReal.add_div]
  refine add_le_add hk ?_
  rw [div_eq_mul_inv]
  gcongr
  exact (ENNReal.inv_le_inv.mpr hmade).trans inv_one_sub_key

/-- The term of the stop for the KEY as built (`h ≤ 79` positions) and at most `2^64` rounds:
    below `2^-177`, plus `2·Qc·T/|R|`. -/
theorem favilla_stop_num {R : Type} [Fintype R] (h T Qc : ℕ) (hh : h ≤ 79) (hT : T ≤ 2 ^ 64) :
    (T : ℝ≥0∞) * (((h + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹)) +
        (Qc : ℝ≥0∞) / Fintype.card R) * (1 + (2 ^ 81)⁻¹) ≤
      (2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R := by
  rw [mul_add (T : ℝ≥0∞), add_mul]
  gcongr
  · calc
      _ ≤ ((2 ^ 64 : ℕ) : ℝ≥0∞) * (((79 + 1 : ℕ) : ℝ≥0∞) * ((2 * 79 : ℕ) * (2 * (2 ^ 256)⁻¹))) *
          (1 + (2 ^ 81)⁻¹) := by
        gcongr
      _ ≤ _ := by toReal_le
  · calc
      _ ≤ (T : ℝ≥0∞) * ((Qc : ℝ≥0∞) / Fintype.card R) * 2 := by
        gcongr
        calc 1 + (2 ^ 81 : ℝ≥0∞)⁻¹ ≤ 1 + 1 := by
              gcongr
              exact ENNReal.inv_le_one.mpr (one_le_pow₀ one_le_two)
          _ = 2 := one_add_one_eq_two
      _ = _ := by
        rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- `favilla_key_lock_in_flight_stop` at most `2^64` rounds: the stop adds less than
    `2^-177 + 2·Qc·T/|R|`. -/
theorem favilla_key_lock_in_flight_stop_num {W M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R]
    (cells : (I → Answer) → Fin 79 → Fin 79) (ck : Fin (65 + 1) → I) (mnemonic : ProbComp Mn)
    (κ : ℝ≥0∞) (hκ : ∀ m₀, Pr{let m ← mnemonic}[m = m₀] ≤ κ) (h c : ℕ) (hh : 0 < h)
    (hc : c ≤ h) (hn : h + c ≤ 79) (ht : 0 < h + c) (chk : Checks W)
    (henv : ∀ w, Script.KeyLen (chk.sigOk w)) (lims : List ℕ) (hlims : lims.length = h)
    (ord : FavPub I 79 → W → Option (Fin h → Fin 79))
    (gate : FavPub I 79 → W → (Fin (h + c) → Sel 79) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (sgn : FavPub I 79 → W → ℕ → Bool)
    (dig : W → ℕ → Fin (2 ^ 256))
    (hdig : ∀ j ≤ h, ∀ z, Pr{let w ← $ᵗ W}[dig w j = z] ≤ (2 ^ 256)⁻¹) (α : ℝ≥0∞)
    (hα : (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc
      ht chk lims ord gate).ForgerBound α)
    (T Qc Qh : ℕ) (hT : T ≤ 2 ^ 64)
    (adv : FavPub I 79 → ProbComp (Script.AbortTree (FavPoint Mn I 79 65) Answer M R W
      Script.Stack))
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc ∧ a.HashWithin Qh) :
    (favillaConPool (by norm_num) (by norm_num) (2 ^ 247 - 1) cells ck mnemonic h c hc ht chk
          lims ord gate).flightAdvantageJointAbort
          (favillaStop (2 ^ 247 - 1) cells ck mnemonic h c ht dig sgn) Vault.made T
          (favillaFlight chk lims c) adv /
        madeProb (favillaKey (2 ^ 247 - 1) cells ck mnemonic (t := h + c) (fun _ _ _ => true)
          (fun _ => true) ht) ≤
      2 * (((Qh : ℝ≥0∞) * (κ + (2 ^ 255)⁻¹) + ((Qh + 1 : ℕ) : ℝ≥0∞) * (2 ^ 152)⁻¹) *
          (1 + (2 ^ 81)⁻¹)) +
        (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
        ((2 ^ 177)⁻¹ + 2 * ((Qc * T : ℕ) : ℝ≥0∞) / Fintype.card R) :=
  (favilla_key_lock_in_flight_stop cells ck mnemonic κ hκ h c hh hc hn ht chk henv lims hlims
    ord gate sgn dig hdig α hα T Qc Qh adv hadv).trans
    (add_le_add le_rfl (favilla_stop_num h T Qc (by omega) hT))

end key
end Introspection.PQSB
