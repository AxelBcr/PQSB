import Introspection.Script.Step2
import Introspection.Josh.SaltedSteps

/-! Step 2 of Theorem 2 for a salted signer (`Josh/Salted.lean`): a new base signature.

    In the ideal game of `idealAll` the adversary can read the challenges of the failed rounds at
    their labels, so the reduction `B₁'` has to produce them. When whether a round passes is a
    function of the public key and the challenge (`PublicPass`), `B₁'` draws the challenges
    itself, gives the simulator's output to the first round that passes (`firstPass`,
    `simRounds`), and keeps the challenges of the rounds before it. `rounds_dominated_pass` shows,
    by induction on the number of rounds, that this costs the factor `Γ` of `Simulatable`, plus the
    run in which every round fails, which `B₂'` plays (`step2_all`). -/

namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G Sig J : Type} {t T : Nat}

/-- The first round whose challenge passes `ok`, if any. -/
def firstPass (ok : W → Bool) : {n : Nat} → (Fin n → W) → Option (Fin n)
  | 0, _ => none
  | _ + 1, ws => if ok (ws 0) then some 0 else (firstPass ok (Fin.tail ws)).map Fin.succ

theorem firstPass_cons (ok : W → Bool) {n : Nat} (x : W) (w : Fin n → W) :
    firstPass ok (Fin.cons x w : Fin (n + 1) → W) =
      if ok x then some 0 else (firstPass ok w).map Fin.succ := by
  simp [firstPass]

/-- The outcome of the rounds and their challenges in `B₁'`, for the simulator's payload and
    challenge `o`: the first round that passes `ok` gets `o`, and without such a round there is
    no outcome. -/
def simRounds (ok : W → Bool) {n : Nat} (ρs : Fin n → R) (ws : Fin n → W) (o : G × W) :
    Option (R × G × W) × (Fin n → W) :=
  match firstPass ok ws with
  | some j => (some (ρs j, o.1, o.2), Function.update ws j o.2)
  | none => (none, ws)

namespace Construction
variable (c : Construction X V K P N S t W G)

/-! ### Step 2: a new base signature, with the failed rounds' challenges -/

/-- The first successful round among `n` rounds at uniform challenges, with the challenges
    themselves, is dominated by the simulator when the rounds that pass are known from the
    challenges (`ok`). An event `E` of the outcome and the challenges is at most `Γ` times as
    likely as when the first passing round gets the simulator's output, plus its probability on
    the run in which every round fails. -/
theorem rounds_dominated_pass [SampleableType W] (sim : Simulator X V P N S t G W) (Γ : ℝ≥0∞)
    (hΓ : c.Simulatable sim Γ) (H : X → V) (k : K) (ok : W → Bool)
    (hok : ∀ w, (c.search H k w).isSome = ok w) :
    ∀ {n : Nat} (ρs : Fin n → R) (E : Option (R × G × W) → (Fin n → W) → Prop),
    Pr{let ws ← $ᵗ (Fin n → W)}[E (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ws] ≤
      Γ * Pr{let s ← sim (c.base.pk k); let ws ← $ᵗ (Fin n → W)}[
        ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok ws,
          E (some (ρs j, o.1, o.2)) (Function.update ws j o.2)] +
      Pr{let ws ← $ᵗ (Fin n → W)}[E none ws] := by
  intro n
  induction n with
  | zero =>
    intro ρs E
    have e (ws : Fin 0 → W) : c.rounds H k (List.ofFn fun j => (ρs j, ws j)) = none := by
      simp [rounds]
    simp only [e]
    exact le_add_self
  | succ n ih =>
    intro ρs E
    calc
      Pr{let ws ← $ᵗ (Fin (n + 1) → W)}[E (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ws]
          = Pr{let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[
              E (c.rounds H k (List.ofFn fun j => (ρs j, (Fin.cons x w : Fin (n + 1) → W) j)))
                (Fin.cons x w)] :=
        prEvent_uniformSample_finCons
          fun ws => E (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ws
      _ ≤ Pr{let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[
            (∃ g, c.search H k x = some g ∧ E (some (ρs 0, g, x)) (Fin.cons x w)) ∨
            (ok x = false ∧
              E (c.rounds H k (List.ofFn fun j => (ρs j.succ, w j))) (Fin.cons x w))] := by
        refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun w h => ?_
        rw [List.ofFn_succ] at h
        simp only [Fin.cons_zero, Fin.cons_succ] at h
        cases hs : c.search H k x with
        | none =>
          simp only [rounds, hs] at h
          refine Or.inr ⟨?_, h⟩
          have hx := hok x
          rw [hs] at hx
          simpa using hx.symm
        | some g =>
          simp only [rounds, hs] at h
          exact Or.inl ⟨g, rfl, h⟩
      _ ≤ Pr{let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[
            ∃ g, c.search H k x = some g ∧ E (some (ρs 0, g, x)) (Fin.cons x w)] +
          Pr{let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[
            ok x = false ∧
              E (c.rounds H k (List.ofFn fun j => (ρs j.succ, w j))) (Fin.cons x w)] := by
        have h := prEvent_or_le
          (do let x ← $ᵗ W; let w ← $ᵗ (Fin n → W); pure (x, w) : ProbComp _)
          (fun z => ∃ g, c.search H k z.1 = some g ∧ E (some (ρs 0, g, z.1)) (Fin.cons z.1 z.2))
          (fun z => ok z.1 = false ∧
            E (c.rounds H k (List.ofFn fun j => (ρs j.succ, z.2 j))) (Fin.cons z.1 z.2))
        simpa only [prEvent_norm] using h
      _ ≤ Γ * Pr{let x ← $ᵗ W}[ok x = true] *
            Pr{let w ← $ᵗ (Fin n → W); let s ← sim (c.base.pk k)}[
              ∃ o ∈ c.simOut H k s, E (some (ρs 0, o.1, o.2)) (Fin.cons o.2 w)] +
          (Γ * Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
              ok x = false ∧ ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok w,
                E (some (ρs j.succ, o.1, o.2)) (Fin.cons x (Function.update w j o.2))] +
            Pr{let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[ok x = false ∧ E none (Fin.cons x w)] +
            0) := by
        refine add_le_add ?_ ?_
        · rw [pr_swap ($ᵗ W) ($ᵗ (Fin n → W))]
          refine prEvent_bind_le_const_mul _ _ _ _ fun w _ => ?_
          have hd := hΓ.dominates H k {o | E (some (ρs 0, o.1, o.2)) (Fin.cons o.2 w)}
          simp only [hok, Set.mem_ofPred_eq] at hd
          exact hd
        · refine prEvent_bind_le_combo _ _ _ _ _ _ fun x _ => ?_
          cases hx : ok x
          · simp only [true_and, add_zero]
            exact ih (fun j => ρs j.succ) fun r w => E r (Fin.cons x w)
          · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w h => ?_) zero_le
            simp at h
      _ = Γ * (Pr{let x ← $ᵗ W}[ok x = true] *
              Pr{let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
                ∃ o ∈ c.simOut H k s, E (some (ρs 0, o.1, o.2)) (Fin.cons o.2 w)] +
            Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
              ok x = false ∧ ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok w,
                E (some (ρs j.succ, o.1, o.2)) (Fin.cons x (Function.update w j o.2))]) +
          Pr{let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[ok x = false ∧ E none (Fin.cons x w)] := by
        rw [pr_swap ($ᵗ (Fin n → W)) (sim (c.base.pk k))]
        ring
      _ ≤ Γ * Pr{let s ← sim (c.base.pk k); let ws ← $ᵗ (Fin (n + 1) → W)}[
            ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok ws,
              E (some (ρs j, o.1, o.2)) (Function.update ws j o.2)] +
          Pr{let ws ← $ᵗ (Fin (n + 1) → W)}[E none ws] := by
        gcongr
        · calc
            _ = Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
                  ok x = true ∧ ∃ o ∈ c.simOut H k s, E (some (ρs 0, o.1, o.2)) (Fin.cons o.2 w)] +
                Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
                  ok x = false ∧ ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok w,
                    E (some (ρs j.succ, o.1, o.2)) (Fin.cons x (Function.update w j o.2))] := by
              congr 1
              have h := prEvent_bind_bind_and ($ᵗ W)
                (do let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W); pure (s, w))
                (fun x => ok x = true)
                (fun z => ∃ o ∈ c.simOut H k z.1, E (some (ρs 0, o.1, o.2)) (Fin.cons o.2 z.2))
              simpa only [prEvent_norm] using h.symm
            _ ≤ Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
                  (∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok (Fin.cons x w : Fin (n + 1) → W),
                    E (some (ρs j, o.1, o.2)) (Function.update (Fin.cons x w) j o.2)) ∧
                  ok x = true] +
                Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
                  (∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok (Fin.cons x w : Fin (n + 1) → W),
                    E (some (ρs j, o.1, o.2)) (Function.update (Fin.cons x w) j o.2)) ∧
                  ¬ ok x = true] := by
              refine add_le_add ?_ ?_
              · refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_bind_mono' _ _ _ fun s _ =>
                  prEvent_mono _ _ _ fun w h => ?_
                obtain ⟨hx, o, ho, hE⟩ := h
                refine ⟨⟨o, ho, 0, by simp [firstPass_cons, hx], ?_⟩, hx⟩
                rw [Fin.update_cons_zero]
                exact hE
              · refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_bind_mono' _ _ _ fun s _ =>
                  prEvent_mono _ _ _ fun w h => ?_
                obtain ⟨hx, o, ho, j, hj, hE⟩ := h
                have hj' : firstPass ok w = some j := hj
                refine ⟨⟨o, ho, j.succ, by simp [firstPass_cons, hx, hj'], ?_⟩, by simp [hx]⟩
                rw [← Fin.cons_update]
                exact hE
            _ = Pr{let x ← $ᵗ W; let s ← sim (c.base.pk k); let w ← $ᵗ (Fin n → W)}[
                  ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok (Fin.cons x w : Fin (n + 1) → W),
                    E (some (ρs j, o.1, o.2)) (Function.update (Fin.cons x w) j o.2)] := by
              have h := prEvent_eq_prEvent_and_add_prEvent_and_not
                (do
                  let x ← $ᵗ W
                  let s ← sim (c.base.pk k)
                  let w ← $ᵗ (Fin n → W)
                  pure (x, s, w) : ProbComp _)
                (fun z => ∃ o ∈ c.simOut H k z.2.1,
                  ∃ j ∈ firstPass ok (Fin.cons z.1 z.2.2 : Fin (n + 1) → W),
                    E (some (ρs j, o.1, o.2)) (Function.update (Fin.cons z.1 z.2.2) j o.2))
                (fun z => ok z.1 = true)
              simpa only [prEvent_norm] using h.symm
            _ = Pr{let s ← sim (c.base.pk k); let x ← $ᵗ W; let w ← $ᵗ (Fin n → W)}[
                  ∃ o ∈ c.simOut H k s, ∃ j ∈ firstPass ok (Fin.cons x w : Fin (n + 1) → W),
                    E (some (ρs j, o.1, o.2)) (Function.update (Fin.cons x w) j o.2)] :=
              pr_swap_first ($ᵗ W) (sim (c.base.pk k)) ($ᵗ (Fin n → W)) _
            _ = _ := by
              refine Eq.symm (prEvent_bind_congr' _ _ _ fun s => ?_)
              exact prEvent_uniformSample_finCons fun ws => ∃ o ∈ c.simOut H k s,
                ∃ j ∈ firstPass ok ws, E (some (ρs j, o.1, o.2)) (Function.update ws j o.2)
        · rw [prEvent_uniformSample_finCons (E none)]
          exact prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun w h => h.2

/-- The tree of `B₁'`. It runs the adversary `a` with the table `chal`. It answers the signing
    request for `m` by running the simulator `s` with its requests to the base signing oracle:
    the first round whose challenge `ws j` passes `ok` gets the simulated payload and challenge,
    the earlier rounds keep their challenges, and the table holds each round's challenge at its
    label `(m, ρs j)`. It outputs the base signature of the forgery. -/
noncomputable def simTreeAll (ok : W → Bool) (chal : M × R → W) (ρs : Fin T → R)
    (ws : Fin T → W) (s : SimTree X V N S t (G × W)) (a : Tree X V M R W G) :
    Malleable.Tree X V N S t :=
  a.toBase chal fun
    | .output m ρ' g => c.outTree (m, ρ', g)
    | .request m next => s.toBase fun o =>
        (next (pub (simRounds ok ρs ws o).1)).toBase
          (patchAll chal m ρs (simRounds ok ρs ws o).2) c.outTree

/-- The tree of `B₂'`. It runs the adversary `a` with the table `chal`, answers the signing request
    with `none`, holds each round's challenge `ws j` at its label, makes no request to the base
    signing oracle, and outputs the base signature of the forgery. -/
noncomputable def botTreeAll (chal : M × R → W) (ρs : Fin T → R) (ws : Fin T → W)
    (a : Tree X V M R W G) : Malleable.Tree X V N S t :=
  a.toBase chal fun
    | .output m ρ' g => c.outTree (m, ρ', g)
    | .request m next => (next none).toBase (patchAll chal m ρs ws) c.outTree

/-- `B₁'` wins the base game when the simulated reply at the first passing round leads to
    `Bad_H`. -/
theorem wins_simTreeAll (H : X → V) (k : K) (ok : W → Bool) (chal : M × R → W)
    (ρs : Fin T → R) (ws : Fin T → W) (s : SimTree X V N S t (G × W)) (a : Tree X V M R W G)
    (g : G) (w : W) (j : Fin T) (hs : s.run c.base H k Requests.empty = some ((g, w), c.full g))
    (hj : firstPass ok ws = some j)
    (h : c.badHAll H chal k a ρs (some (ρs j, g, w)) (Function.update ws j w)) :
    Malleable.wins c.base H k (c.simTreeAll ok chal ρs ws s a) := by
  unfold badHAll at h
  unfold Malleable.wins simTreeAll
  rw [Strategy.run_toBase]
  cases hp : a.run H chal with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [c.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp, pub, released, Option.map_some] at h
    simp only [SimTree.run_toBase, hs, Option.bind_some, Strategy.run_toBase, simRounds, hj,
      pub, Option.map_some]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

/-- `B₂'` wins the base game when the reply `none` leads to `Bad_H`. -/
theorem wins_botTreeAll (H : X → V) (k : K) (chal : M × R → W) (ρs : Fin T → R)
    (ws : Fin T → W) (a : Tree X V M R W G) (h : c.badHAll H chal k a ρs none ws) :
    Malleable.wins c.base H k (c.botTreeAll chal ρs ws a) := by
  unfold badHAll at h
  unfold Malleable.wins botTreeAll
  rw [Strategy.run_toBase]
  cases hp : a.run H chal with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [c.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp, pub, released, Option.map_none] at h
    simp only [Strategy.run_toBase]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

/-- Step 2 with every round's label patched. For a fixed table `chal` and nonces `ρs`, the
    probability of `Bad_H` over the fresh challenges is at most `Γ` times the probability that
    the tree of `B₁'` wins the base game, plus the probability that the tree of `B₂'` wins it. -/
theorem step2_all [SampleableType W] (sim : Simulator X V P N S t G W) (Γ : ℝ≥0∞)
    (hΓ : c.Simulatable sim Γ) (H : X → V) (k : K) (ok : W → Bool)
    (hok : ∀ w, (c.search H k w).isSome = ok w) (a : Tree X V M R W G) (chal : M × R → W)
    (ρs : Fin T → R) :
    Pr{let ws ← $ᵗ (Fin T → W)}[
      c.badHAll H chal k a ρs (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ws] ≤
      Γ * Pr{let s ← sim (c.base.pk k); let ws ← $ᵗ (Fin T → W)}[
        Malleable.wins c.base H k (c.simTreeAll ok chal ρs ws s a)] +
      Pr{let ws ← $ᵗ (Fin T → W)}[Malleable.wins c.base H k (c.botTreeAll chal ρs ws a)] := by
  refine (c.rounds_dominated_pass sim Γ hΓ H k ok hok ρs (c.badHAll H chal k a ρs)).trans ?_
  gcongr
  · refine prEvent_bind_mono' _ _ _ fun s hs => prEvent_mono _ _ _ fun ws h => ?_
    obtain ⟨g, w, hrun⟩ := hΓ.requests H k s hs
    obtain ⟨o, ho, j, hj, hE⟩ := h
    simp only [simOut, hrun, Option.map_some, Option.mem_def, Option.some.injEq] at ho
    subst ho
    exact c.wins_simTreeAll H k ok chal ρs ws s a g w j hrun hj hE
  · exact prEvent_mono _ _ _ fun ws h => c.wins_botTreeAll H k chal ρs ws a h

end Construction
end Introspection.Script
