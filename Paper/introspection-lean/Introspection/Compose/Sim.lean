import Introspection.Compose.Basic

/-! A search that decides from public data is `1`-simulatable.

    `simulatable_publicSearch`: let the search of `c` be `publicSearch c.base sel fill`: it
    picks the selection `sel p w` from the public key `p` and the challenge `w` alone and fills
    the payload with `fill p w n s` from the honest components `s` of the selection `n`, which
    `baseOf` reads back when `sel` returned `n`. Let every request be allowed, and let `g0`
    be payloads that `baseOf` reads back at one selection `n0`. Then a simulator that makes no
    query to `H` simulates the search with loss `Γ = 1`: draw `w` uniformly among the
    challenges at which `sel p` succeeds, request the components of `n = sel p w` one by one,
    and output `(fill p w n s, w)`. Its output has the law of a successful round, so
    `dominates` holds with equality; when no challenge succeeds, the left side of `dominates`
    is `0` and the simulator requests the components of `n0` and outputs `g0`.

    The Favilla KEY is the instance: its phone searches with the coarse values of the scalars
    (`pqv.c`, `pqv_spend`: "every position must pass on the coarse values alone"), which are
    in the leak that the public key of `favillaBase` carries, and the KEY opens the selection.

    Proof plan. `W` is finite (`SampleableType.finite`); take `Fintype.ofFinite W` and sample
    the subtype `{w // (sel p w).isSome}` with `SampleableType.subtype` when it is nonempty,
    `$ᵗ W` otherwise. The tree `SimTree.requestAll`: `request (idx 0) (n (idx 0))`, then the
    rest of `idx`, then `.done` (with `idx = id`). `requests` (`run_requestAll`): by induction
    on the number of components, every request is new and allowed, and the answered requests
    end as `c.full (fill p w n s)` (`hfill`) or `c.full (g0 s)` (`hg0`). `dominates`
    (`prEvent_uniformSample_cond`): both sides count over `W`; `Pr[w ∈ S] · Pr[w' ∈ S ∩ E' |
    w' uniform on S] = Pr[w ∈ S ∩ E']`.

    The trees that request a list of components in order and keep the answers
    (`SimTree.requestList`, `lookupSel`) have the same lemmas: `requestList_within`,
    `run_requestList` (induction on the list, as `run_requestAll`), `lookupSel_eq`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S W G α : Type} {t : ℕ}

namespace SimTree

/-- Request the components `idx 0, ..., idx (m - 1)` with the selections `n`, one by one, then
    output `f` of the answers. -/
def requestAll (n : Fin t → N) : (m : ℕ) → (Fin m → Fin t) → ((Fin m → S) → α) →
    SimTree X V N S t α
  | 0, _, f => .done (f Fin.elim0)
  | m + 1, idx, f => .request (idx 0) (n (idx 0)) fun s =>
      requestAll n m (fun j => idx j.succ) fun r => f (Fin.cons s r)

theorem requestAll_within (n : Fin t → N) :
    ∀ (m : ℕ) (idx : Fin m → Fin t) (f : (Fin m → S) → α),
      (requestAll (X := X) (V := V) n m idx f).Within 0
  | 0, _, _ => .done _ _
  | m + 1, _, _ => .request _ _ _ _ fun _ => requestAll_within n m _ _

/-- When every request is allowed and the components `idx` are new, `requestAll` outputs `f` of
    the honest components and answers exactly these requests. -/
theorem run_requestAll (sch : Scheme X V K P N S t) (H : X → V) (k : K)
    (hallowed : ∀ τ i n, sch.allowed τ i n = true) (n : Fin t → N) :
    ∀ (m : ℕ) (idx : Fin m → Fin t) (f : (Fin m → S) → α) (τ : Requests N S t),
      Function.Injective idx → (∀ j, τ (idx j) = none) →
      ∃ τ', (requestAll (X := X) (V := V) n m idx f).run sch H k τ =
          some (f fun j => sch.sign H k (idx j) (n (idx j)), τ') ∧
        (∀ j, τ' (idx j) = some (n (idx j), sch.sign H k (idx j) (n (idx j)))) ∧
        ∀ i, i ∉ Set.range idx → τ' i = τ i
  | 0, idx, f, τ, _, _ =>
    ⟨τ, by rw [requestAll, run]; congr; funext j; exact j.elim0, fun j => j.elim0,
      fun _ _ => rfl⟩
  | m + 1, idx, f, τ, hinj, hτ => by
    have hne : ∀ j : Fin m, idx j.succ ≠ idx 0 := fun j h => Fin.succ_ne_zero j (hinj h)
    obtain ⟨τ', hrun, hdone, hrest⟩ := run_requestAll sch H k hallowed n m (fun j => idx j.succ)
      (fun r => f (Fin.cons (sch.sign H k (idx 0) (n (idx 0))) r))
      (Function.update τ (idx 0) (some (n (idx 0), sch.sign H k (idx 0) (n (idx 0)))))
      (hinj.comp (Fin.succ_injective _)) fun j => by
        rw [Function.update_of_ne (hne j)]; exact hτ j.succ
    have h0 : τ' (idx 0) = some (n (idx 0), sch.sign H k (idx 0) (n (idx 0))) := by
      rw [hrest _ (by rintro ⟨j, hj⟩; exact hne j hj), Function.update_self]
    refine ⟨τ', ?_, fun j => ?_, fun i hi => ?_⟩
    · simp only [requestAll, run, hτ 0, Option.isNone_none, hallowed, Bool.and_self,
        ↓reduceIte]
      rw [hrun]
      congr
      exact Fin.cons_self_tail fun j => sch.sign H k (idx j) (n (idx j))
    · induction j using Fin.cases with
      | zero => exact h0
      | succ j => exact hdone j
    · rw [hrest i (by rintro ⟨j, hj⟩; exact hi ⟨j.succ, hj⟩),
        Function.update_of_ne fun h => hi ⟨0, h.symm⟩]

/-- Request, in order, the components `cs` with the selections `n`, appending the pairs
    (selection, answer) to `acc`, then continue with `f` of the pairs. -/
def requestList (n : Fin t → N) :
    List (Fin t) → List (N × S) → (List (N × S) → SimTree X V N S t α) → SimTree X V N S t α
  | [], acc, f => f acc
  | c :: cs, acc, f => .request c (n c) fun s => requestList n cs (acc ++ [(n c, s)]) f

/-- `requestList` makes no query to `H`, whatever it does next. -/
theorem requestList_within (n : Fin t → N) (q : ℕ) :
    ∀ (cs : List (Fin t)) (acc : List (N × S)) (f : List (N × S) → SimTree X V N S t α),
      (∀ acc', (f acc').Within q) → (requestList n cs acc f).Within q
  | [], acc, _, hf => hf acc
  | _ :: cs, _, f, hf => .request _ _ _ _ fun _ => requestList_within n q cs _ f hf

/-- When every request is allowed and the components `cs` are new, `requestList` appends the
    honest answers to `acc`, continues with `f` of them, and has answered these components. -/
theorem run_requestList (sch : Scheme X V K P N S t) (H : X → V) (k : K)
    (hallowed : ∀ τ i n, sch.allowed τ i n = true) (n : Fin t → N) :
    ∀ (cs : List (Fin t)) (acc : List (N × S)) (f : List (N × S) → SimTree X V N S t α)
      (τ : Requests N S t), cs.Nodup → (∀ c ∈ cs, τ c = none) →
      (requestList n cs acc f).run sch H k τ =
        (f (acc ++ cs.map fun c => (n c, sch.sign H k c (n c)))).run sch H k
          fun i => if i ∈ cs then some (n i, sch.sign H k i (n i)) else τ i
  | [], acc, f, τ, _, _ => by simp [requestList]
  | c :: cs, acc, f, τ, hnd, hτ => by
    have hc : c ∉ cs := (List.nodup_cons.mp hnd).1
    have ih := run_requestList sch H k hallowed n cs (acc ++ [(n c, sch.sign H k c (n c))]) f
      (Function.update τ c (some (n c, sch.sign H k c (n c)))) (List.nodup_cons.mp hnd).2
      fun c' hc' => by
        have hne : c' ≠ c := fun h => hc (h ▸ hc')
        rw [Function.update_of_ne hne]
        exact hτ c' (List.mem_cons_of_mem _ hc')
    simp only [requestList, run, hτ c List.mem_cons_self, Option.isNone_none, hallowed,
      Bool.and_self, ↓reduceIte]
    rw [ih]
    refine congrArg₂ (fun a F => (f a).run sch H k F) (by simp) (funext fun i => ?_)
    by_cases hic : i = c
    · subst hic
      simp [hc]
    · simp [hic]

end SimTree

/-- The answer collected for the selection `x`, `d` if there is none. -/
def lookupSel [DecidableEq N] (acc : List (N × S)) (x : N) (d : S) : S :=
  ((acc.find? fun p => decide (p.1 = x)).map Prod.snd).getD d

/-- The answer found for `x` is `s` when `x` was answered and every answer to `x` is `s`. -/
theorem lookupSel_eq [DecidableEq N] (acc : List (N × S)) (x : N) (d s : S)
    (hs : ∀ q ∈ acc, q.1 = x → q.2 = s) (hx : x ∈ acc.map Prod.fst) :
    lookupSel acc x d = s := by
  obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hx
  obtain ⟨r, hr⟩ : ∃ r, acc.find? (fun p => decide (p.1 = x)) = some r := by
    cases h : acc.find? (fun p => decide (p.1 = x)) with
    | some r => exact ⟨r, rfl⟩
    | none =>
      have := List.find?_eq_none.mp h q hq
      simp [hqx] at this
  have hmem := List.mem_of_find?_eq_some hr
  have hdec := List.find?_some hr
  simp only [lookupSel, hr, Option.map_some, Option.getD_some]
  exact hs r hmem (of_decide_eq_true hdec)

/-- A uniform sample conditioned on `A`: when `F` implies `A`, the probability of `F` is the
    probability of `A` times the probability of `F` for a uniform sample of `A`. -/
theorem prEvent_uniformSample_cond [SampleableType W] (A F : W → Prop) (hFA : ∀ w, F w → A w)
    {_ : SampleableType {w // A w}} :
    Pr{let w ← $ᵗ W}[F w] = Pr{let w ← $ᵗ W}[A w] * Pr{let x ← $ᵗ {w // A w}}[F x.1] := by
  classical
  let : Fintype W := Fintype.ofFinite W
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun x : {w // A w} => F x.1).card =
      (Finset.univ.filter F).card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa using hx)
      (fun _ _ _ _ => Subtype.ext) fun w hw =>
        ⟨⟨w, hFA w (by simpa using hw)⟩, by simpa using hw, rfl⟩
  have ha0 : ((Finset.univ.filter A).card : ℝ≥0∞) ≠ 0 := by
    obtain ⟨⟨w, hw⟩⟩ := (inferInstance : Nonempty {w // A w})
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨w, by simpa using hw⟩)
  rw [hcard]
  calc
    ((Finset.univ.filter F).card : ℝ≥0∞) / Fintype.card W =
        (Finset.univ.filter F).card / Fintype.card W *
          ((Finset.univ.filter A).card * ((Finset.univ.filter A).card : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv_cancel ha0 (ENNReal.natCast_ne_top _), mul_one]
    _ = _ := by simp only [div_eq_mul_inv]; ring

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- A search that picks its selection from the public key and the challenge is
    `1`-simulatable by a simulator without queries to `H`. -/
theorem simulatable_publicSearch [SampleableType W] (sel : P → W → Option (Fin t → N))
    (fill : P → W → (Fin t → N) → (Fin t → S) → G)
    (hsearch : c.search = publicSearch c.base sel fill)
    (hfill : ∀ p w n s, sel p w = some n → c.baseOf (fill p w n s) = (n, s))
    (hallowed : ∀ τ i n, c.base.allowed τ i n = true) (n0 : Fin t → N) (g0 : (Fin t → S) → G)
    (hg0 : ∀ s, c.baseOf (g0 s) = (n0, s)) :
    ∃ sim : Simulator X V P N S t G W, c.Simulatable sim 1 ∧
      ∀ p, ∀ s ∈ support (sim p), s.Within 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  -- the payload for the selection of `w`, or `g0` when there is none
  let pay : P → W → (Fin t → S) → G := fun p w s => (sel p w).elim (g0 s) fun n => fill p w n s
  have hpay : ∀ p w s, c.baseOf (pay p w s) = ((sel p w).getD n0, s) := fun p w s => by
    cases hs : sel p w with
    | none => simp only [pay, hs, Option.elim_none, Option.getD_none, hg0]
    | some n => simp only [pay, hs, Option.elim_some, Option.getD_some, hfill p w n s hs]
  -- the tree that requests the selection of `w` and outputs its payload with `w`
  let tr : P → W → SimTree X V N S t (G × W) := fun p w =>
    SimTree.requestAll ((sel p w).getD n0) t id fun s => (pay p w s, w)
  -- a uniform challenge at which `sel p` succeeds, if there is one
  let samp : P → ProbComp W := fun p =>
    if h : ∃ w, (sel p w).isSome then
      haveI : Nonempty {w // (sel p w).isSome} := h.elim fun w hw => ⟨⟨w, hw⟩⟩
      haveI := SampleableType.subtype W fun w => (sel p w).isSome
      Subtype.val <$> ($ᵗ {w // (sel p w).isSome})
    else $ᵗ W
  have hrun : ∀ H k w, ∃ τ', (tr (c.base.pk k) w).run c.base H k Requests.empty =
      some ((pay (c.base.pk k) w
        fun i => c.base.sign H k i ((sel (c.base.pk k) w).getD n0 i), w), τ') ∧
      ∀ i, τ' i = some ((sel (c.base.pk k) w).getD n0 i,
        c.base.sign H k i ((sel (c.base.pk k) w).getD n0 i)) := fun H k w => by
    obtain ⟨τ', h, h1, -⟩ := SimTree.run_requestAll c.base H k hallowed _ t id
      (fun s => (pay (c.base.pk k) w s, w)) Requests.empty
      Function.injective_id fun _ => rfl
    exact ⟨τ', h, h1⟩
  refine ⟨fun p => tr p <$> samp p, ⟨fun H k s hs => ?_, fun H k E => ?_⟩, fun p s hs => ?_⟩
  · simp only [support_map, Set.mem_image] at hs
    obtain ⟨w, -, rfl⟩ := hs
    obtain ⟨τ', h, h1⟩ := hrun H k w
    refine ⟨pay (c.base.pk k) w
      (fun i => c.base.sign H k i ((sel (c.base.pk k) w).getD n0 i)), w, h.trans ?_⟩
    congr 2
    funext i
    simp only [full, hpay, h1]
  · rw [one_mul]
    have hS : ∀ w, c.search H k w = (sel (c.base.pk k) w).map fun n =>
        fill (c.base.pk k) w n fun i => c.base.sign H k i (n i) := fun w => by
      rw [hsearch]; rfl
    by_cases h : ∃ w, (sel (c.base.pk k) w).isSome
    · have hev : ∀ x : {w // (sel (c.base.pk k) w).isSome},
          (∃ o ∈ c.simOut H k (tr (c.base.pk k) x.1), o ∈ E) ↔
            ∃ g, c.search H k x.1 = some g ∧ (g, x.1) ∈ E := fun ⟨w, hw⟩ => by
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hw
        obtain ⟨τ', hτ, -⟩ := hrun H k w
        simp only [simOut, hτ, hS, hn, pay, Option.elim_some, Option.map_some, Option.mem_def,
          Option.some.injEq, Option.getD_some, exists_eq_left']
      have hA : ∀ w, (c.search H k w).isSome = (sel (c.base.pk k) w).isSome := fun w => by
        rw [hS, Option.isSome_map]
      simp only [prEvent_map, samp, h, dite_true, hev, hA]
      exact (prEvent_uniformSample_cond _ _ fun w ⟨g, hg, _⟩ => by rw [← hA, hg]; rfl).le
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => ?_)
        zero_le
      rw [hS, Option.map_eq_some_iff] at hg
      obtain ⟨n, hn, -⟩ := hg
      exact h ⟨w, by rw [hn]; rfl⟩
  · simp only [support_map, Set.mem_image] at hs
    obtain ⟨w, -, rfl⟩ := hs
    exact SimTree.requestAll_within _ _ _ _

end Construction
end Introspection.Script
