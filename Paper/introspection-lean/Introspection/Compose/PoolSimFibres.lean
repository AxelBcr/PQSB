import Introspection.Compose.PoolSimDraws

/-! `Γ = 2^(h+1)` for a lock with a pool rule, step 2: the fibres of the simulated digests
    (`drawOut_inj`, `drawOut_surj`, `drawOut_fibre`) and the simulator `simMain` dominates a
    round (`simMain_dominates`). They read the rule only through `poolOrd` and the disjoint
    acceptance sets. Used by `PoolSim.lean`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

namespace PoolSim

/-! ## The fibres of the simulated digests -/

/-- A draw outputs digests that its order accepts. -/
private theorem drawOut_acc {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < legA (D ℓ)) (r : PDraw rel D) (ℓ : Fin h) :
    chalAt (drawOut D k r) ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (r.1.1 ℓ)) := by
  rw [drawOut, congrFun (chalAt_wFrom D r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 _) ℓ]
  refine nth_mem ?_
  have h4 : (accExact (D ℓ) (segwitScalar k.1 (r.1.1 ℓ))).card = legA (D ℓ) :=
    (hk.2.2 ℓ).1 (r.1.1 ℓ)
  have h2 := (r.2.1 ℓ).isLt
  have h3 := hpos ℓ
  omega

theorem drawOut_ord {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < legA (D ℓ)) (r : PDraw rel D) :
    poolOrd rel D k (drawOut D k r) = some r.1.1 :=
  poolOrd_eq hk r.1.2 (drawOut_acc hk hpos r)

/-- A draw is determined by its digests and its bits. -/
theorem drawOut_inj {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < legA (D ℓ)) {r r' : PDraw rel D}
    (hw : drawOut D k r = drawOut D k r') (hb : r.2.2.2.1 = r'.2.2.2.1) : r = r' := by
  have hes : r.1.1 = r'.1.1 := funext fun ℓ => acc_unique hk ℓ (drawOut_acc hk hpos r ℓ)
    (hw ▸ drawOut_acc hk hpos r' ℓ)
  obtain ⟨⟨es, hes1⟩, u, z0, b, rest, hrest⟩ := r
  obtain ⟨⟨es', hes2⟩, u', z0', b', rest', hrest'⟩ := r'
  change es = es' at hes
  change b = b' at hb
  subst hes hb
  have hz : zRes z0 (dOf D u fun ℓ => segwitScalar k.1 (es ℓ)) =
      zRes z0' (dOf D u' fun ℓ => segwitScalar k.1 (es ℓ)) := by
    have := congrArg zOf hw
    simpa only [drawOut, zOf_wFrom] using this
  have hz0 : z0 = z0' := by
    have := congrArg (fun z => z 0) hz
    rwa [(zRes_spec _ _).1, (zRes_spec _ _).1] at this
  have hd : dOf D u (fun ℓ => segwitScalar k.1 (es ℓ)) =
      dOf D u' fun ℓ => segwitScalar k.1 (es ℓ) := by
    have := congrArg (fun z => fun ℓ : Fin h => 2 * (z ℓ.succ - z ℓ.castSucc)) hz
    simpa only [(zRes_spec _ _).2] using this
  have hu : u = u' := funext fun ℓ => Fin.ext <| by
    have h4 : (accExact (D ℓ) (segwitScalar k.1 (es ℓ))).card = legA (D ℓ) :=
      (hk.2.2 ℓ).1 (es ℓ)
    have h2 := (u ℓ).isLt
    have h2' := (u' ℓ).isLt
    have h3 := hpos ℓ
    exact nth_inj (S := accExact (D ℓ) (segwitScalar k.1 (es ℓ))) (by omega) (by omega)
      (congrFun hd ℓ)
  have hr : rest = rest' := funext fun j => funext fun v => by
    by_cases hv : v = 1
    · subst hv
      rw [hrest j, hrest' j]
    · have := congrFun (congrFun hw j) v
      simpa only [drawOut, wFrom, hv, ↓reduceIte] using this
  subst hz0 hu hr
  rfl

theorem drawOut_surj {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k) {w : Digests h}
    {es : Fin h → Fin E} (hes : es ∈ rel)
    (hacc : ∀ ℓ, chalAt w ℓ ∈ accExact (D ℓ) (segwitScalar k.1 (es ℓ))) :
    ∃ r : PDraw rel D, drawOut D k r = w := by
  choose uu huu hnth using fun ℓ => exists_nth (hacc ℓ)
  have hlt : ∀ ℓ, uu ℓ < legA (D ℓ) - 1 + 1 := fun ℓ => by
    have h1 := huu ℓ
    have h4 : (accExact (D ℓ) (segwitScalar k.1 (es ℓ))).card = legA (D ℓ) :=
      (hk.2.2 ℓ).1 (es ℓ)
    omega
  refine ⟨(⟨es, hes⟩, fun ℓ => ⟨uu ℓ, hlt ℓ⟩, zOf w 0, fun j => decide (qS ≤ (w j 1 : ℕ)),
    ⟨fun j v => if v = 1 then 0 else w j v, fun j => by simp⟩), ?_⟩
  funext j v
  by_cases hv : v = 1
  · subst hv
    have hd : dOf D (fun ℓ => ⟨uu ℓ, hlt ℓ⟩) (fun ℓ => segwitScalar k.1 (es ℓ)) =
        fun ℓ => 2 * (zOf w ℓ.succ - zOf w ℓ.castSucc) := funext hnth
    simp only [drawOut, wFrom, ↓reduceIte, hd, zRes_dAt]
    exact Fin.ext (liftN_of_lt (w j 1).isLt)
  · simp [drawOut, wFrom, hv]

/-- At most `2^(h+1)` draws give the same digests: the bits are the only freedom. -/
private theorem drawOut_fibre {E h : ℕ} {rel : Finset (Fin h → Fin E)} {D : Fin h → ℕ}
    {k : (Fin E → Bytes) × (Fin E → Bytes)} (hk : SegwitKeyOk D k)
    (hpos : ∀ ℓ, 0 < legA (D ℓ)) (w : Digests h) :
    Nat.card {r : PDraw rel D // drawOut D k r = w} ≤ 2 ^ (h + 1) := by
  have hinj : Function.Injective
      (fun r : {r : PDraw rel D // drawOut D k r = w} => r.1.2.2.2.1) := fun r r' hb =>
    Subtype.ext (drawOut_inj hk hpos (r.2.trans r'.2.symm) hb)
  calc Nat.card {r : PDraw rel D // drawOut D k r = w}
      ≤ Nat.card (Fin (h + 1) → Bool) := Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ (h + 1) := by simp [Nat.card_eq_fintype_card]

/-! ## The simulator -/

/-- The simulator: draw, then request the components of the selection. -/
noncomputable def simMain {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c)
    (rel : Finset (Fin h → Fin E)) (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) [SampleableType (PDraw rel D)] :
    Script.Simulator Point Answer (Fin E → Bytes) (Sel E) Bytes (h + c) Script.Stack
      (Digests h) :=
  fun p => drawTree hE L D gate p <$> ($ᵗ (PDraw rel D))

/-- The tree of a draw, run against the key `k`, outputs the payload and the digests of the draw
    and has answered the honest components of its selection. -/
private theorem drawTree_run {E h c : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    {rel : Finset (Fin h → Fin E)} (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes)
    (r : PDraw rel D) (H : Point → Answer) (k : (Fin E → Bytes) × (Fin E → Bytes)) :
    (drawTree hE L D gate k.2 r).run (segwitBase Lw aux N (h + c) ht) H k Requests.empty =
      some ((L.fill (selOf hE L r.1.1)
          (fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L r.1.1 i))
          (gate k.2 (drawOut D k r) (selOf hE L r.1.1)
            fun i => (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L r.1.1 i)),
        drawOut D k r),
        fun i => some (selOf hE L r.1.1 i,
          (segwitBase Lw aux N (h + c) ht).sign H k i (selOf hE L r.1.1 i))) := by
  obtain ⟨τ', hrun, hdone⟩ := run_read Lw aux N ht (selOf hE L r.1.1)
    (drawFill hE L D gate k.2 r) H k
  rw [drawTree, hrun, drawFill_honest hE Lw aux N ht L D gate r H k, funext hdone]

/-- The simulator dominates a round with the loss `2^(h+1)`. -/
theorem simMain_dominates {E h c : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N : ℕ) (ht : 0 < h + c) (L : PoolLock E h c)
    (rel : Finset (Fin h → Fin E)) (hrel : ∀ es ∈ rel, ∃ ts, L.aim (List.ofFn es) = some ts)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) [SampleableType (PDraw rel D)] (H : Point → Answer)
    (k : (Fin E → Bytes) × (Fin E → Bytes)) (Ev : Set (Script.Stack × Digests h)) :
    Pr{let w ← $ᵗ Digests h}[∃ g, poolSearch hE Lw aux N h c ht L rel D gate H k w = some g ∧
        (g, w) ∈ Ev] ≤
      2 ^ (h + 1) * Pr{let w ← $ᵗ Digests h}[
          (poolSearch hE Lw aux N h c ht L rel D gate H k w).isSome = true] *
        Pr{let s ← simMain hE L rel D gate k.2}[∃ o ∈
          (s.run (segwitBase Lw aux N (h + c) ht) H k Requests.empty).map Prod.fst, o ∈ Ev] := by
  by_cases hsucc : ∃ w, (poolSearch hE Lw aux N h c ht L rel D gate H k w).isSome = true
  · obtain ⟨w₀, hw₀⟩ := hsucc
    obtain ⟨es₀, hord₀⟩ :=
      (poolSearch_isSome hE Lw aux N ht L rel hrel D gate H k w₀).mp hw₀
    obtain ⟨hk, -, hacc₀⟩ := poolOrd_some hord₀
    have hpos : ∀ ℓ, 0 < legA (D ℓ) := fun ℓ => by
      have h4 : (accExact (D ℓ) (segwitScalar k.1 (es₀ ℓ))).card = legA (D ℓ) :=
        (hk.2.2 ℓ).1 (es₀ ℓ)
      have := Finset.card_pos.mpr ⟨_, hacc₀ ℓ⟩
      omega
    have hev : ∀ r : PDraw rel D, (∃ o ∈ ((drawTree hE L D gate k.2 r).run
        (segwitBase Lw aux N (h + c) ht) H k Requests.empty).map Prod.fst, o ∈ Ev) ↔
        ∃ g, poolSearch hE Lw aux N h c ht L rel D gate H k (drawOut D k r) = some g ∧
          (g, drawOut D k r) ∈ Ev := fun r => by
      rw [drawTree_run hE Lw aux N ht L D gate r H k,
        poolSearch_eq hE Lw aux N ht L rel hrel D gate H k _ _ (drawOut_ord hk hpos r)]
      simp
    have key := dominates_of_fibres (W := Digests h) (Dr := PDraw rel D) (drawOut D k)
      (fun w => (poolSearch hE Lw aux N h c ht L rel D gate H k w).isSome = true)
      (fun w => ∃ g, poolSearch hE Lw aux N h c ht L rel D gate H k w = some g ∧ (g, w) ∈ Ev)
      (fun w ⟨g, hg, _⟩ => by rw [hg]; rfl) (2 ^ (h + 1))
      (fun r => (poolSearch_isSome hE Lw aux N ht L rel hrel D gate H k _).mpr
        ⟨r.1.1, drawOut_ord hk hpos r⟩)
      (fun w hw => by
        obtain ⟨es, hord⟩ := (poolSearch_isSome hE Lw aux N ht L rel hrel D gate H k w).mp hw
        obtain ⟨-, hes, hacc⟩ := poolOrd_some hord
        exact drawOut_surj hk hes hacc)
      (fun w => drawOut_fibre hk hpos w)
    simp only [simMain, prEvent_map, hev]
    rw [Nat.cast_pow, Nat.cast_ofNat] at key
    exact key
  · have h0 : Pr{let w ← $ᵗ Digests h}[∃ g,
        poolSearch hE Lw aux N h c ht L rel D gate H k w = some g ∧ (g, w) ∈ Ev] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => hsucc ⟨w, by rw [hg]; rfl⟩
    rw [h0]
    exact zero_le

end PoolSim
end Introspection.PQSB
