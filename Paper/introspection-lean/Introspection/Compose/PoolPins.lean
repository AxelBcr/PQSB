import Introspection.Compose.PoolBasic

/-! The lock with pins (`Script.segwitLock`, `qsb2/p2wsh_pins.py`, the Favilla KEY's layout) as a
    `PoolLock`, and its facts.

    `pinsLock hE h c pub lims`: the lock `segwitLock p pub lims c`, its first gate at
    `Script.gatePc E c lims`, position `i`'s group at `Script.grp c i`, the pool rule
    `Script.poolRun` with the pins' entries as the further entries, `aim := picks E c`
    (`pqsb-lean`), `ext := segwitExtAll`, `fill` the KEY's witness (`segwitFill` with the gate
    items given), `pad := segwitPad`. So `segwitFill hE h c gate p w n s` is
    `(pinsLock ..).fill n s (gate p w n s)` and `segwitRel E c h μ` is
    `poolRel (pinsLock ..) (arrangementCount E c h) μ`, both `rfl`.

    The facts, each from the existing development:
    * `pins_impl`: `Impl` from `Script.segwit_impl` and `segwitExtAll_of_opened`;
    * `pins_aimOk`: `picks` is the pool rule's first component (`poolRun_eq_pqsb`), of length
      `c` for `c ≤ h` (`poolRun_perm`);
    * `pins_reads`: `segwitFill_read`; `pins_pads`: `segwitExtAll_pad`;
    * `pins_orderCount`: the orders that `orderCount` counts are `pqsb-lean`'s arrangements
      (`IsArrangement`, `PinsWithin`).

    With these, `segwit_simulatable`, `segwit_lock_in_flight_ecdsa` and
    `segwit_lock_in_flight_real_ecdsa` are the instances of `pool_simulatable` and
    `pool_lock_in_flight(_real)_ecdsa` at `pinsLock` with the cap counted by
    `arrangementCount`, since the signers agree (`segwitSearch_eq_poolSearch`: `segwitSearch`
    is `poolSearch` by `segwitOrderSel_eq_orderSel` and `poolRun_eq_pqsb`). -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain

/-- The lock with pins as a pool lock. -/
def pinsLock {E : ℕ} (hE : 0 < E) (h c : ℕ) (pub : Bytes) (lims : List ℕ) : PoolLock E h c where
  lock p := Script.segwitLock p pub lims c
  g0 := Script.gatePc E c lims
  item := Script.grp c
  rule es ts := ∃ pool, Script.poolRun c 0 (List.finRange E) es = some (ts, pool)
  aim := _root_.PQSB.picks E c
  ext := segwitExtAll hE h c
  fill n s bat :=
    segwitItems h c (segwitRanks hE c (List.ofFn fun i : Fin h => (n (Fin.castAdd c i)).1))
      (segwitOps s) bat
  pad := segwitPad h c

theorem segwitFill_eq_pins {P W : Type} {E : ℕ} (hE : 0 < E) (h c : ℕ) (pub : Bytes)
    (lims : List ℕ)
    (gate : P → W → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ → Bytes × Bytes × Bytes)
    (p : P) (w : W) (n : Fin (h + c) → Sel E) (s : Fin (h + c) → Bytes) :
    segwitFill hE h c gate p w n s = (pinsLock hE h c pub lims).fill n s (gate p w n s) := rfl

theorem segwitRel_eq_poolRel {E : ℕ} (hE : 0 < E) (h c μ : ℕ) (pub : Bytes) (lims : List ℕ) :
    segwitRel E c h μ =
      poolRel (pinsLock hE h c pub lims) (_root_.PQSB.arrangementCount E c h) μ := rfl

/-- The signer of the lock with pins is the pool signer at `pinsLock` (any gate lengths), with
    the cap counted by `arrangementCount`. -/
theorem segwitSearch_eq_poolSearch {E : ℕ} (hE : 0 < E) (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (μ : ℕ)
    (D : Fin h → ℕ)
    (gate : (Fin E → Bytes) → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) (pub : Bytes) (lims : List ℕ) :
    segwitSearch hE Lw aux N h c ht μ D gate =
      poolSearch hE Lw aux N h c ht (pinsLock hE h c pub lims)
        (poolRel (pinsLock hE h c pub lims) (_root_.PQSB.arrangementCount E c h) μ) D gate := by
  simp only [segwitSearch, poolSearch, segwitOrderSel_eq_orderSel, poolRun_eq_pqsb]
  rfl

theorem pins_impl {E h c : ℕ} (hE : 0 < E) (hh : 0 < h) (hc : c ≤ h) (hn : h + c ≤ E)
    (hD : E + 3 * h + 1 < 256 ^ 3) (pub : Bytes) (lims : List ℕ) (hl : lims.length = h) :
    (pinsLock hE h c pub lims).Impl hE lims := by
  intro env hkey p hp g cs hacc
  subst hl
  obtain ⟨hlen, es, ts, pool, hes, hts, hnd, hpr, hop, hgate, -⟩ :=
    Script.segwit_impl env hkey p hp pub lims hh hc hn hD _ hacc
  have hgl : g.length = 5 * lims.length + c := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hget : ∀ k, k < 5 * lims.length + c →
      (g ++ [cs]).getD k Script.empty = g.getD k Script.empty := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have hgetD : ∀ (l : List (Fin E)) i (hi : i < l.length), l.getD i ⟨0, hE⟩ = l[i] :=
    fun l i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨hgl, es, ts, hes, hts, hnd, ⟨pool, hpr⟩,
    segwitExtAll_of_opened hE env.H p g cs hgl es ts pool hes hpr hop, fun i => ?_, fun j => ?_,
    fun i hi => ?_⟩
  · have h1 : (segwitExtAll hE lims.length c g).2 (Fin.castAdd c i) =
        g.getD (Script.grp c i + 2) Script.empty := by
      simp only [segwitExtAll, Fin.val_castAdd, i.2, ↓reduceIte]
    refine ⟨h1, ?_⟩
    show Script.hash160 env.H ((segwitExtAll hE lims.length c g).2 (Fin.castAdd c i)) = _
    rw [h1, ← hget _ (by simp only [Script.grp]; omega), hgetD es i (by omega)]
    exact hop.2.1 i (by omega)
  · show Script.ripemd160 env.H ((segwitExtAll hE lims.length c g).2 (Fin.natAdd lims.length j))
      = _
    simp only [segwitExtAll, Fin.val_natAdd, show ¬ lims.length + (j : ℕ) < lims.length by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [← hget _ (by simp only [Script.grp]; omega), hgetD ts j (by omega)]
    exact hop.2.2 j (by omega)
  · have hg := hgate i hi
    rw [hget _ (by simp only [Script.grp]; omega), hget _ (by simp only [Script.grp]; omega),
      hget _ (by simp only [Script.grp]; omega), hget _ (by simp only [Script.grp]; omega)] at hg
    exact hg

theorem pins_aimOk {E : ℕ} (hE : 0 < E) (h c : ℕ) (hc : c ≤ h) (pub : Bytes) (lims : List ℕ) :
    (pinsLock hE h c pub lims).AimOk := by
  intro es ts hts
  obtain ⟨rest, hr⟩ := _root_.PQSB.picks_eq_some_iff.mp hts
  refine ⟨?_, rest, by rw [poolRun_eq_pqsb]; exact hr⟩
  have hl := _root_.PQSB.length_tags_of_poolRun _ _ _ _ _ hr
  simp only [List.length_ofFn, Nat.sub_zero] at hl
  omega

theorem pins_reads {E : ℕ} (hE : 0 < E) (hE3 : E < 256 ^ 3) (h c : ℕ) (hc : c ≤ h)
    (pub : Bytes) (lims : List ℕ) : (pinsLock hE h c pub lims).Reads hE := by
  intro es ts hts s bat
  obtain ⟨rest, hr⟩ := _root_.PQSB.picks_eq_some_iff.mp hts
  refine segwitFill_read hE hE3 hc (fun (_ : Unit) (_ : Unit) => some es)
    (fun _ _ _ _ => bat) () () (segwitSel hE h c (List.ofFn es) ts) s ?_
  simp [segwitOrderSel, poolRun_eq_pqsb, hr]

theorem pins_pads {E : ℕ} (hE : 0 < E) (h c : ℕ) (hc : c ≤ h) (pub : Bytes) (lims : List ℕ) :
    (pinsLock hE h c pub lims).Pads := by
  exact fun s => segwitExtAll_pad hE hc s

theorem pins_orderCount {E : ℕ} (hE : 0 < E) (h c : ℕ) (pub : Bytes) (lims : List ℕ)
    (G Tg : Finset (Fin E)) :
    orderCount (pinsLock hE h c pub lims) G Tg = _root_.PQSB.arrangementCount E c h G Tg := by
  classical
  unfold orderCount _root_.PQSB.arrangementCount
  refine congrArg Finset.card (Finset.filter_congr fun f _ => ?_)
  simp only [_root_.PQSB.IsArrangement, _root_.PQSB.PinsWithin, Option.mem_def,
    _root_.PQSB.picks_eq_some_iff, pinsLock, poolRun_eq_pqsb]

end Introspection.PQSB
