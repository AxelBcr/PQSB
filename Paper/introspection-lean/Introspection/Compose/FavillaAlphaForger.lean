import Introspection.Compose.AlphaForger
import Introspection.Compose.AlphaGuard
import Introspection.Compose.AlphaKey
import Introspection.Compose.SegwitFlight

/-! `ForgerBound` of the Favilla KEY's spend from `pqsb-lean`, the KEY as its code is written
    (`pqv.c` of favilla-key `09174b0`, `g0/src/pqv.c`, with `pqv.h`).

    The KEY's refusal (`pqvOrd`). `pqv_spend` opens the phone's request only when its gate
    entries `r.ent` are pairwise distinct (line 465), the pool rule accepts them (`picks`, line
    466) and the disclosure leaves at most `PQV_CUTOFF = 120` arrangements (line 467, `pqv.h`
    line 30): `arrangements(r.ent, tags, 0, 0, 0) > PQV_CUTOFF` gives `PQV_E_PINS`. So the
    order that the KEY releases is the phone's order `ord` when it lies in `segwitRel E c h μ`
    (injective, `picks` accepts it, `arrangementCount ≤ μ`), and none otherwise, with
    `μ = PQV_CUTOFF`. `arrangements` (lines 328-348) is `pqsb-lean`'s `arrangementCount` of the
    disclosure `(G, Tg)` (`G` the entries `r.ent`, `Tg` the pins' entries `tags`): at depth
    `i < K` it picks an unused gate entry `g` for pinned position `i` and walks up from `g + 1`
    past the entries already taken (the gate entries of the earlier positions and the tags
    already shown) to the `(i + 1)`-th entry left, which is the entry at rank `d + i` of the
    pool rule (`poolRun`, the pool in index order without `g`); it counts the branch when that
    entry is a tag; at depth `K` it returns `(H - K)!` (line 329). So it computes
    `(H - K)! · fillCount N K G Tg`, which is `arrangementCount N K H G Tg` by `pqsb-lean`'s
    `arrangementCount_eq` (`G.card = H` by line 465, `Disjoint G Tg` by `picks`), and its
    `uint32` sum stays below `9·8·7·6·120 < 2^32`. The comparison is by this reading of the C
    code, not a Lean proof about it.

    The keys (`FavKeyOk`). `ForgerBound` quantifies over every vault; the KEY spends only with
    the vault it derived (`pqv_derive`), whose commitments are HASH160 of its openings (line
    241, 20 bytes) and whose secrets are openings `(r, s)` of scalars `0 < s < q` (lines 238-240:
    `s = lo + width·cell + x` with `lo = L + 1`, lines 212-213). `favKeyOk_of_support`: every
    vault of `favillaBase` has both, for any cell order `cells` (the Lean `cells` is any
    function; the KEY draws a permutation, lines 221-227, which this bound does not use). The
    signer guarded by `FavKeyOk` (`Construction.guard`) plays the same game
    (`flightAdvantageJoint_le_guard`).

    * `favillaConA`: `favillaConPool` with Core's ECDSA checks at the transaction digests
      (`segwitChecks`), the lengths `D` and the KEY's refusal `pqvOrd c h μ ord`.
    * `favilla_forgerBound`: its signer guarded by `FavKeyOk` has `ForgerBound (segwitAlpha μ D)`.

    Proof. As `pool_forgerBound` at the lock with pins: a released `g₀` is `segwitFill` of the
    selection of the order `es₀ ∈ segwitRel` (`pqvOrd_some`) and its run `r`
    (`segwitFill_read`). An accepted variant under the KEY's oracle `G` is accepted under
    `fun x => G (.inl x)` (`favillaFlight`) and follows the same signature of `segwitBase`
    (`flight_walk_chainPt`), so `segwit_forger_event` gives an arrangement passing every
    position, and `prob_pinned_le` counts the digests. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : ℕ}

namespace Construction
variable (c : Construction X V K P N S t W G)
variable [Fintype X] [DecidableEq X] [SampleableType V] [Fintype M] [Fintype R] [DecidableEq M]
  [DecidableEq R] [SampleableType W] [SampleableType R]

/-- When every key that the key generation returns is good, the signer guarded by `good` plays
    the same joint flight game. -/
theorem flightAdvantageJoint_le_guard (good : (X → V) → K → Prop)
    (hgood : ∀ H, ∀ k ∈ support (c.base.keygen H), good H k) (ev : K → Prop) (T : ℕ)
    (Acc : (X → V) → P → W → G → Prop) (adv : Adversary X V P M R W G) :
    c.flightAdvantageJoint ev T Acc adv ≤ (c.guard good).flightAdvantageJoint ev T Acc adv := by
  simp only [flightAdvantageJoint, experiment, prEvent_norm]
  refine prEvent_bind_mono' _ _ _ fun H _ => prEvent_bind_mono' _ _ _ fun chal _ =>
    prEvent_bind_mono' _ _ _ fun k hk => prEvent_bind_mono' _ _ _ fun a _ =>
      prEvent_mono _ _ _ fun ρs h =>
        ⟨(c.flightWins_guard good Acc _ _ _ _ _ (hgood H k hk)).mpr h.1, h.2⟩

end Construction
end Introspection.Script

namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.FavKey
open scoped ENNReal

local notation "qS" => _root_.PQSB.secpQ

section key
variable {Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I] [DecidableEq I] {E C : ℕ}

/-- The order that the KEY opens (`pqv.c` lines 465-467): the phone's order `ord p w` when it
    is injective, the pool rule accepts it and its disclosure has at most `μ` arrangements
    (`segwitRel`, `μ = PQV_CUTOFF`); none otherwise. -/
noncomputable def pqvOrd {P W : Type} (c h μ : ℕ) (ord : P → W → Option (Fin h → Fin E)) :
    P → W → Option (Fin h → Fin E) := fun p w =>
  (ord p w).bind fun es => if es ∈ segwitRel E c h μ then some es else none

theorem pqvOrd_some {P W : Type} {c h μ : ℕ} {ord : P → W → Option (Fin h → Fin E)} {p : P}
    {w : W} {es : Fin h → Fin E} (hs : pqvOrd c h μ ord p w = some es) :
    es ∈ segwitRel E c h μ := by
  obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.mp hs
  split_ifs at ho with hm
  cases ho
  exact hm

/-- A vault with 20-byte commitments whose secrets are openings of scalars `0 < s < q`. -/
def FavKeyOk (v : Vault E Bytes (I → Answer)) : Prop :=
  (∀ e, (v.key.2 e).val.length = 20) ∧ ∀ e, (scalarOf (v.key.1 e)).isSome

/-- Every vault of the KEY has `FavKeyOk`, for any cell order. -/
theorem favKeyOk_of_support (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (t : ℕ) (ht : 0 < t) (G : FavPoint Mn I E C → Answer) :
    ∀ v ∈ support ((favillaBase Lw cells ck mnemonic t ht).keygen G), FavKeyOk v := by
  intro v hv
  refine ⟨favilla_pk_length Lw cells ck mnemonic G hv, ?_⟩
  have hQ : curveOrder = qS := rfl
  have hs : ∀ (w : I → Answer) (o : Fin E → Fin (freeWidth Lw E)) (e : Fin E),
      (scalarOf (keySec Lw cells w e (o e))).isSome := fun w o e => by
    have := scalar_facts (cells w e).2 (o e).2
    rw [keySec, scalarOf_opening (by omega) (by omega)]
    rfl
  change v ∈ support ((favillaKey Lw cells ck mnemonic (t := t) (fun _ _ _ => true)
    (fun _ => true) ht).keygen G) at hv
  simp only [favillaKey, Derive.coreScheme_keygen, keyGen, mem_support_bind_iff,
    mem_support_pure_iff] at hv
  obtain ⟨m, -, rfl⟩ := hv
  simp only [vaultSeed, vaultRoot, vaultOf]
  split <;> exact hs _ _

/-- The KEY's spend in flight with Core's ECDSA checks at the transaction digests
    (`segwitChecks`, the gates from `Script.gatePc`), the lengths `D` of the positions and the
    KEY's refusal `pqvOrd` of the phone's order `ord`. -/
noncomputable abbrev favillaConA {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (Cv : _root_.PQSB.CurveData qS Pt) (key : Bytes → Option Pt) (hE0 : 0 < E) (hE : E ≤ 110)
    (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (h c : ℕ) (hc : c ≤ h) (ht : 0 < h + c)
    (μ : ℕ) (D : Fin h → ℕ) (ord : FavPub I E → Digests h → Option (Fin h → Fin E))
    (gate : FavPub I E → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :=
  favillaConPool hE0 hE Lw cells ck mnemonic h c hc ht
    (segwitChecks Cv key h (Script.gatePc E c (List.ofFn D))) (List.ofFn D) (pqvOrd c h μ ord)
    gate

/-- **`α` of the Favilla KEY**: its signer, guarded by `FavKeyOk`, has the forger's bound
    `segwitAlpha μ D` of PQSB-segwit. -/
theorem favilla_forgerBound {Pt : Type} [AddCommGroup Pt] [Module (ZMod qS) Pt]
    (Cv : _root_.PQSB.CurveData qS Pt) (hr : Cv.r.val = _root_.PQSB.secpR)
    (hcv : Cv.c = _root_.PQSB.secpP - qS) (key : Bytes → Option Pt) (hE0 : 0 < E)
    (hE : E ≤ 110) (Lw : ℕ) [NeZero (freeWidth Lw E)] (cells : (I → Answer) → Fin E → Fin E)
    (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn) (h c : ℕ) (hh : 0 < h) (hc : c ≤ h)
    (hn : h + c ≤ E) (ht : 0 < h + c) (μ : ℕ) (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (ord : FavPub I E → Digests h → Option (Fin h → Fin E))
    (gate : FavPub I E → Digests h → (Fin (h + c) → Sel E) → (Fin (h + c) → Bytes) → ℕ →
      Bytes × Bytes × Bytes) :
    ((favillaConA Cv key hE0 hE Lw cells ck mnemonic h c hc ht μ D ord gate).guard
      fun _ v => FavKeyOk v).ForgerBound (segwitAlpha μ D) := by
  classical
  intro G v g₀ ⟨w₀, hw₀⟩
  have hg : FavKeyOk v := by
    by_contra hg
    simp [Script.Construction.guard, hg] at hw₀
  rw [Script.Construction.guard_search_of_good _ _ hg] at hw₀
  obtain ⟨n₀, hn₀, hg₀⟩ := Option.map_eq_some_iff.mp hw₀
  obtain ⟨es₀, hes₀', hn₀'⟩ := Option.bind_eq_some_iff.mp hn₀
  obtain ⟨r, hr₀, rfl⟩ := Option.map_eq_some_iff.mp hn₀'
  have hes₀ := pqvOrd_some hes₀'
  -- the signs of `segwitBase` under the oracle read at the hash points (any `aux`, any cap)
  let aux : ProbComp (Equiv.Perm (Fin E)) := pure (Equiv.refl _)
  have hsign : ∀ j n, (favillaBase Lw cells ck mnemonic (h + c) ht).sign G v j n =
      (segwitBase Lw aux 0 (h + c) ht).sign (fun x => G (.inl x)) v.key j n :=
    fun _ n => flight_walk_chainPt (enc segwitTag) (dec segwitTag) G n.1 0 _ _
  have hread : segwitExtAll hE0 h c g₀ = (segwitSel hE0 h c (List.ofFn es₀) r.1,
      fun i => (favillaBase Lw cells ck mnemonic (h + c) ht).sign G v i
        (segwitSel hE0 h c (List.ofFn es₀) r.1 i)) := by
    rw [← hg₀]
    exact segwitFill_read hE0 (lt_of_le_of_lt hE (by norm_num)) hc (pqvOrd c h μ ord) gate _ _
      _ _ hn₀
  have hpicks : _root_.PQSB.picks E c (List.ofFn es₀) = some r.1 := by
    simp only [_root_.PQSB.picks, ← poolRun_eq_pqsb, hr₀, Option.map_some]
  have hbound := prob_pinned_le Cv hr hcv (p := c) D hD (segwitScalar v.key.1)
    (Finset.univ.image es₀) r.1.toFinset
  refine (prEvent_mono _ _ _ ?_).trans (hbound.trans ?_)
  · rintro w ⟨g, hchk, -, hmall⟩
    obtain ⟨G', pub, cs, hcs⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hchk
    refine segwit_forger_event Cv hr key hE0 hE Lw aux 0 h c ht hh hc hn μ D pub
      (fun x => G (.inl x)) v.key hg es₀ hes₀ r hr₀ w g ⟨fun x => G' (.inl x), cs, hcs⟩
      fun i => ?_
    have hi := hmall.2 i
    change Follows _ _ G (fun j => some ((segwitExtAll hE0 h c g₀).1 j,
      (segwitExtAll hE0 h c g₀).2 j)) _ _ at hi
    rw [hread] at hi
    obtain ⟨j, d', r', hτ, hd, hw⟩ := hi
    refine ⟨j, d', r', ?_, hd, ?_⟩
    · simp only [hsign] at hτ
      exact hτ
    · rw [← flight_walk_chainPt]
      exact hw
  · have hrel := hes₀
    simp only [segwitRel, Finset.mem_filter, Finset.mem_univ, true_and] at hrel
    obtain ⟨-, ts, hts, hcount⟩ := hrel
    obtain rfl : ts = r.1 := Option.some.inj (hts.symm.trans hpicks)
    unfold segwitAlpha
    gcongr
    exact_mod_cast (show _root_.PQSB.arrNum _ D ≤ _root_.PQSB.arrNum μ D by
      unfold _root_.PQSB.arrNum _root_.PQSB.arrMain
      gcongr)

end key
end Introspection.PQSB
