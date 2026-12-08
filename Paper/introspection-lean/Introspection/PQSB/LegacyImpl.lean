import Introspection.PQSB.LegacyImplForm
import Introspection.PQSB.LegacyImplPrefix
import Introspection.PQSB.LegacyImplSlot
import Introspection.PQSB.LegacyImplCross

/-! Lemma impl of PQSB-legacy in every slot (paper, `lem:impl`): an accepting execution of the
    lock script contains a witness of the verification relation (`sec:legacy-relation`), or
    the alias pair `SHA1(Σ) = C_e` of a list entry.

    `Script.legacy_impl`: for a layout `L` with `L.Ok`, dummies `J_e` of a length other than
    20, commitments that do not read as strict DER signatures (the builder's rule, `Dset`), and
    signature checks that obey Bitcoin Core's encoding rules (`Impl.CoreSig`), every stack `w`
    that `legacyLock L pub J p` accepts satisfies `L.CertOK pub J p env w` for the extraction
    of `LegacyImplBasic.lean`, a function of `w` alone:
    * slot 0: `SHA1(Σ_0)` is scalar commitment `min(mi, N_0 - 1)` of vector 0, `|T_0| = D_0`,
      and its five signature checks pass;
    * slots 1, 2, 3 in order, until one's scalar check takes a list commitment `C_e`: then
      `SHA1(Σ_i) = C_e` (the alias pair) and the extraction stops. Otherwise the scalar check
      takes a commitment of vectors 1 to `i` not taken before, `SHA1(Σ_i)` is it, the slot's
      `t_i` list entries are new and pairwise distinct, `Open_i` of each opening is the
      commitment `C_e` of its entry (no list opening is checked against a scalar commitment:
      the reverse pair is impossible), `|T_i| = D_i`, and the multisig passes on
      `T_i, J_e.., Σ_i` and `B_i, pub.., A_i`;
    * after slot 3: the six checks `(Σ_i, B_i)`, `(T_i, A_i)` of the crossed blocks.

    What a scalar check reaches (`Legacy.target`): the `K` list commitments, the `K - G_i`
    dummies left, the floor and the scalar commitments of vectors 1 to `i` not taken (for the
    124-bit layout, slot 1: 206, 206, 1 and 37 items, `c_1 + 1 = 450`).

    Departures from the paper. The paper fixes one of the displayed parameter sets; this holds
    for every layout with `L.Ok`. The model of Script is `ScriptBasic.lean`'s, a superset of
    Core's consensus rules checked by reading Core's source (not proved); the theorem takes the
    signature checks to obey `CoreSig` (BIP 66 and `CPubKey`), where `legacy_opening` takes any.
    `ScriptBasic.lean` gives the checks only the position `pc` of the opcode, their signatures
    and their keys; `FindAndDelete` and the transaction digests enter in flight, in
    `PQSB.legacyChecks` (`Compose/AlphaLegacyBasic.lean`).

    Proof. `legacyRest_eq` puts the lock in closed form; `prefix_run` (slot 0) and `start_inv`
    give the stack at the start of slot 1 (`Legacy.SlotInv`); `slot_run` takes it from slot
    `i` to slot `i + 1` (or stops at the alias pair); `cross_run` reads the crossed blocks. -/
namespace Introspection.PQSB.Script
open Impl

/-- Lemma impl: an accepting execution of the PQSB-legacy lock contains the certificate. -/
theorem legacy_impl (L : Legacy) (hL : L.Ok) (pub : Bytes) (J : Fin L.K → Bytes)
    (p : Fin (L.S + L.K) → Bytes) (hJ : ∀ e, (J e).val.length ≠ 20)
    (hpd : ∀ e, isStrictDer (p e).val = false) (env : Env) (henv : CoreSig env) (w : Stack)
    (hacc : AcceptsBare env (legacyLock L pub J p) w) : L.CertOK pub J p env w := by
  obtain ⟨x, s, hrun, hx⟩ := hacc
  have hJ' := L.JAt_length hJ
  have hpd' := L.pAt_der hpd
  rw [legacyLock, L.legacyRest_eq hL, run_append] at hrun
  obtain ⟨s0, h0, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨hslot0, hs0⟩ := L.prefix_run hL pub p env w s0 h0
  have hinv1 : L.SlotInv p J w ((List.ofFn (L.P0 p)).eraseIdx (L.j0 w)) L.st1 1
      (L.pushItems p J ++ s0) := hs0 ▸ L.start_inv hL pub J p hpd' env henv w hslot0
  simp only [Legacy.restC, List.append_assoc] at hrun
  rw [run_append, run_pushes, Option.bind_some, Nat.zero_add, L.pcRep_one pub J p,
    run_append] at hrun
  obtain ⟨s2, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rw [← L.pcRep_succ (le_refl 1), run_append] at hrun
  obtain ⟨s3, h2, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rw [← L.pcRep_succ (by norm_num : 1 ≤ 2), run_append] at hrun
  obtain ⟨s4, h3, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rw [← L.pcRep_succ (by norm_num : 1 ≤ 3), ← List.append_assoc] at hrun
  refine ⟨hslot0, ?_⟩
  refine Legacy.SlotOK.mono L (L.slot_run hL le_rfl (by norm_num) J p hJ' hpd' env henv w _ _ _ _
    hinv1 _ h1) fun st2 hinv2 => ?_
  refine Legacy.SlotOK.mono L (L.slot_run hL (by norm_num) (by norm_num) J p hJ' hpd' env henv w
    _ _ _ _ hinv2 _ h2) fun st3 hinv3 => ?_
  refine Legacy.SlotOK.mono L (L.slot_run hL (by norm_num) le_rfl J p hJ' hpd' env henv w _ _ _ _
    hinv3 _ h3) fun st4 hinv4 => ?_
  exact L.cross_run hL J p w _ st4 s4 hinv4
    (L.xof_length hL J p w _ st4 (by norm_num) le_rfl s4 hinv4) env _ x s hrun hx

end Introspection.PQSB.Script
