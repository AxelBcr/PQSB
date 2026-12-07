import Introspection.PQSB.ScriptPoolLength
import Introspection.PQSB.ScriptPoolFree
import Introspection.PQSB.ScriptPoolPin
import Introspection.PQSB.ScriptPoolGates

/-! The pool rule of PQSB-segwit at every position: an execution of `segwitLock` that does not
    fail opens, at every position, a commitment that the pool rule takes, and every pin's tag
    opens the commitment that the rule takes for it; positions and pins take distinct
    commitments. Any number of pins `c ≤ h`, including none (`p2wsh.script_of`, the mainnet
    spend `aa73b48`).

    * `segwit_pool`: from a run that does not fail, the witness has `5h + c` items more than
      the final stack, and there are gate entries `es` (one a position) and pin entries `ts`
      with `poolRun c 0 [0, ..., n - 1] es = some (ts, pool)` (the paper's pool rule), all
      distinct, such that position `i`'s index is the rank of `es[i]` in the pool before it,
      HASH160 of its opening is `p es[i]` and RIPEMD160 of pin `i`'s tag is `p ts[i]`
      (`Opened`).
    * `segwit_impl`: for an accepting run, also every gate's checks pass on the items of its
      own position (`GateOk`: the opening that position `i` authenticates is the `Σ` its gate
      checks), at the positions `gatePc + 14 i`, and the final signature check passes: the
      extraction of the paper's Lemma `lem:impl` for PQSB-segwit.
    * `segwit_opening_any`: the first position's opening, the form of `segwit_opening` (which
      needs a pin) for any `c`.

    Hypotheses: `KeyLen env.sigOk`, the signature checks are false under a key that is not 33
    or 65 bytes long, as Core's are (`ScriptPoolBasic.lean`); commitments of 20 bytes; at least
    one position, `c ≤ h` and `h + c ≤ n`, as every layout has; depths below `256^3`.

    Proof (paper, Appendix `app:script`, "Selection and opening checks"). The witness length
    is fixed by the opcodes (`segwit_length`). Before each position the stack is `Exact` (the
    pool that the pool rule leaves on top of the items kept for the gates and the later
    groups) or `Deficit` (more commitments than that on top of any items): `exact_zero`, then
    one position at a time (`free_exact`, `free_deficit`, `pin_exact`, `pin_deficit`;
    `positions_state`). A deficit after the last position leaves a commitment on top after
    the drops, which the first gate takes as a key, and the run fails (`deficit_fails`). So
    the state is exact, which is the statement (`segwit_exact`). `poolRun_perm` gives the
    distinctness, `gates_ok` the gates. -/
namespace Introspection.PQSB.Script

/-- Before the first position: the pool holds all `n` commitments, the witness is whole. -/
theorem exact_zero {n : ℕ} (H : Point → Answer) (p : Fin n → Bytes) (c : ℕ) (w : Stack) :
    Exact H p c w 0 (List.ofFn p ++ w) := by
  refine ⟨[], [], List.finRange n, rfl, by simp, List.nodup_finRange n, by simp [used],
    poolRun_nil _ _ _, by simp [kept, grp, List.ofFn_eq_map], ?_, ?_, ?_⟩ <;>
    intro i hi <;> simp at hi

/-- The positions one after the other: before position `k`, the stack is exact or a
    deficit. -/
theorem positions_state {n c : ℕ} (env : Env) (p : Fin n → Bytes)
    (hp : ∀ e, 4 < (p e).val.length) (w : Stack) {h : ℕ} (hw : 5 * h + c ≤ w.length)
    (hD : n + 3 * h + 1 < 256 ^ 3) (pc : ℕ) :
    ∀ k ≤ h, ∀ s, run env pc ((List.range k).flatMap (segwitPos n c)) (List.ofFn p ++ w) =
      some s → Exact env.H p c w k s ∨ Deficit p c k s := by
  intro k
  induction k with
  | zero =>
    intro _ s hs
    simp only [List.range_zero, List.flatMap_nil, run, Option.some.injEq] at hs
    subst hs
    exact Or.inl (exact_zero _ _ _ _)
  | succ k ih =>
    intro hk s hs
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append] at hs
    obtain ⟨s1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hD1 : n + 3 * k + 1 < 256 ^ 3 := lt_of_le_of_lt (by omega) hD
    have hD2 : n + 2 * k + 3 < 256 ^ 3 := lt_of_le_of_lt (by omega) hD
    rcases ih (by omega) s1 h1 with hx | hx
    · by_cases hkc : k < c
      · exact pin_exact env p hp w hkc (by simp only [grp]; omega) hD2 hx hs
      · exact free_exact env p w (by omega) (by simp only [grp]; omega) hD1 hx hs
    · by_cases hkc : k < c
      · exact Or.inr (pin_deficit env p hkc hD2 hx hs)
      · exact Or.inr (free_deficit env p (by omega) hD1 hx hs)

/-- A run of `segwitLock` that does not fail: the witness has `5h + c` items more than the
    final stack, and after the positions the stack is exact; the rest of the run starts
    there. -/
theorem segwit_exact {n c : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (hh : 0 < lims.length)
    (hc : c ≤ lims.length) (hn : lims.length + c ≤ n) (hD : n + 3 * lims.length + 1 < 256 ^ 3)
    (w : Stack) {s : Stack} (hrun : run env 0 (segwitLock p pub lims c) w = some s) :
    w.length = s.length + 5 * lims.length + c ∧ ∃ s1, Exact env.H p c w lims.length s1 ∧
      run env (n + ((List.range lims.length).flatMap (segwitPos n c)).length)
        (List.replicate ((n - lims.length - c) / 2) .twoDrop ++
          List.replicate ((n - lims.length - c) % 2) .drop ++
          (lims.flatMap segwitGate ++ [.push pub, .checkSig])) s1 = some s := by
  have hlen := segwit_length env p pub lims hc hn w hrun
  refine ⟨by omega, ?_⟩
  have hl : segwitLock p pub lims c = pushes (List.ofFn p) ++
      ((List.range lims.length).flatMap (segwitPos n c) ++
        (List.replicate ((n - lims.length - c) / 2) .twoDrop ++
          List.replicate ((n - lims.length - c) % 2) .drop ++
          (lims.flatMap segwitGate ++ [.push pub, .checkSig]))) := by
    simp only [segwitLock, List.append_assoc]
  have hpl : (pushes (List.ofFn p)).length = n := by simp [pushes]
  rw [hl, run_append, run_pushes, Option.bind_some, run_append, hpl, Nat.zero_add] at hrun
  obtain ⟨s1, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rcases positions_state env p (fun e => by rw [hp e]; norm_num) w (by omega) hD _ _ le_rfl s1
    h1 with hx | hx
  · exact ⟨s1, hx, hrun⟩
  · exfalso
    obtain ⟨pool, rest, -, hlt, rfl⟩ := hx
    obtain ⟨lim, lims', hcons⟩ : ∃ lim lims', lims = lim :: lims' := by
      cases lims with
      | nil => simp at hh
      | cons lim lims' => exact ⟨lim, lims', rfl⟩
    have hg : lims.flatMap segwitGate ++ [.push pub, .checkSig] =
        segwitGate lim ++ (lims'.flatMap segwitGate ++ [.push pub, .checkSig]) := by
      rw [hcons, List.flatMap_cons, List.append_assoc]
    rw [hg, deficit_fails env hkey p hp _ lim _ _ pool rest
      (by simp only [used] at hlt; omega)] at hrun
    simp at hrun

/-- **The pool rule at every position.** A run of the PQSB-segwit lock that does not fail,
    for any number `c ≤ h` of pins and signature checks that obey Core's key rule: the witness
    has `5h + c` items more than the final stack, and the positions take distinct commitments
    `es`, the pins distinct further ones `ts`, as the pool rule prescribes, each opened by the
    witness item at its place (`Opened`). -/
theorem segwit_pool {n c : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (hh : 0 < lims.length)
    (hc : c ≤ lims.length) (hn : lims.length + c ≤ n) (hD : n + 3 * lims.length + 1 < 256 ^ 3)
    (w : Stack) {s : Stack} (hrun : run env 0 (segwitLock p pub lims c) w = some s) :
    w.length = s.length + 5 * lims.length + c ∧
      ∃ es ts pool : List (Fin n), es.length = lims.length ∧ ts.length = c ∧ (es ++ ts).Nodup ∧
        poolRun c 0 (List.finRange n) es = some (ts, pool) ∧ Opened env.H p c w es ts := by
  obtain ⟨hlen, s1, ⟨es, ts, pool, hes, hts, -, -, hpr, -, hop⟩, -⟩ :=
    segwit_exact env hkey p hp pub lims hh hc hn hD w hrun
  refine ⟨hlen, es, ts, pool, hes, by omega, ?_, hpr, hop⟩
  exact List.Nodup.sublist (List.sublist_append_left _ _)
    ((poolRun_perm c es 0 _ ts pool hpr).nodup_iff.mpr (List.nodup_finRange n))

/-- The last item of a list of `k + 1` items. -/
theorem drop_eq_getD {w : Stack} {k : ℕ} (h : w.length = k + 1) :
    w.drop k = [w.getD k empty] := by
  rw [drop_eq_getD_cons (by omega), List.drop_of_length_le (by omega)]

/-- **Lemma `lem:impl` for PQSB-segwit.** An accepting run of the PQSB-segwit lock, for any
    number `c ≤ h` of pins and signature checks that obey Core's key rule: the witness has
    `5h + c + 1` items; the positions and pins take distinct commitments as the pool rule
    prescribes, each opened at its place (`Opened`); the gate of position `i`, its first opcode
    at `gatePc n c lims + 14 i`, checks the items `B, Σ, A, T` of position `i`'s own group
    (`GateOk`), so the opening that position `i` authenticates is the `Σ` of its gate; and the
    ordinary signature, the last witness item, passes under `pub`. -/
theorem segwit_impl {n c : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (hh : 0 < lims.length)
    (hc : c ≤ lims.length) (hn : lims.length + c ≤ n) (hD : n + 3 * lims.length + 1 < 256 ^ 3)
    (w : Stack) (hacc : AcceptsWitness env (segwitLock p pub lims c) w) :
    w.length = 5 * lims.length + c + 1 ∧
      ∃ es ts pool : List (Fin n), es.length = lims.length ∧ ts.length = c ∧ (es ++ ts).Nodup ∧
        poolRun c 0 (List.finRange n) es = some (ts, pool) ∧ Opened env.H p c w es ts ∧
        (∀ i (hi : i < lims.length), GateOk env (gatePc n c lims + 14 * i) lims[i]
          (w.getD (grp c i + 1) empty) (w.getD (grp c i + 2) empty)
          (w.getD (grp c i + 3) empty) (w.getD (grp c i + 4) empty)) ∧
        env.sigOk (gatePc n c lims + 14 * lims.length + 1) (w.getD (grp c lims.length) empty)
          pub = true := by
  obtain ⟨x, hrun, hx⟩ := hacc
  obtain ⟨-, es, ts, pool, hes, hts, hnd, hpr, hop⟩ :=
    segwit_pool env hkey p hp pub lims hh hc hn hD w hrun
  obtain ⟨hlen, s1, ⟨es', ts', pool', -, -, -, hpool, -, rfl, -⟩, hrun⟩ :=
    segwit_exact env hkey p hp pub lims hh hc hn hD w hrun
  simp only [List.length_singleton] at hlen
  have hgrp : grp c lims.length = 5 * lims.length + c := by simp only [grp]; omega
  have hm : n - lims.length - c = (pool'.map p).length := by
    simp only [used] at hpool
    simp only [List.length_map]
    omega
  rw [run_append, List.append_assoc, run_drops _ _ _ _ (by simp only [List.length_append]; omega),
    Option.bind_some, hm, List.drop_left, drop_eq_getD (by omega), ← hm] at hrun
  obtain ⟨hgate, hsig, -⟩ := gates_ok lims (fun i => w.getD (grp c i + 1) empty)
    (fun i => w.getD (grp c i + 2) empty) (fun i => w.getD (grp c i + 3) empty)
    (fun i => w.getD (grp c i + 4) empty) pub _ [] hrun hx
  have hpc : n + ((List.range lims.length).flatMap (segwitPos n c)).length +
      (List.replicate ((n - lims.length - c) / 2) Op.twoDrop ++
        List.replicate ((n - lims.length - c) % 2) Op.drop).length = gatePc n c lims := by
    simp only [gatePc, List.length_append, List.length_replicate, Nat.add_assoc]
  rw [hpc] at hgate hsig
  exact ⟨by omega, es, ts, pool, hes, hts, hnd, hpr, hop, hgate, hsig⟩

/-- The first position's opening, for any number `c ≤ h` of pins (`segwit_opening` needs
    `c ≥ 1`): the top witness item `w0` is a number `e < n` and HASH160 of the third item `w2`
    is `C_{e+1} = p e`. -/
theorem segwit_opening_any {n c : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (hh : 0 < lims.length)
    (hc : c ≤ lims.length) (hn : lims.length + c ≤ n) (hD : n + 3 * lims.length + 1 < 256 ^ 3)
    (w : Stack) {s : Stack} (hrun : run env 0 (segwitLock p pub lims c) w = some s) :
    ∃ (e : Fin n) (w0 w1 w2 : Bytes) (r : Stack), w = w0 :: w1 :: w2 :: r ∧
      decode w0 = some (e : ℤ) ∧ hash160 env.H w2 = p e := by
  obtain ⟨hlen, es, ts, pool, hes, -, -, -, hd, hop, -⟩ :=
    segwit_pool env hkey p hp pub lims hh hc hn hD w hrun
  have h0 : 0 < es.length := by omega
  obtain ⟨d, hdec, hd0⟩ := hd 0 h0
  have hpa : poolAfter c (es.take 0) = List.finRange n := by simp [poolAfter, poolRun_nil]
  rw [hpa] at hd0
  obtain ⟨hdn, hfd⟩ := List.getElem?_eq_some_iff.mp hd0
  have he : ((es[0] : Fin n) : ℕ) = d := by rw [← hfd]; simp
  rcases w with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, r⟩⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · simp at hlen; omega
  refine ⟨es[0], w0, w1, w2, r, rfl, ?_, ?_⟩
  · simpa [grp, he] using hdec
  · simpa [grp] using hop 0 h0

end Introspection.PQSB.Script
