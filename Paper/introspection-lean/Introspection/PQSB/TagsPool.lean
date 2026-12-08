import Introspection.PQSB.TagsLength
import Introspection.PQSB.TagsTag
import Introspection.PQSB.TagsLook
import Introspection.PQSB.ScriptPool

/-! The pool rule of the lock with tags at every position and every group: an execution of
    `tagsLock` that does not fail opens, at every position, a commitment that the rule takes,
    and every group's tag opens the commitment that the rule takes for it; positions and tags
    take distinct commitments.

    * `tags_events`: after the events the stack is `TExact` or `TDeficit` (one step at a time,
      `tagStep_exact`, `tagStep_deficit`, `lookStep_exact`, `lookStep_deficit`,
      `freeStep_exact`, `freeStep_deficit`, for a layout with `L.Ok`).
    * `tags_exact`: a deficit after the last event leaves a commitment on top after the drops,
      which the first gate takes as a key, and the run fails (`deficit_fails`): the state is
      exact.
    * `tags_impl`: for an accepting run, the witness has `5h + c + 1` items, the rule
      (`tagRun`, on the numbers of the witness) takes distinct entries `es` for the positions and
      `ts` for the groups, HASH160 of position `i`'s opening (item `5i + 2`) is `p es[i]`,
      RIPEMD160 of group `g`'s tag (item `5h + c - 1 - g`) is `p ts[g]`, every gate's checks pass
      on its own position's items `B, Σ, A, T` (items `5i + 1, ..., 5i + 4`) at the positions
      `tagsGatePc + 14 i`, and the ordinary signature, the last item, passes under `pub`.
    * `tags_opening`: the first position's opening, read by replaying the rule
      (`tagsEntries`), for the bridge at rest.

    Hypotheses: `KeyLen env.sigOk` (Core's key rule, `ScriptPoolBasic.lean`), 20-byte
    commitments, a layout with `L.Ok` (decided for each layout of `LEVELS`: `L422_ok`, ...),
    `h` lengths, at least one position, `h + c ≤ n`, depths below `256^3`.

    The paper (Appendix `app:script`) argues the two byte-length steps of this argument (a
    number taken from above the pool fails at the next `OP_EQUALVERIFY`; a commitment left over
    fails at the first gate) in prose; here they are proved in the Script model
    (`ScriptBasic.lean`), whose agreement with Bitcoin Core is read from its source. -/
namespace Introspection.PQSB.Script

/-- The steps one after the other, from an exact state or a deficit. -/
theorem events_state {n h c : ℕ} (env : Env) (p : Fin n → Bytes) (w : Stack)
    (hD : n + 5 * h + c + 2 < 256 ^ 3) :
    ∀ (sts done : List TStep) (σ : TState) (pc : ℕ) (s s' : Stack),
      okFrom h c sts σ = true → (TExact env.H p h c w done σ s ∨ TDeficit p σ s) →
      run env pc (selOps n sts σ) s = some s' →
      TExact env.H p h c w (done ++ sts) (sts.foldl TState.next σ) s' ∨
        TDeficit p (sts.foldl TState.next σ) s'
  | [], done, σ, pc, s, s', _, hx, hrun => by
    simp only [selOps, run, Option.some.injEq] at hrun
    subst hrun
    simpa using hx
  | st :: sts, done, σ, pc, s, s', hok, hx, hrun => by
    simp only [okFrom, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hb, hst⟩, hrest⟩ := hok
    have hD' : n + σ.above.length + σ.below.length + 2 < 256 ^ 3 := by omega
    simp only [selOps] at hrun
    rw [run_append] at hrun
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
    have hx1 : TExact env.H p h c w (done ++ [st]) (σ.next st) s1 ∨
        TDeficit p (σ.next st) s1 := by
      rcases hx with hx | hx
      · cases st with
        | tag g qs j a => exact tagStep_exact env p w hst hD' hx h1
        | look q a => exact lookStep_exact env p w hst hD' hx h1
        | free q a => exact freeStep_exact env p w hst hD' hx h1
      · right
        cases st with
        | tag g qs j a => exact tagStep_deficit env p hst hD' hx h1
        | look q a => exact lookStep_deficit env p hst hD' hx h1
        | free q a => exact freeStep_deficit env p hst hD' hx h1
    have := events_state env p w hD sts (done ++ [st]) (σ.next st) _ s1 s' hrest hx1 h2
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using this

/-- Before the first event: the pool holds all `n` commitments, the witness is whole. -/
theorem exact_start {n : ℕ} (H : Point → Answer) (p : Fin n → Bytes) (L : TagLayout)
    (w : Stack) (hw : 5 * L.h + L.c ≤ w.length) :
    TExact H p L.h L.c w [] L.start (List.ofFn p ++ w) := by
  refine ⟨[], [], List.finRange n, rfl, rfl, rfl, by simp [TState.taken, TagLayout.start],
    by simp [TagLayout.start], ?_, fun i hi => by simp at hi, fun g hg => by simp at hg⟩
  simp only [TagLayout.start, List.map_nil, List.nil_append, List.append_assoc,
    tagLabels_val L.h L.c w hw, List.ofFn_eq_map]

/-- The events of the lock with tags: after them the stack is exact or a deficit. -/
theorem tags_events {n : ℕ} (env : Env) (p : Fin n → Bytes) (L : TagLayout) (hL : L.Ok)
    (w : Stack) (hw : 5 * L.h + L.c ≤ w.length) (hD : n + 5 * L.h + L.c + 2 < 256 ^ 3)
    (pc : ℕ) {s : Stack} (hrun : run env pc (tagsSel n L) (List.ofFn p ++ w) = some s) :
    TExact env.H p L.h L.c w L.plan L.final s ∨ TDeficit p L.final s := by
  have := events_state env p w hD L.plan [] L.start pc _ s hL.1
    (Or.inl (exact_start env.H p L w hw)) hrun
  rw [List.nil_append] at this
  exact this

/-- A run of the lock with tags that does not fail: the witness has `5h + c` items more than the
    final stack, and after the events the stack is exact; the rest of the run starts there. -/
theorem tags_exact {n : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (L : TagLayout)
    (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h) (hn : L.h + L.c ≤ n)
    (hD : n + 5 * L.h + L.c + 2 < 256 ^ 3) (w : Stack) {s : Stack}
    (hrun : run env 0 (tagsLock p pub lims L) w = some s) :
    w.length = s.length + 5 * L.h + L.c ∧ ∃ s1, TExact env.H p L.h L.c w L.plan L.final s1 ∧
      run env (n + (tagsSel n L).length)
        (List.replicate ((n - L.h - L.c) / 2) .twoDrop ++
          List.replicate ((n - L.h - L.c) % 2) .drop ++
          (lims.flatMap segwitGate ++ [.push pub, .checkSig])) s1 = some s := by
  have hlen := tags_length env p pub lims L hh hn w hrun
  refine ⟨by omega, ?_⟩
  have hl : tagsLock p pub lims L = pushes (List.ofFn p) ++ (tagsSel n L ++
      (List.replicate ((n - L.h - L.c) / 2) .twoDrop ++
        List.replicate ((n - L.h - L.c) % 2) .drop ++
        (lims.flatMap segwitGate ++ [.push pub, .checkSig]))) := by
    simp only [tagsLock, List.append_assoc]
  have hpl : (pushes (List.ofFn p)).length = n := by simp [pushes]
  rw [hl, run_append, run_pushes, Option.bind_some, run_append, hpl, Nat.zero_add] at hrun
  obtain ⟨s1, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rcases tags_events env p L hL w (by omega) hD _ h1 with hx | hx
  · exact ⟨s1, hx, hrun⟩
  · exfalso
    obtain ⟨hab, hpos, hgrp, -⟩ := okFrom_final L.plan L.start hL.1
    obtain ⟨a, pool, rest, ha, -, -, hlt, rfl⟩ := hx
    obtain rfl : a = [] := List.eq_nil_of_length_eq_zero (by
      rw [ha]
      show (L.plan.foldl TState.next L.start).above.length = 0
      rw [hab]
      rfl)
    have htk : L.final.taken = L.h + L.c := by
      show (L.plan.foldl TState.next L.start).pos + (L.plan.foldl TState.next L.start).grp = _
      rw [hpos, hgrp]
    obtain ⟨lim, lims', hcons⟩ : ∃ lim lims', lims = lim :: lims' := by
      cases lims with
      | nil => simp only [List.length_nil] at hh; omega
      | cons lim lims' => exact ⟨lim, lims', rfl⟩
    have hg : lims.flatMap segwitGate ++ [.push pub, .checkSig] =
        segwitGate lim ++ (lims'.flatMap segwitGate ++ [.push pub, .checkSig]) := by
      rw [hcons, List.flatMap_cons, List.append_assoc]
    rw [hg, List.nil_append, deficit_fails env hkey p hp _ lim _ _ pool rest (by omega)] at hrun
    simp at hrun

/-- **The pool rule of the lock with tags.** An accepting run of `tagsLock`, for signature
    checks that obey Core's key rule and a layout with `L.Ok`: the witness has `5h + c + 1`
    items; the rule (`tagRun` on the numbers of the witness) takes distinct entries `es` for the
    positions and `ts` for the groups, each opened at its place; the gate of position `i`, its
    first opcode at `tagsGatePc n L + 14 i`, checks the items `B, Σ, A, T` of position `i`'s
    own group, so the opening that position `i` authenticates is the `Σ` of its gate; and the
    ordinary signature, the last witness item, passes under `pub`. -/
theorem tags_impl {n : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (L : TagLayout)
    (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h) (hn : L.h + L.c ≤ n)
    (hD : n + 5 * L.h + L.c + 2 < 256 ^ 3) (w : Stack)
    (hacc : AcceptsWitness env (tagsLock p pub lims L) w) :
    w.length = 5 * L.h + L.c + 1 ∧
      ∃ es ts pool : List (Fin n), es.length = L.h ∧ ts.length = L.c ∧ (es ++ ts).Nodup ∧
        tagRun (wnum w) L.plan (List.finRange n) = some (es, ts, pool) ∧
        (∀ i (hi : i < es.length), hash160 env.H (w.getD (5 * i + 2) empty) = p es[i]) ∧
        (∀ g (hg : g < ts.length),
          ripemd160 env.H (w.getD (5 * L.h + (L.c - 1 - g)) empty) = p ts[g]) ∧
        (∀ i (hi : i < lims.length), GateOk env (tagsGatePc n L + 14 * i) lims[i]
          (w.getD (5 * i + 1) empty) (w.getD (5 * i + 2) empty) (w.getD (5 * i + 3) empty)
          (w.getD (5 * i + 4) empty)) ∧
        env.sigOk (tagsGatePc n L + 14 * lims.length + 1) (w.getD (5 * L.h + L.c) empty)
          pub = true := by
  obtain ⟨x, hrun, hx⟩ := hacc
  obtain ⟨hlen, s1, ⟨es, ts, pool, hrule, hes, hts, hpool, -, rfl, hop, htag⟩, hrun⟩ :=
    tags_exact env hkey p hp pub lims L hL hh hh0 hn hD w hrun
  obtain ⟨hab, hpos, hgrp, hbel⟩ := okFrom_final L.plan L.start hL.1
  have hfa : L.final.above = [] := hab
  have hfb : L.final.below = keptLabels L.h := hbel
  have hfp : L.final.pos = L.h := hpos
  have hfg : L.final.grp = L.c := hgrp
  simp only [List.length_singleton] at hlen
  have hpl : pool.length = n - L.h - L.c := by
    simp only [TState.taken, hfp, hfg] at hpool
    omega
  have hk : kept w 0 L.h = (List.range lims.length).flatMap fun i =>
      [w.getD (grp 0 i + 1) empty, w.getD (grp 0 i + 2) empty, w.getD (grp 0 i + 3) empty,
        w.getD (grp 0 i + 4) empty] := by
    rw [hh]
    rfl
  have hstack : L.final.above.map (TLabel.val L.h L.c w) ++ pool.map p ++
      L.final.below.map (TLabel.val L.h L.c w) ++ w.drop (5 * L.h + L.c) =
      pool.map p ++ ((List.range lims.length).flatMap (fun i =>
        [w.getD (grp 0 i + 1) empty, w.getD (grp 0 i + 2) empty, w.getD (grp 0 i + 3) empty,
          w.getD (grp 0 i + 4) empty]) ++ [w.getD (5 * L.h + L.c) empty]) := by
    rw [hfa, hfb, keptLabels_val, hk, drop_eq_getD (by omega)]
    simp only [List.map_nil, List.nil_append, List.append_assoc]
  have hml : n - L.h - L.c = (pool.map p).length := by simp [hpl]
  rw [hstack, hml, run_append, run_drops _ _ _ _ (by simp), Option.bind_some,
    List.drop_left] at hrun
  obtain ⟨hgate, hsig, -⟩ := gates_ok lims (fun i => w.getD (grp 0 i + 1) empty)
    (fun i => w.getD (grp 0 i + 2) empty) (fun i => w.getD (grp 0 i + 3) empty)
    (fun i => w.getD (grp 0 i + 4) empty) pub _ [] hrun hx
  have hpc : n + (tagsSel n L).length + (List.replicate ((pool.map p).length / 2) Op.twoDrop ++
      List.replicate ((pool.map p).length % 2) Op.drop).length = tagsGatePc n L := by
    simp only [tagsGatePc, List.length_append, List.length_replicate, List.length_map, hpl,
      Nat.add_assoc]
  rw [hpc] at hgate hsig
  refine ⟨by omega, es, ts, pool, by rw [hes, hfp], by rw [hts, hfg], ?_, hrule,
    fun i hi => hop i hi, fun g hg => htag g hg, fun i hi => by simpa [grp] using hgate i hi,
    hsig⟩
  exact List.Nodup.sublist (List.sublist_append_left _ _)
    ((tagRun_perm _ L.plan _ es ts pool hrule).nodup_iff.mpr (List.nodup_finRange n))

/-- The entries that the rule takes for the positions, replayed on the numbers of `w`. -/
def tagsEntries (n : ℕ) (L : TagLayout) (w : Stack) : List (Fin n) :=
  ((tagRun (wnum w) L.plan (List.finRange n)).map Prod.fst).getD []

/-- The first position's opening: the entry that the replayed rule takes for it, opened by the
    third witness item. -/
theorem tags_opening {n : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (pub : Bytes) (lims : List ℕ) (L : TagLayout)
    (hL : L.Ok) (hh : lims.length = L.h) (hh0 : 0 < L.h) (hn : L.h + L.c ≤ n)
    (hD : n + 5 * L.h + L.c + 2 < 256 ^ 3) (w : Stack)
    (hacc : AcceptsWitness env (tagsLock p pub lims L) w) :
    ∃ e : Fin n, (tagsEntries n L w)[0]? = some e ∧ hash160 env.H (w.getD 2 empty) = p e := by
  obtain ⟨-, es, ts, pool, hes, -, -, hrule, hop, -⟩ :=
    tags_impl env hkey p hp pub lims L hL hh hh0 hn hD w hacc
  have h0 : 0 < es.length := by omega
  refine ⟨es[0], ?_, by simpa using hop 0 h0⟩
  simp [tagsEntries, hrule, List.getElem?_eq_getElem h0]

end Introspection.PQSB.Script
