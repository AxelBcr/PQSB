import Introspection.Compose.PoolBasic

/-! The selection argument of a pool lock as the bridge of a lock in flight.

    * `pool_bridge`: a `PoolLock` with `Impl` has the `LockBridge` of Core's key
      rule: position `i`'s opening at depth 0 (HASH160, two links, `walk_segwit`), the further
      entry `j`'s item at depth 1 (RIPEMD160, one link).

    The in-flight theorems for any lock with a `LockBridge` are `lock_in_flight`
    (`Compose/LockFlight.lean`) and `lock_in_flight_real` (`Compose/LockReal.lean`); the lock
    with pins is their instance `segwit_lock_in_flight` (`Compose/Segwit.lean`) and
    `segwit_lock_in_flight_real` (`Compose/Real.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

/-- **The selection argument of a pool lock gives its bridge**: under Core's key rule, every
    witness that the lock accepts gives through `L.ext` a valid opening of each of its `h + c`
    components. From `Impl`: component `i < h` is `(es[i], 0)` with HASH160 of its item
    `p es[i]` (`walk_segwit`), component `h + j` is `(ts[j], 1)` with RIPEMD160 of its item
    `p ts[j]`. -/
theorem pool_bridge {E h c : ℕ} (hE : 0 < E) (L : PoolLock E h c) (lims : List ℕ)
    (hL : L.Impl hE lims) :
    LockBridge (fun env => Script.KeyLen env.sigOk) E (h + c) L.lock L.ext := by
  intro env hkey p hp g cs hacc i
  obtain ⟨-, es, ts, -, -, -, -, hsel, hop, htag, -⟩ := hL env hkey p hp g cs hacc
  rw [hsel]
  induction i using Fin.addCases with
  | left i =>
    simp only [segwitSel, Fin.val_castAdd, i.2, ↓reduceIte]
    refine ⟨by simp [segwitLen], ?_⟩
    rw [show segwitLen (es.getD i ⟨0, hE⟩) - 0 = 2 from rfl, walk_segwit]
    exact (hop i).2
  | right j =>
    simp only [segwitSel, Fin.val_natAdd, show ¬ h + (j : ℕ) < h by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    refine ⟨by simp [segwitLen], ?_⟩
    simpa [walk, enc, dec, segwitTag, segwitLen, Script.ripemd160] using htag j

end Introspection.PQSB
