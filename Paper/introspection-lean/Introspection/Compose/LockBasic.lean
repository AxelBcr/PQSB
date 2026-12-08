import Introspection.Compose.Basic

/-! A P2WSH lock with a pool rule in flight, for any lock script: the lock with pins
    (`Script.segwitLock`, `segwitFlight`) and the lock with tags (`Script.tagsLock`) are
    instances. Definitions, and the verification of an accepted spend.

    * `lockFlight chk lock`: the lock `lock p` accepts the witness `g`, with some co-signature
      at the bottom, for the transaction of challenge `w`; `segwitFlight chk pub lims c` is it
      at `fun p => Script.segwitLock p pub lims c` (`segwitFlight_eq_lockFlight`, `rfl`).
    * `LockBridge`: the selection argument for every component of such a lock;
      `SegwitBridge.toLock` gives it from `SegwitBridge`.
    * `lockCon`: Construction 2 on `segwitBase` with `lockFlight` as the check; `segwitCon` is
      it at the lock with pins (`rfl`).
    * `lock_flight_valid`: an accepted spend verifies in `segwitBase`, for any lock with a
      `LockBridge`. The in-flight theorems for any lock are `lock_in_flight`
      (`Compose/LockFlight.lean`) and `lock_in_flight_real` (`Compose/LockReal.lean`). -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

/-- The lock `lock p` accepts the witness items `g`, with some co-signature at the bottom, for
    the transaction of challenge `w`. -/
def lockFlight {W : Type} {E : ℕ} (chk : Checks W) (lock : (Fin E → Bytes) → List Script.Op)
    (H : Point → Answer) (p : Fin E → Bytes) (w : W) (g : Script.Stack) : Prop :=
  ∃ cs, Script.AcceptsWitness (chk.env H w) (lock p) (g ++ [cs])

theorem segwitFlight_eq_lockFlight {W : Type} {E : ℕ} (chk : Checks W) (pub : Bytes)
    (lims : List ℕ) (c : ℕ) :
    (segwitFlight chk pub lims c : (Point → Answer) → (Fin E → Bytes) → W → Script.Stack →
      Prop) = lockFlight chk fun p => Script.segwitLock p pub lims c := rfl

/-- The selection argument for every component of the lock `lock`: `ext` reads from the witness
    items above the co-signature `t` components, and every witness that the lock accepts, under
    any oracle and any signature checks that satisfy `EnvOk`, gives a valid opening of each of
    them, when the commitments have 20 bytes. -/
def LockBridge (EnvOk : Script.Env → Prop) (E t : ℕ) (lock : (Fin E → Bytes) → List Script.Op)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes)) : Prop :=
  ∀ (env : Script.Env), EnvOk env → ∀ p : Fin E → Bytes, (∀ e, (p e).val.length = 20) →
    ∀ g cs, Script.AcceptsWitness env (lock p) (g ++ [cs]) →
      Chain.Valid segwitLen (enc segwitTag) (dec segwitTag) env.H p (ext g).1 (ext g).2

/-- `SegwitBridge` is `LockBridge` for the lock with pins at every ordinary key and lengths. -/
theorem SegwitBridge.toLock {EnvOk : Script.Env → Prop} {E h c : ℕ}
    {ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes)}
    (hb : SegwitBridge EnvOk E h c ext) (pub : Bytes) (lims : List ℕ) (hl : lims.length = h) :
    LockBridge EnvOk E (h + c) (fun p => Script.segwitLock p pub lims c) ext :=
  fun env he p hp g cs hacc => hb env he p pub lims hl hp g cs hacc

/-- Construction 2 on the lock `lock`: the base scheme `segwitBase` with `t` components, the lock
    in flight as the check, the signer's search `search`, and `ext`, which reads the base
    signature from the witness items. -/
noncomputable abbrev lockCon {W : Type} {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N t : ℕ) (ht : 0 < t) (chk : Checks W)
    (lock : (Fin E → Bytes) → List Script.Op)
    (search : (Point → Answer) → (Fin E → Bytes) × (Fin E → Bytes) → W → Option Script.Stack)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hs : ∀ H k w g, search H k w = some g →
      (ext g).2 = fun i => (segwitBase Lw aux N t ht).sign H k i ((ext g).1 i)) :=
  Script.Construction.ofLock (segwitBase Lw aux N t ht) (lockFlight chk lock) search ext hs

/-- An accepted spend of the lock `lock` verifies in `segwitBase`. -/
theorem lock_flight_valid {W : Type} {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N t : ℕ) (ht : 0 < t) (chk : Checks W)
    (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w))
    (lock : (Fin E → Bytes) → List Script.Op)
    (ext : Script.Stack → (Fin t → Sel E) × (Fin t → Bytes))
    (hbridge : LockBridge EnvOk E t lock ext) :
    ∀ H, ∀ k ∈ support ((segwitBase Lw aux N t ht).keygen H), ∀ w g,
      lockFlight chk lock H ((segwitBase Lw aux N t ht).pk k) w g →
      (segwitBase Lw aux N t ht).verify H ((segwitBase Lw aux N t ht).pk k)
        (ext g).1 (ext g).2 = true := by
  intro H k hk w g ⟨cs, hcs⟩
  have hp : ∀ e, ((segwitBase Lw aux N t ht).pk k e).val.length = 20 :=
    segwitChain_pk_length Lw aux H (mem_support_retry hk)
  have hv := hbridge (chk.env H w) (henv H w) _ hp g cs hcs
  show (true && decide (Chain.Valid segwitLen (enc segwitTag) (dec segwitTag) H _ (ext g).1
    (ext g).2)) = true
  rw [Bool.true_and]
  exact decide_eq_true hv

end Introspection.PQSB
