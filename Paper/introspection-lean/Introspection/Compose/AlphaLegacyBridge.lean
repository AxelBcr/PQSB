import Introspection.Compose.AlphaLegacyBasic
import Introspection.PQSB.LockAtRestImpl

/-! The selection argument for every component of PQSB-legacy with `ext = implExt` (slice BL;
    item I2 of the Stage 2 design).

    `legacy_bridge_impl`: `LegacyBridge L Impl.CoreSig KeyOk J (4 + L.tsum)
    (fun g => L.implExt h0 (empty :: g))` with `KeyOk p := ∀ e, isStrictDer (p e).val = false`,
    for a layout with `L.Ok` and dummies that are not 20 bytes long.

    Proof. `legacy_bridge` (`PQSB/LockAtRestImpl.lean`) is this statement for `implExt` at
    `hL.N_pos 0`: `implExt_cons` replaces `empty` by the co-signature `cs`, `Script.legacy_impl`
    gives `L.CertOK`, and `Legacy.cert_valid`, `Legacy.validA_implExt` give `ValidA`. The proof
    `h0` is that of `hL.N_pos 0` (proof irrelevance). -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain

/-- Lemma impl gives `LegacyBridge` for `implExt`. -/
theorem legacy_bridge_impl (L : Script.Legacy) (hL : L.Ok) (h0 : 0 < L.N 0)
    (J : Fin L.K → Bytes) (hJ : ∀ e, (J e).val.length ≠ 20) :
    LegacyBridge L Script.Impl.CoreSig (fun p => ∀ e, isStrictDer (p e).val = false) J
      (4 + L.tsum) (fun g => L.implExt h0 (Script.empty :: g)) := by
  intro env henv pub p h20 hpd g cs hacc
  exact legacy_bridge L hL J hJ env henv pub p h20 hpd g cs hacc

end Introspection.PQSB
