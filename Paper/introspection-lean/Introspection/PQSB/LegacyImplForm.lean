import Introspection.PQSB.LegacyImplFormA
import Introspection.PQSB.LegacyImplFormB
import Introspection.PQSB.LegacyImplFormC

/-! The closed form of the PQSB-legacy lock: `legacyRest` (built by `Legacy.restB` with its
    model of the stack as labels) is `Legacy.restC`, the paper's script with the numbers
    `ζ_i, φ_i, c_i, b_i, C` (Appendix `app:legacy-digests`).

    Plan of the proof (second wave, after the slices F1, F2a-c, F3). `Legacy.restB_split`
    (`LegacyImplBasic.lean`), then `StateT.run` of the binds with `pushB_run`, `repHead_run`,
    `repList_run`, `repMs_run` for `i = 1, 2, 3`, `labRep_four` and `crossB_run`. -/
namespace Introspection.PQSB.Script
open Impl

namespace Legacy
variable (L : Legacy)

/-- The lock after slot 0, in closed form. -/
theorem legacyRest_eq (hL : L.Ok) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    legacyRest L J p = L.restC J p := by
  unfold legacyRest
  rw [restB_split]
  have h1 := L.pushB_run J p []
  have a1 := L.repHead_run hL (i := 1) (by omega) (by omega)
  have b1 := L.repList_run hL (i := 1) (by omega) (by omega)
  have c1 := L.repMs_run hL (i := 1) (by omega) (by omega)
  have a2 := L.repHead_run hL (i := 2) (by omega) (by omega)
  have b2 := L.repList_run hL (i := 2) (by omega) (by omega)
  have c2 := L.repMs_run hL (i := 2) (by omega) (by omega)
  have a3 := L.repHead_run hL (i := 3) (by omega) (by omega)
  have b3 := L.repList_run hL (i := 3) (by omega) (by omega)
  have c3 := L.repMs_run hL (i := 3) (by omega) (by omega)
  have x1 := L.crossB_run hL (i := 1) (by omega) (by omega)
  have x2 := L.crossB_run hL (i := 2) (by omega) (by omega)
  have x3 := L.crossB_run hL (i := 3) (by omega) (by omega)
  rw [run_bind_of h1, run_bind_of (a1 _), run_bind_of (b1 _), run_bind_of (c1 _),
    run_bind_of (a2 _), run_bind_of (b2 _), run_bind_of (c2 _), run_bind_of (a3 _),
    run_bind_of (b3 _), run_bind_of (c3 _)]
  rw [labRep_four, run_bind_of (x1 _), run_bind_of (x2 _), x3]
  simp [restC, repC, crossC, List.append_assoc]

end Legacy

end Introspection.PQSB.Script
