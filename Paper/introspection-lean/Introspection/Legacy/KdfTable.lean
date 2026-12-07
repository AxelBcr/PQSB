import Introspection.Malleable.Chain.KdfBasic
import Introspection.Malleable.Chain.Lemmas

/-! Legacy: the oracle table of the first proof of the KDF step.

    Superseded by `Chain/DeriveSwap.lean` (`Derive.swapTable`, `Derive.prEvent_swapTable`,
    `Derive.wins_swapTable`: the same table for any key type and any items). `Kdf.swap_le` is
    now an instance of `Derive.swap_le` (`Chain/KdfDerive.lean`), so nothing else uses this file.
    Kept, with the same full names and statements as before the move, for traceability (Axel's
    rule: Lean that nothing uses any more is moved here, not deleted). `wins_kdfTable` was
    private in the file `KdfSwap` of `Chain/`; it is public here.

    * `kdfTable s u H` is the oracle `H` with `u i` written at the point `kdfPt s i`. It answers
      `u i` there (`kdfTable_kdfPt`) and `H y` at any other point (`kdfTable_of_ne`); a uniform
      oracle is `kdfTable s u H` for independent uniform `u` and `H` (`prEvent_kdfTable`, from
      `prEvent_overlay_kdf`); walks and commitments do not read a KDF point (`walk_kdfTable`,
      `pkOf_kdfTable`); a run that queries no KDF point wins under it exactly when it wins under
      `H` (`wins_kdfTable`).
    * `run_kdfScheme`, `wins_kdfScheme`: the scheme with derived secrets runs as the chain
      scheme, so a win against it is a win against the chain scheme.

    The first proof of `Kdf.swap_le`.
    1. `wins_kdfScheme` turns the event into a win against `Chain.scheme` with the secrets
       `uSecrets derive`. Unfold `experimentLeak` and `kdfScheme`: the experiment is
       `H ← $ᵗ (D → Y); s ← seed; a ← adv (pkOf H x, lam x)` with
       `x = secretsOf derive fun i => H (kdfPt s i)`. Draw `s` first
       (`prEvent_bind_bind_swap`).
    2. For fixed `s`, `prEvent_kdfTable` replaces `H` by `kdfTable kdfPt s u H` with
       `u ← $ᵗ (Fin E → Y)` drawn first. There the secrets are `secretsOf derive u`
       (`kdfTable_kdfPt`, with `kdfPt s` injective from `hkdf`), and the commitments
       are `pkOf H (secretsOf derive u)` (`pkOf_kdfTable`, `hsep`). Swap `u` and `H` to
       the order of `kdfGame`.
    3. Pointwise: a win under `kdfTable kdfPt s u H` is a win under `H`, or the run
       queries some `kdfPt s i` (`KdfHit`). Without such a query `kdfTable` agrees with
       `H` on every point the run queries (`kdfTable_of_ne`), and signing agrees
       (`walk_kdfTable`), so the runs agree (`Fresh.run_queries_congr`); `Valid` and
       `Follows` read only walks (`walk_kdfTable`).
    4. `prEvent_mono`, `prEvent_or_le`. The seed is not read by the win event, so its
       draw disappears (`OracleComp.prEvent_bind_const`), and the rest is the leak game
       against `Chain.scheme` with `uSecrets derive` (unfold `uSecrets`, `secretsOf`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Kdf

variable {S Λ A R B D Y : Type} {E t : ℕ}

/-! ## The scheme with derived secrets as a chain scheme -/

section scheme
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  [DecidableEq B] [SampleableType Y]
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The scheme with derived secrets runs as the chain scheme. -/
theorem run_kdfScheme (secrets : ProbComp (Fin E → B)) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) :
    run (kdfScheme len enc dec kdfPt seed derive allowed adm ht) H k a τ =
      run (Chain.scheme len enc dec secrets allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

/-- A win against the scheme with derived secrets is a win against the chain scheme. -/
theorem wins_kdfScheme (secrets : ProbComp (Fin E → B)) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    wins (kdfScheme len enc dec kdfPt seed derive allowed adm ht) H k a ↔
      wins (Chain.scheme len enc dec secrets allowed adm ht) H k a := by
  unfold wins
  rw [run_kdfScheme len enc dec kdfPt seed derive allowed adm ht secrets]
  rfl

end scheme

/-! ## The oracle with the KDF answers written in -/

section table
variable [DecidableEq D] (kdfPt : S → Fin E → D)

/-- The oracle `H` with the answer `u i` written at the KDF point `kdfPt s i` of each
    entry `i`. -/
def kdfTable (s : S) (u : Fin E → Y) (H : D → Y) : D → Y :=
  Program.overlay ((List.finRange E).map fun i => (kdfPt s i, u i)) H

/-- At a KDF point of the seed, `kdfTable` answers with its value. -/
theorem kdfTable_kdfPt {s : S} (hs : Function.Injective (kdfPt s)) (u : Fin E → Y)
    (H : D → Y) (i : Fin E) : kdfTable kdfPt s u H (kdfPt s i) = u i := by
  have hl : ((List.finRange E).map fun j => (kdfPt s j, u j)).lookup (kdfPt s i) = some (u i) := by
    refine lookup_eq_some_of_unique (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) ?_
    intro q hq hq1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    obtain rfl := hs hq1
    rfl
  simp [kdfTable, Program.overlay, hl]

/-- Off the KDF points of the seed, `kdfTable` is the oracle. -/
theorem kdfTable_of_ne {s : S} (u : Fin E → Y) (H : D → Y) {y : D}
    (hy : ∀ i, kdfPt s i ≠ y) : kdfTable kdfPt s u H y = H y := by
  have hl : ((List.finRange E).map fun i => (kdfPt s i, u i)).lookup y = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp only [bne_iff_ne, ne_eq]
    exact fun h => hy i h.symm
  simp [kdfTable, Program.overlay, hl]

variable {enc : Fin E → ℕ → B → D} (dec : Fin E → ℕ → Y → B)

/-- A walk never reads a KDF point, so it is the same under `kdfTable`. -/
theorem walk_kdfTable (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (s : S) (u : Fin E → Y)
    (H : D → Y) (e : Fin E) (d j : ℕ) (b : B) :
    walk enc dec (kdfTable kdfPt s u H) e d j b = walk enc dec H e d j b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ, walk_succ, ih, kdfTable_of_ne kdfPt u H fun i => hsep s i _ _ _]

/-- The commitments are the same under `kdfTable`. -/
theorem pkOf_kdfTable (len : Fin E → ℕ) (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (s : S)
    (u : Fin E → Y) (H : D → Y) (x : Fin E → B) :
    pkOf len enc dec (kdfTable kdfPt s u H) x = pkOf len enc dec H x :=
  funext fun e => walk_kdfTable kdfPt dec hsep s u H e 0 (len e) (x e)

variable [Fintype D] [SampleableType Y]

/-- A uniform table is a uniform table with independent uniform answers written at the
    KDF points of the entries of `es` (no repeats). -/
theorem prEvent_overlay_kdf (s : S) :
    ∀ es : List (Fin E), es.Nodup → ∀ f : (D → Y) → ProbComp Prop,
      prEvent ($ᵗ (D → Y) >>= f) =
        prEvent ($ᵗ (Fin E → Y) >>= fun u => $ᵗ (D → Y) >>= fun H =>
          f (Program.overlay (es.map fun i => (kdfPt s i, u i)) H))
  | [], _, f => by
    simp only [List.map_nil, Program.overlay_nil]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | i :: es, hnd, f => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Program.overlay_cons]
    rw [Program.resample_fin i]
    simp only [Function.update_self, Lemmas.map_update_of_not_mem (kdfPt s) hnd.1]
    rw [CommitReveal.prEvent_resample (kdfPt s i) f]
    exact CommitReveal.prEvent_bind_congr' _ _ _ fun v =>
      prEvent_overlay_kdf s es hnd.2 fun G => f (Function.update G (kdfPt s i) v)

/-- A uniform oracle is `kdfTable s u H` for independent uniform `u` and `H`. -/
theorem prEvent_kdfTable (s : S) (f : (D → Y) → ProbComp Prop) :
    prEvent ($ᵗ (D → Y) >>= f) =
      prEvent ($ᵗ (Fin E → Y) >>= fun u => $ᵗ (D → Y) >>= fun H => f (kdfTable kdfPt s u H)) :=
  prEvent_overlay_kdf kdfPt s (List.finRange E) (List.nodup_finRange E) f

end table

/-! ## A run that queries no KDF point -/

section step
variable [DecidableEq D] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- A run that queries no KDF point of the seed wins under `kdfTable` exactly when it wins
    under `H`: the oracles agree on its queries (`kdfTable_of_ne`), and signing,
    verification and the variants read only walks (`walk_kdfTable`). -/
theorem wins_kdfTable (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b)
    (secrets : ProbComp (Fin E → B)) (s : S) (u : Fin E → Y) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t)
    (hq : ∀ i, kdfPt s i ∉
      queries (Chain.scheme len enc dec secrets allowed adm ht) H k a Requests.empty) :
    wins (Chain.scheme len enc dec secrets allowed adm ht) (kdfTable kdfPt s u H) k a ↔
      wins (Chain.scheme len enc dec secrets allowed adm ht) H k a := by
  have hr := Fresh.run_queries_congr (Chain.scheme len enc dec secrets allowed adm ht)
    (kdfTable kdfPt s u H) H k k (fun _ n => walk_kdfTable kdfPt dec hsep s u H n.1 0 _ _) a
    Requests.empty fun y hy => kdfTable_of_ne kdfPt u H fun i hi => hq i (hi ▸ hy)
  unfold wins
  rw [hr.1]
  simp only [Chain.scheme, Valid, Follows, walk_kdfTable kdfPt dec hsep s u H]

end step

end Kdf

end Introspection.Malleable.Chain
