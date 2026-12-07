import Introspection.Legacy.FavillaFirst.Basic
import Introspection.Malleable.Chain.Lemmas

/-! Legacy: the first Favilla model (issue #7 of PQSB), one KDF step.

    Superseded by `Chain/DeriveSwap.lean` and `Chain/DeriveHit.lean` (`Derive.swap_le`,
    `Derive.keyEvent_eq`, `Derive.hit_le`: the same proofs for keys of any type, which the KEY
    model of `PQSB/FavillaKey.lean` uses). Kept for traceability, with the same full names and
    statements as before the move (Axel's rule: superseded Lean is moved here, not deleted).

    * `swap_le`: a win with a key in `P` in the leak game against `realKeygen seed pt K` has at
      most the probability of a win with a key in `P` in the leak game against
      `idealKeygen K`, plus the probability of `SwapHit` in `swapGame`.
    * `keyEvent_eq`: an event of the key alone has the same probability under the two key
      generations (no adversary, no `SwapHit`).
    * `hit_le`: in `swapGame`, the adversary queries a point `pt s j` of the seed with
      probability at most `Q·κ`, when the seed takes each value with probability at most `κ`.

    Proof plan (follow the first proof of `Kdf.swap_le`, `Legacy/KdfTable.lean`,
    with the items `J` in place of `Fin E`).
    1. A table over `J`: `swapTable (pt s) u H` is `H` with `u j` written at `pt s j`
       (`Program.overlay` of `Finset.univ.toList.map fun j => (pt s j, u j)`). A uniform oracle
       is `swapTable (pt s) u H` for independent uniform `u ← draw J Y` and `H`
       (`prEvent_swapTable`, from `Lemmas.prEvent_overlay_items`). Then
       `swapTable (pt s) u H (pt s j) = u j` (injectivity of `pt s`) and `swapTable` agrees with
       `H` off the points of `s`, so `K u (swapTable (pt s) u H) = K u H` (`hK`).
    2. `keyEvent_eq`: unfold; draw `s` first (`prEvent_bind_bind_swap`), step 1, the key is
       `K u H`, drop `s` (`OracleComp.prEvent_bind_const`), swap `u` and `H`.
    3. `swap_le`: as `Kdf.swap_le`. Wins do not read key generation
       (`wins_keyScheme`); after step 1 the game is `swapGame` with the oracle
       `swapTable (pt s) u H` in the win event; pointwise, without `SwapHit`, the oracles agree
       on the queries of the run (`Fresh.run_queries_congr`) and signing, `Valid` and
       `Follows` read only walks, which never read a point `pt s j` (`hsep`, `walk_congr`).
       `prEvent_mono_of_support`, `prEvent_or_le`; the first event is the ideal leak game
       once `s` is dropped.
    4. `hit_le` (as `Kdf.kdfHit_le`): nothing but the event reads the seed `s`: move its draw
       after the tree (`prEvent_bind_bind_swap`, `CommitReveal.prEvent_bind_congr'`), fix `H`,
       `u` and a tree `a` in the support of the adversary (`CommitReveal.prEvent_bind_le`). The
       list of the points that the run queries has at most `Q` points (`Lemmas.queries_length`);
       a union bound over the list (`Lemmas.prEvent_pt_mem_le`), each point being a point of at
       most one seed (`hpt`, `Lemmas.prEvent_pt_le`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fav

variable {S J Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [Fintype J] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B)) (seed : ProbComp S) (pt : S → J → D)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-! ## The oracle with the values of the items written in -/

section table
variable (p : J → D)

/-- The oracle `H` with the value `u j` written at the point `p j` of each item `j`. -/
private noncomputable def swapTable (u : J → Y) (H : D → Y) : D → Y :=
  Program.overlay (Finset.univ.toList.map fun j => (p j, u j)) H

omit [Fintype D] [SampleableType Y] in
/-- At the point of an item, `swapTable` answers with its value. -/
private theorem swapTable_pt (hp : Function.Injective p) (u : J → Y) (H : D → Y) (j : J) :
    swapTable p u H (p j) = u j := by
  have hl : (Finset.univ.toList.map fun i => (p i, u i)).lookup (p j) = some (u j) := by
    refine lookup_eq_some_of_unique
      (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩) ?_
    intro q hq hq1
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    obtain rfl := hp hq1
    rfl
  simp [swapTable, Program.overlay, hl]

omit [Fintype D] [SampleableType Y] in
/-- Off the points of the items, `swapTable` is the oracle. -/
private theorem swapTable_of_ne (u : J → Y) (H : D → Y) {y : D} (hy : ∀ j, p j ≠ y) :
    swapTable p u H y = H y := by
  have hl : (Finset.univ.toList.map fun j => (p j, u j)).lookup y = none := by
    rw [List.lookup_eq_none_iff]
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    simp only [bne_iff_ne, ne_eq]
    exact fun h => hy j h.symm
  simp [swapTable, Program.overlay, hl]

/-- A uniform oracle is `swapTable p u H` for independent uniform `u` and `H`. -/
private theorem prEvent_swapTable (f : (D → Y) → ProbComp Prop) :
    prEvent ($ᵗ (D → Y) >>= f) =
      prEvent (draw J Y >>= fun u => $ᵗ (D → Y) >>= fun H => f (swapTable p u H)) := by
  classical
  exact Lemmas.prEvent_overlay_items p _ (Finset.nodup_toList _) f

variable {enc} in
omit [Fintype D] [SampleableType Y] in
/-- A run that queries no point of an item wins under `swapTable` exactly when it wins under
    `H`: the oracles agree on its queries, and signing, verification and the variants read only
    walks. -/
private theorem wins_swapTable (hsep : ∀ j e k b, p j ≠ enc e k b) (u : J → Y) (H : D → Y)
    (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t)
    (hq : ∀ j, p j ∉
      queries (Chain.scheme len enc dec secrets allowed adm ht) H k a Requests.empty) :
    wins (Chain.scheme len enc dec secrets allowed adm ht) (swapTable p u H) k a ↔
      wins (Chain.scheme len enc dec secrets allowed adm ht) H k a := by
  have hw : ∀ e d j b, walk enc dec (swapTable p u H) e d j b = walk enc dec H e d j b :=
    walk_congr dec fun e k b => swapTable_of_ne p u H fun j => hsep j e k b
  have hr := Fresh.run_queries_congr (Chain.scheme len enc dec secrets allowed adm ht)
    (swapTable p u H) H k k (fun _ n => hw n.1 0 _ _) a Requests.empty
    fun y hy => swapTable_of_ne p u H fun j hj => hq j (hj ▸ hy)
  unfold wins
  rw [hr.1]
  simp only [Chain.scheme, Valid, Follows, hw]

end table

omit [Fintype D] [DecidableEq B] [SampleableType Y] in
/-- Under `swapTable` at the points of the seed `s`, the real key is the ideal key `K u H`. -/
private theorem key_swapTable (hpt : ∀ s, Function.Injective (pt s))
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B)) (hK : ∀ u, ReadsOff pt (K u)) (s : S)
    (u : J → Y) (H : D → Y) :
    K (fun j => swapTable (pt s) u H (pt s j)) (swapTable (pt s) u H) = K u H := by
  rw [funext (swapTable_pt (pt s) (hpt s) u H)]
  exact hK u _ _ fun y hy => swapTable_of_ne (pt s) u H fun j => hy s j

/-- One KDF step: the leak game against key generation through the points of a seed is the
    leak game against independent uniform values, unless the adversary queries a point of the
    seed. -/
theorem swap_le (hpt : ∀ s, Function.Injective (pt s)) (hsep : ∀ s j e k b, pt s j ≠ enc e k b)
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B)) (hK : ∀ u, ReadsOff pt (K u))
    (leak : (Fin E → B) × (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) :
    Pr{let w ← experimentLeak
        (keyScheme len enc dec secrets allowed adm ht (realKeygen seed pt K)) leak adv}[
      wins (keyScheme len enc dec secrets allowed adm ht (realKeygen seed pt K))
        w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤
      Pr{let w ← experimentLeak
          (keyScheme len enc dec secrets allowed adm ht (idealKeygen K)) leak adv}[
        wins (keyScheme len enc dec secrets allowed adm ht (idealKeygen K))
          w.1 w.2.1 w.2.2 ∧ P w.2.1] +
      Pr{let w ← swapGame seed K leak adv}[
        SwapHit len enc dec secrets allowed adm ht pt K w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hk : ∀ H : D → Y,
      (keyScheme len enc dec secrets allowed adm ht (realKeygen seed pt K)).keygen H =
        realKeygen seed pt K H := fun _ => rfl
  have hk' : ∀ H : D → Y,
      (keyScheme len enc dec secrets allowed adm ht (idealKeygen K)).keygen H =
        idealKeygen K H := fun _ => rfl
  have hpk : ∀ (kg : (D → Y) → ProbComp ((Fin E → B) × (Fin E → B)))
      (k : (Fin E → B) × (Fin E → B)),
      (keyScheme len enc dec secrets allowed adm ht kg).pk k = k.2 := fun _ _ => rfl
  have h3 : Pr{let w ← swapGame seed K leak adv}[
        wins (Chain.scheme len enc dec secrets allowed adm ht) w.2.1 (K w.2.2.1 w.2.1)
          w.2.2.2 ∧ P (K w.2.2.1 w.2.1)] =
      Pr{let w ← experimentLeak
          (keyScheme len enc dec secrets allowed adm ht (idealKeygen K)) leak adv}[
        wins (keyScheme len enc dec secrets allowed adm ht (idealKeygen K))
          w.1 w.2.1 w.2.2 ∧ P w.2.1] := by
    simp only [swapGame, experimentLeak, hk', hpk, idealKeygen, prEvent_norm,
      wins_keyScheme len enc dec secrets allowed adm ht (idealKeygen K) secrets]
    exact OracleComp.prEvent_bind_const _ _
  calc _ = Pr{let w ← swapGame seed K leak adv}[
          wins (Chain.scheme len enc dec secrets allowed adm ht)
            (swapTable (pt w.1) w.2.2.1 w.2.1) (K w.2.2.1 w.2.1) w.2.2.2 ∧
          P (K w.2.2.1 w.2.1)] := by
        simp only [experimentLeak, swapGame, hk, hpk, realKeygen, prEvent_norm,
          wins_keyScheme len enc dec secrets allowed adm ht (realKeygen seed pt K) secrets]
        rw [prEvent_bind_bind_swap]
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun s => ?_
        rw [prEvent_swapTable (pt s)]
        simp only [key_swapTable pt hpt K hK s]
        rw [prEvent_bind_bind_swap]
    _ ≤ Pr{let w ← swapGame seed K leak adv}[
          (wins (Chain.scheme len enc dec secrets allowed adm ht) w.2.1 (K w.2.2.1 w.2.1)
              w.2.2.2 ∧ P (K w.2.2.1 w.2.1)) ∨
          SwapHit len enc dec secrets allowed adm ht pt K w.1 w.2.1 w.2.2.1 w.2.2.2] := by
        refine prEvent_mono_of_support _ _ _ fun w _ h => ?_
        by_cases hh : SwapHit len enc dec secrets allowed adm ht pt K w.1 w.2.1 w.2.2.1 w.2.2.2
        · exact Or.inr hh
        · exact Or.inl ⟨(wins_swapTable len dec secrets allowed adm ht (pt w.1) (hsep w.1) _ _ _
            _ fun j hj => hh ⟨j, hj⟩).mp h.1, h.2⟩
    _ ≤ _ := prEvent_or_le _ _ _
    _ = _ := by rw [h3]

omit [DecidableEq B] in
/-- An event of the key alone has the same probability under the two key generations. -/
theorem keyEvent_eq (hpt : ∀ s, Function.Injective (pt s))
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B)) (hK : ∀ u, ReadsOff pt (K u))
    (R : (Fin E → B) × (Fin E → B) → Prop) :
    Pr{let H ← $ᵗ (D → Y); let k ← realKeygen seed pt K H}[R k] =
      Pr{let H ← $ᵗ (D → Y); let k ← idealKeygen K H}[R k] := by
  simp only [realKeygen, idealKeygen, prEvent_norm]
  rw [prEvent_bind_map_swap]
  refine (CommitReveal.prEvent_bind_congr' _ _ (fun _ => _) fun s => ?_).trans
    (OracleComp.prEvent_bind_const _ _)
  have h := prEvent_swapTable (pt s) fun H => pure (R (K (fun j => H (pt s j)) H))
  simp only [key_swapTable pt hpt K hK s, prEvent_norm] at h
  rw [h, prEvent_bind_map_swap]

/-- The adversary queries a point of the seed with probability at most `Q·κ`. -/
theorem hit_le (hpt : Function.Injective (Function.uncurry pt)) (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ)
    (K : (J → Y) → (D → Y) → (Fin E → B) × (Fin E → B))
    (leak : (Fin E → B) × (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← swapGame seed K leak adv}[
      SwapHit len enc dec secrets allowed adm ht pt K w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  simp only [swapGame, SwapHit, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun u _ => ?_
  rw [prEvent_bind_map_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
  refine (Lemmas.prEvent_pt_mem_le seed pt hpt κ hκ _).trans ?_
  gcongr
  exact_mod_cast Lemmas.queries_length _ _ _ _ _ _ (hQ _ a ha)

end Fav

end Introspection.Malleable.Chain
