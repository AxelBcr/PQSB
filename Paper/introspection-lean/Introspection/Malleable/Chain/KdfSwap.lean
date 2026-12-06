import Introspection.Malleable.Chain.KdfBasic

/-! Secrets derived from a seed: the KDF step.

    * `swap_le`: a win with a key in `P` in the leak game against `kdfScheme` has at most
      the probability of a win with a key in `P` in the leak game against `Chain.scheme`
      with the secrets `uSecrets derive`, plus the probability of `KdfHit` in `kdfGame`.

    Proof plan.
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

variable {S Λ B D Y : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (kdfPt : S → Fin E → D) (seed : ProbComp S) (derive : Fin E → Y → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

omit [Fintype D] [SampleableType Y] in
/-- A run that queries no KDF point of the seed wins under `kdfTable` exactly when it wins
    under `H`: the oracles agree on its queries (`kdfTable_of_ne`), and signing,
    verification and the variants read only walks (`walk_kdfTable`). -/
private theorem wins_kdfTable (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b)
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

/-- The KDF step: the game against derived secrets is the game against independent uniform
    answers read through `derive`, unless the adversary queries a KDF point of the seed. -/
theorem swap_le (hkdf : Function.Injective (Function.uncurry kdfPt))
    (hsep : ∀ s i e k b, kdfPt s i ≠ enc e k b) (lam : (Fin E → B) → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t)
    (P : (Fin E → B) × (Fin E → B) → Prop) :
    Pr{let w ← experimentLeak (kdfScheme len enc dec kdfPt seed derive allowed adm ht)
        (fun k => lam k.1) adv}[
      wins (kdfScheme len enc dec kdfPt seed derive allowed adm ht) w.1 w.2.1 w.2.2 ∧
        P w.2.1] ≤
      Pr{let w ← experimentLeak (Chain.scheme len enc dec (uSecrets derive) allowed adm ht)
          (fun k => lam k.1) adv}[
        wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) w.1 w.2.1 w.2.2 ∧
          P w.2.1] +
      Pr{let w ← kdfGame len enc dec seed derive lam adv}[
        KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hk : ∀ H : D → Y, (kdfScheme len enc dec kdfPt seed derive allowed adm ht).keygen H =
      (do let s ← seed; let x := secretsOf derive fun i => H (kdfPt s i)
          return (x, pkOf len enc dec H x)) := fun _ => rfl
  have hk' : ∀ H : D → Y,
      (Chain.scheme len enc dec (uSecrets derive) allowed adm ht).keygen H =
        (do let x ← uSecrets derive; return (x, pkOf len enc dec H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (kdfScheme len enc dec kdfPt seed derive allowed adm ht).pk k = k.2 := fun _ => rfl
  have hpk' : ∀ k : (Fin E → B) × (Fin E → B),
      (Chain.scheme len enc dec (uSecrets derive) allowed adm ht).pk k = k.2 := fun _ => rfl
  have h3 : Pr{let w ← kdfGame len enc dec seed derive lam adv}[
        wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) w.2.1
          (secretsOf derive w.2.2.1, pkOf len enc dec w.2.1 (secretsOf derive w.2.2.1))
          w.2.2.2 ∧
        P (secretsOf derive w.2.2.1, pkOf len enc dec w.2.1 (secretsOf derive w.2.2.1))] =
      Pr{let w ← experimentLeak (Chain.scheme len enc dec (uSecrets derive) allowed adm ht)
          (fun k => lam k.1) adv}[
        wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) w.1 w.2.1 w.2.2 ∧
          P w.2.1] := by
    simp only [kdfGame, experimentLeak, hk', hpk', prEvent_norm]
    simp only [uSecrets, prEvent_norm]
    exact OracleComp.prEvent_bind_const _ _
  calc _ = Pr{let w ← kdfGame len enc dec seed derive lam adv}[
          wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht)
            (kdfTable kdfPt w.1 w.2.2.1 w.2.1)
            (secretsOf derive w.2.2.1, pkOf len enc dec w.2.1 (secretsOf derive w.2.2.1))
            w.2.2.2 ∧
          P (secretsOf derive w.2.2.1, pkOf len enc dec w.2.1 (secretsOf derive w.2.2.1))] := by
        simp only [experimentLeak, kdfGame, hk, hpk, prEvent_norm,
          wins_kdfScheme len enc dec kdfPt seed derive allowed adm ht (uSecrets derive)]
        rw [prEvent_bind_bind_swap]
        refine CommitReveal.prEvent_bind_congr' _ _ _ fun s => ?_
        have hs : Function.Injective (kdfPt s) := fun i j h =>
          congrArg Prod.snd (@hkdf (s, i) (s, j) h)
        rw [prEvent_kdfTable kdfPt s]
        simp only [kdfTable_kdfPt kdfPt hs, pkOf_kdfTable kdfPt dec len hsep]
        rw [prEvent_bind_bind_swap]
    _ ≤ Pr{let w ← kdfGame len enc dec seed derive lam adv}[
          (wins (Chain.scheme len enc dec (uSecrets derive) allowed adm ht) w.2.1
              (secretsOf derive w.2.2.1, pkOf len enc dec w.2.1 (secretsOf derive w.2.2.1))
              w.2.2.2 ∧
            P (secretsOf derive w.2.2.1, pkOf len enc dec w.2.1 (secretsOf derive w.2.2.1))) ∨
          KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
        refine prEvent_mono_of_support _ _ _ fun w _ h => ?_
        by_cases hh : KdfHit len enc dec kdfPt derive allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2
        · exact Or.inr hh
        · exact Or.inl ⟨(wins_kdfTable len enc dec kdfPt allowed adm ht hsep _ _ _ _ _ _
            fun i hi => hh ⟨i, hi⟩).mp h.1, h.2⟩
    _ ≤ _ := prEvent_or_le _ _ _
    _ = _ := by rw [h3]

end Kdf

end Introspection.Malleable.Chain
