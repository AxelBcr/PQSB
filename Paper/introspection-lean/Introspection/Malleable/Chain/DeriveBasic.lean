import Introspection.Malleable.Chain.FavBasic

/-! Seed derivation, for keys of any type: the definitions that the KDF steps share.

    A key is derived from a seed `s ← seed` by reading the oracle `H : D → Y` at the points
    `pt s j` of the items `j : J` of the seed and handing the answers to a derivation `K`
    (`realGen`): the key is `K (fun j => H (pt s j)) H`. The ideal key generation hands `K`
    independent uniform answers instead (`idealGen`). The two games differ only when the
    adversary queries a point `pt s j` of the drawn seed (`SwapHit`, in `swapGame`).

    Generic. Nothing here fixes the key type `Kt`, the seed type `S`, the item type `J`, the
    point map `pt` or the derivation `K`. `K` reads the oracle only off the points of the seeds
    (`Fav.ReadsOff pt (K u)`) and may read the answers through any function of them (it may
    truncate them, for instance); the points `pt s j` are distinct for distinct `(s, j)` and
    never a chain point. The key reaches the game through `core : Kt → (Fin E → B) × (Fin E → B)`
    (the chain key: the secrets and their commitments) and `leak : Kt → Λ`. This is where the
    models that are still to come are meant to plug in: the seed and the root of 64 bytes of
    the code are a further instance of `swap_le` and `hit_le` (`Chain/DeriveSwap.lean`,
    `Chain/DeriveHit.lean`), with their own `Kt`, `pt` and `K`; a statement with a PRF in place
    of the random oracle is meant to reuse `coreScheme`, `realGen`, `idealGen` and `swapGame`,
    with a PRF advantage in place of `SwapHit`. None of that is proved here.

    Instances. The KDF of `Chain/KdfBasic.lean`: one key type, the items `Fin E`
    (`Kdf.swap_le` and `Kdf.kdfHit_le`, in `Chain/KdfDerive.lean`). The Favilla KEY
    (`Chain/FavKeyBasic.lean`): a vault, three steps (the words, the seed, the root).

    * `coreScheme`: the chain scheme for keys that carry more than a chain key (the vault
      carries the values of the items other than its scalar items). Its distribution of the
      secrets is never read; a win against it is a win against the chain scheme on the chain
      key (`wins_coreScheme`).
    * `realGen`, `idealGen`, `swapGame`, `SwapHit`: the two key generations, the game after
      the step, and the event that makes the games differ.

    The file imports `Chain/FavBasic.lean` for `Fav.ReadsOff`, `Fav.draw`, `Fav.walk_congr` and
    `Fav.pkOf_congr`, which are not specific to Favilla. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec

namespace Derive
open Fav

/-! ## Keys with more than a chain key -/

section core
variable {Kt B D Y : Type} {E t : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) [DecidableEq B] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The chain scheme for keys `k : Kt` that carry more than a chain key: the key generation is
    `kg`, the commitments are those of the chain key `core k`, and signing, verification and the
    variants are those of `Chain.scheme` on `core k`. Its distribution `secrets` is never
    read. -/
def coreScheme (core : Kt → (Fin E → B) × (Fin E → B)) (kg : (D → Y) → ProbComp Kt) :
    Scheme D Y Kt (Fin E → B) (Sel E) B t where
  keygen := kg
  pk k := (core k).2
  sign H k := (Chain.scheme len enc dec secrets allowed adm ht).sign H (core k)
  allowed := allowed
  verify := (Chain.scheme len enc dec secrets allowed adm ht).verify
  mall := (Chain.scheme len enc dec secrets allowed adm ht).mall
  mall_mono := (Chain.scheme len enc dec secrets allowed adm ht).mall_mono
  mall_empty := (Chain.scheme len enc dec secrets allowed adm ht).mall_empty
  mall_self H k n h := (Chain.scheme len enc dec secrets allowed adm ht).mall_self H (core k) n h

@[simp] theorem coreScheme_keygen (core : Kt → (Fin E → B) × (Fin E → B))
    (kg : (D → Y) → ProbComp Kt) :
    (coreScheme len enc dec secrets allowed adm ht core kg).keygen = kg := rfl

@[simp] theorem coreScheme_pk (core : Kt → (Fin E → B) × (Fin E → B))
    (kg : (D → Y) → ProbComp Kt) (k : Kt) :
    (coreScheme len enc dec secrets allowed adm ht core kg).pk k = (core k).2 := rfl

/-- The scheme runs as the chain scheme on the chain key. -/
theorem run_coreScheme (core : Kt → (Fin E → B) × (Fin E → B)) (kg : (D → Y) → ProbComp Kt)
    (secrets' : ProbComp (Fin E → B)) (H : D → Y) (k : Kt) (a : Tree D Y (Sel E) B t)
    (τ : Requests (Sel E) B t) :
    run (coreScheme len enc dec secrets allowed adm ht core kg) H k a τ =
      run (Chain.scheme len enc dec secrets' allowed adm ht) H (core k) a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

/-- A win against the scheme is a win against the chain scheme on the chain key. -/
theorem wins_coreScheme (core : Kt → (Fin E → B) × (Fin E → B)) (kg : (D → Y) → ProbComp Kt)
    (secrets' : ProbComp (Fin E → B)) (H : D → Y) (k : Kt) (a : Tree D Y (Sel E) B t) :
    wins (coreScheme len enc dec secrets allowed adm ht core kg) H k a ↔
      wins (Chain.scheme len enc dec secrets' allowed adm ht) H (core k) a := by
  unfold wins
  rw [run_coreScheme len enc dec secrets allowed adm ht core kg secrets']
  rfl

end core

/-! ## KDF steps for keys of any type -/

section keygen
variable {S J Kt Λ B D Y : Type} {E t : ℕ}

/-- Key generation that reads the oracle at the points `pt s j` of a seed `s ← seed`. -/
def realGen (seed : ProbComp S) (pt : S → J → D) (K : (J → Y) → (D → Y) → Kt) (H : D → Y) :
    ProbComp Kt := do
  let s ← seed
  return K (fun j => H (pt s j)) H

/-- `realGen` with independent uniform values in place of the answers `H (pt s j)`. -/
noncomputable def idealGen [Fintype J] [SampleableType Y] (K : (J → Y) → (D → Y) → Kt)
    (H : D → Y) : ProbComp Kt := do
  let u ← draw J Y
  return K u H

/-- The game after a KDF step: the seed, the oracle, uniform values `u`, and the tree that the
    adversary draws from the commitments of the chain key `core (K u H)` and the leak of the key
    `K u H`. Only `SwapHit` reads the seed. -/
noncomputable def swapGame [Fintype D] [DecidableEq D] [Fintype J] [SampleableType Y]
    (seed : ProbComp S) (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) :
    ProbComp (S × (D → Y) × (J → Y) × Tree D Y (Sel E) B t) := do
  let s ← seed
  let H ← $ᵗ (D → Y)
  let u ← draw J Y
  let a ← adv ((core (K u H)).2, leak (K u H))
  return (s, H, u, a)

/-- The adversary queries the point `pt s j` of some item under the seed `s`, in the run
    against the oracle `H` and the chain key `core (K u H)`. -/
def SwapHit [DecidableEq B] (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
    (dec : Fin E → ℕ → Y → B) (secrets : ProbComp (Fin E → B))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) (core : Kt → (Fin E → B) × (Fin E → B))
    (pt : S → J → D) (K : (J → Y) → (D → Y) → Kt) (s : S) (H : D → Y) (u : J → Y)
    (a : Tree D Y (Sel E) B t) : Prop :=
  ∃ j, pt s j ∈ queries (Chain.scheme len enc dec secrets allowed adm ht) H (core (K u H)) a
    Requests.empty

end keygen

end Derive

end Introspection.Malleable.Chain
