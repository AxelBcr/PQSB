import Introspection.PQSB.Layout
import Introspection.Malleable.Chain.AliasBasic

/-! The alias openings of PQSB-legacy.

    The scalar check of repetitions 1 to 3 of the PQSB-legacy script can select a list
    commitment `C_e` (`legacy_four.py`, `_select_scalar`), and then accepts any `Σ` with
    `SHA1(Σ) = C_e`. In the model, a list entry `e` (`S ≤ e`) has the alias
    `legacyAlias`: the point `(sha1, b)` of the value `b`, read as the first 20 bytes of
    the answer, the reading of the last link (RIPEMD160) of `e`. A scalar entry has no alias:
    its own opening is already `SHA1(Σ)`.

    `legacy_aliasOK` checks the hypotheses `AliasOK` of the chain theorems. The alias reads
    as the last link of a list entry (`dec_last`: both are `first20`). The only programmed
    points with the tag `sha1` are the secrets of the scalar entries, the first (and only)
    link of a one-link chain: a programmed point that equals an alias point is such a
    secret, the link of a scalar entry `e' < S ≤ e`, read through `first20` as the alias
    reads (`prog`). -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain

section legacy
variable (S K : ℕ)

/-- The alias of PQSB-legacy: a list entry also opens with a value `b` whose SHA1 point
    `(sha1, b)` is read as the first 20 bytes of the answer. -/
def legacyAlias : Alias (S + K) Bytes Point Answer where
  has e := decide (S ≤ (e : ℕ))
  enc _ b := (Tag.sha1, b)
  dec _ := first20

/-- The pair of the script: a list entry `e` and a value `σ` whose SHA1 point is read as the
    commitment of `e` (`SHA1(σ) = C_e`) is an alias opening of `e`, at the depth `len e`
    of its commitment. -/
theorem legacy_aliasOpen (H : Point → Answer) (p : Fin (S + K) → Bytes) (e : Fin (S + K))
    (he : S ≤ (e : ℕ)) (σ : Bytes) (h : first20 (H (Tag.sha1, σ)) = p e) :
    AliasOpen (legacyLen S K) (legacyAlias S K) H p (e, legacyLen S K e) σ :=
  ⟨rfl, by simpa [legacyAlias] using he, h⟩

/-- The hypotheses of the chain theorems about the alias hold for PQSB-legacy. -/
theorem legacy_aliasOK :
    AliasOK (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) (legacyAlias S K) where
  dec_last := by
    intro e he
    have hS : S ≤ (e : ℕ) := by simpa [legacyAlias] using he
    have h1 : ¬ (e : ℕ) < S := by omega
    funext y
    simp [legacyAlias, dec, read, legacyTag, legacyLen, h1]
  prog := by
    intro e he b e' k b' hk h
    have hS : S ≤ (e : ℕ) := by simpa [legacyAlias] using he
    simp only [legacyAlias, enc, Prod.mk.injEq] at h
    obtain ⟨h1, -⟩ := h
    by_cases he' : (e' : ℕ) < S
    · have hlen : legacyLen S K e' = 1 := by simp [legacyLen, he']
      have hk0 : k = 0 := by rw [hlen] at hk; omega
      subst hk0
      refine ⟨rfl, ?_, ?_⟩
      · funext y
        simp [dec, legacyTag, he', read, legacyAlias]
      · rintro ⟨h, -⟩
        have := congrArg Fin.val h
        omega
    · exfalso
      simp only [legacyTag, he', ↓reduceIte] at h1
      split_ifs at h1

end legacy

end Introspection.PQSB
