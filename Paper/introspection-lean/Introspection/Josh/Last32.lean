import Introspection.PQSB.Layout

/-! A 32-byte last link needs a new disjointness argument (A5.3 of the reply to issue 7).

    The chain theorems take the layout through `Shaped` (`PQSB/Layout.lean`): inner links are
    SHA256 and the last link of every chain is RIPEMD160 or SHA1. `hdisj_links_of` then says that
    a last link (20 bytes) never equals an inner link (32 bytes), by the lengths
    (`length_read_of_ne`, `length_read_sha256`); `hdisj_of` adds that no secret has 20 bytes.

    A SHA256-shaped layout, whose last links are SHA256 too (32-byte commitments), fails exactly
    there, and nowhere else is looked at:

    * `not_shaped_of_last_sha256`: the layout is not `Shaped`; the hypothesis that fails is the
      second half of `Shaped`, `tag e (len e - 1) ≠ .sha256`.
    * `last32_links_not_disjoint`: for the layout whose links are all SHA256, with a chain of two
      links or more, the conclusion of `hdisj_links_of` is false: a last link and an inner link of
      the same entry read the same answer to the same digest. The 20-byte versus 32-byte
      distinction is what `hdisj_links_of` uses, and with 32 bytes everywhere it is gone: no
      proof of it can stay as it is.
    * `read_sha256_surj`: every 32-byte string is a SHA256 digest of some answer. So `hdisj_of`'s
      second half cannot be recovered by replacing "no secret has 20 bytes" with "no secret has
      32 bytes": the list secrets of PQSB-legacy have 32 bytes (`legSuppB`), and each of them is
      the digest `read .sha256 y` of an answer `y` (`last32_hits_secret`).

    What is not shown: that a new argument exists (an independent tag, a domain-separated link),
    or that the rest of the chain theorems carries over to 32-byte pushes. -/
namespace Introspection.Josh
open Introspection.PQSB

/-- The layout whose links are all SHA256 (32-byte commitments). -/
def allSha256 {E : ℕ} (_ : Fin E) (_ : ℕ) : Tag := .sha256

/-- A layout with a SHA256 last link is not `Shaped`: the failing hypothesis is
    `tag e (len e - 1) ≠ .sha256`. -/
theorem not_shaped_of_last_sha256 {E : ℕ} {len : Fin E → ℕ} {tag : Fin E → ℕ → Tag} (e : Fin E)
    (h : tag e (len e - 1) = .sha256) : ¬ Shaped len tag :=
  fun hs => (hs e).2 h

/-- The all-SHA256 layout is not `Shaped`, whatever its lengths. -/
theorem allSha256_not_shaped {E : ℕ} (len : Fin E → ℕ) (e : Fin E) :
    ¬ Shaped len (allSha256 (E := E)) :=
  not_shaped_of_last_sha256 e rfl

/-- The inner links of the all-SHA256 layout still satisfy the first half of `Shaped`: only the
    last link is at fault. -/
theorem allSha256_inner {E : ℕ} (len : Fin E → ℕ) :
    ∀ e, ∀ k, k + 1 < len e → allSha256 (E := E) e k = .sha256 := fun _ _ _ => rfl

/-- The conclusion of `hdisj_links_of` is false for the all-SHA256 layout when an entry has two
    links or more: its last link and its first link read the same answer to the same digest. -/
theorem last32_links_not_disjoint {E : ℕ} (len : Fin E → ℕ) (e : Fin E) (h2 : 2 ≤ len e) :
    ¬ ∀ e e' j y y', j + 1 < len e' →
        dec (allSha256 (E := E)) e (len e - 1) y ≠ dec (allSha256 (E := E)) e' j y' := by
  intro H
  exact H e e 0 (fun _ => 0) (fun _ => 0) (by omega) rfl

/-- Every 32-byte string is a SHA256 digest of some answer. -/
theorem read_sha256_surj (b : Bytes) (hb : b.val.length = 32) : ∃ y, read .sha256 y = b := by
  refine ⟨fun i => b.val.getD i 0, Subtype.ext ?_⟩
  show List.ofFn (fun i : Fin 32 => b.val.getD i 0) = b.val
  refine List.ext_getElem (by simp [hb]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- With a SHA256 last link, a 32-byte secret is the digest that the last link reads from some
    answer, so the second half of `hdisj_of` cannot hold for secrets of 32 bytes. -/
theorem last32_hits_secret {E : ℕ} {len : Fin E → ℕ} {tag : Fin E → ℕ → Tag} (e : Fin E)
    (h : tag e (len e - 1) = .sha256) (x : Bytes) (hx : x.val.length = 32) :
    ∃ y, dec tag e (len e - 1) y = x := by
  simp only [dec, h]
  exact read_sha256_surj x hx

end Introspection.Josh
