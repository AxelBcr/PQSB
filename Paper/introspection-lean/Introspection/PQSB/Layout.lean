import Introspection.PQSB.Bytes

/-! The PQSB layouts as hash chains (`Chain.scheme` with `B = Bytes`,
    `D = Point`, `Y = Answer`).

    Link `k` of entry `e` hashes with the function `tag e k`:
    `enc e k b = (tag e k, b)`, and `dec e k` reads the answer as the digest of
    that function (`read`): SHA256 as its 32 bytes, RIPEMD160 and SHA1 as the first
    20. `OP_HASH160` is SHA256 then RIPEMD160, two links.

    * PQSB-legacy (`qsb2/legacy_four.py`): `S` scalar entries, then `K` list
      entries. A scalar entry commits to `SHA1(Σ)`, one link; a list entry to
      `HASH160(SHA256(x)) = RIPEMD160(SHA256(SHA256(x)))`, three links, and
      repetitions 1, 2 and 3 open it at depths 0, 1 and 2. `L = 3`.
    * PQSB-segwit (`qsb2/p2wsh.py`): `E` entries, each committing to
      `HASH160(Σ)`, two links; positions open depth 0, pins depth 1. `L = 2`.

    Both are `Shaped`: inner links are SHA256 and last links RIPEMD160 or SHA1.
    That gives the hypotheses of the chain theorems: `enc_coh` (`hcoh`),
    `hinj_of` (`hinj`), `hfib` with `F = 2^96`, and `hdisj_of` (`hdisj`, its
    second half given that no secret has 20 bytes); `legacy_hL`, `legacy_hlen`,
    `segwit_hL`, `segwit_hlen` give `hL` and `hlen`. -/
namespace Introspection.PQSB
open OracleComp

/-- The first 20 bytes of an answer: a RIPEMD160 or SHA1 digest. -/
def first20 (y : Answer) : Bytes :=
  ⟨List.ofFn fun i : Fin 20 => y (Fin.castLE (by decide) i), by simp⟩

/-- How a link reads the answer of its hash function. -/
def read : Tag → Answer → Bytes
  | .sha256, y => ⟨List.ofFn y, by simp⟩
  | .ripemd160, y => first20 y
  | .sha1, y => first20 y

theorem length_read_sha256 (y : Answer) : (read .sha256 y).val.length = 32 := by
  simp [read]

theorem length_read_of_ne {t : Tag} (ht : t ≠ .sha256) (y : Answer) :
    (read t y).val.length = 20 := by
  cases t <;> simp_all [read, first20]

theorem read_sha256_injective : Function.Injective (read .sha256) :=
  fun _ _ h => List.ofFn_injective (congrArg Subtype.val h)

/-- An answer read as a digest has fibres of at most `2^96` answers: one for
    SHA256, `256^12` for a 20-byte digest. -/
theorem card_fibre_read_le (t : Tag) (c : Bytes) :
    (Finset.univ.filter fun y => read t y = c).card ≤ 2 ^ 96 := by
  rw [← Fintype.card_subtype]
  by_cases ht : t = .sha256
  · subst ht
    refine (Fintype.card_le_one_iff.mpr fun y y' => ?_).trans Nat.one_le_two_pow
    exact Subtype.ext (read_sha256_injective (y.2.trans y'.2.symm))
  · have hr : ∀ y, read t y = first20 y := fun y => by cases t <;> simp_all [read]
    have h := Fintype.card_le_of_injective
      (fun y : {y // read t y = c} => fun i : Fin 12 => y.1 (Fin.natAdd 20 i)) ?_
    · simpa using h
    intro y y' heq
    have h20 : (fun i : Fin 20 => y.1 (Fin.castLE (by decide) i)) =
        fun i => y'.1 (Fin.castLE (by decide) i) :=
      List.ofFn_injective (congrArg Subtype.val ((hr y.1).symm.trans (y.2.trans
        (y'.2.symm.trans (hr y'.1)))))
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : (i : ℕ) < 20
    · simpa using congrFun h20 ⟨i, hi⟩
    · simpa [Fin.natAdd, show 20 + (i - 20) = (i : ℕ) by omega] using
        congrFun heq ⟨i - 20, by omega⟩

variable {E : ℕ}

/-- Link `k` of entry `e` hashes `b` as the point `(tag e k, b)`. -/
def enc (tag : Fin E → ℕ → Tag) (e : Fin E) (k : ℕ) (b : Bytes) : Point := (tag e k, b)

/-- Link `k` of entry `e` reads the answer as a digest of `tag e k`. -/
def dec (tag : Fin E → ℕ → Tag) (e : Fin E) (k : ℕ) : Answer → Bytes := read (tag e k)

/-- `hcoh`: a point fixes its input and how its answer is read. -/
theorem enc_coh (tag : Fin E → ℕ → Tag) : ∀ e k b e' k' b', enc tag e k b = enc tag e' k' b' →
    b = b' ∧ dec tag e k = dec tag e' k' := by
  intro e k b e' k' b' h
  simp only [enc, Prod.mk.injEq] at h
  exact ⟨h.2, by simp only [dec, h.1]⟩

/-- `hfib` with `F = 2^96`. -/
theorem hfib (len : Fin E → ℕ) (tag : Fin E → ℕ → Tag) : ∀ e k c, k < len e →
    (Finset.univ.filter fun y => dec tag e k y = c).card ≤ 2 ^ 96 :=
  fun e k c _ => card_fibre_read_le (tag e k) c

/-- Inner links are SHA256; the last link of every chain is RIPEMD160 or SHA1. -/
def Shaped (len : Fin E → ℕ) (tag : Fin E → ℕ → Tag) : Prop :=
  ∀ e, (∀ k, k + 1 < len e → tag e k = .sha256) ∧ tag e (len e - 1) ≠ .sha256

section shaped
variable {len : Fin E → ℕ} {tag : Fin E → ℕ → Tag}

/-- `hinj`: inner links read the answer injectively. -/
theorem hinj_of (h : Shaped len tag) :
    ∀ e k, k + 1 < len e → Function.Injective (dec tag e k) := by
  intro e k hk
  simp only [dec, (h e).1 k hk]
  exact read_sha256_injective

/-- A last link gives 20 bytes, an inner link 32. -/
theorem hdisj_links_of (h : Shaped len tag) :
    ∀ e e' j y y', j + 1 < len e' → dec tag e (len e - 1) y ≠ dec tag e' j y' := by
  intro e e' j y y' hj heq
  have h1 := length_read_of_ne (h e).2 y
  have h2 := length_read_sha256 y'
  rw [← (h e').1 j hj] at h2
  simp only [dec] at heq
  rw [heq, h2] at h1
  exact absurd h1 (by decide)

/-- `hdisj`, when no secret has 20 bytes. -/
theorem hdisj_of (h : Shaped len tag) (secrets : ProbComp (Fin E → Bytes))
    (h20 : ∀ x ∈ support secrets, ∀ e, (x e).val.length ≠ 20) :
    (∀ e e' j y y', j + 1 < len e' → dec tag e (len e - 1) y ≠ dec tag e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec tag e (len e - 1) y ≠ x e' := by
  refine ⟨hdisj_links_of h, fun x hx e e' y heq => h20 x hx e' ?_⟩
  rw [← heq]
  exact length_read_of_ne (h e).2 y

end shaped

/-! ## PQSB-legacy -/

section legacy
variable (S K : ℕ)

/-- A scalar entry has one link, a list entry three. -/
def legacyLen (e : Fin (S + K)) : ℕ := if (e : ℕ) < S then 1 else 3

/-- A scalar entry hashes with SHA1; a list entry with SHA256, SHA256, RIPEMD160. -/
def legacyTag (e : Fin (S + K)) (k : ℕ) : Tag :=
  if (e : ℕ) < S then .sha1 else if k < 2 then .sha256 else .ripemd160

theorem legacy_hL : ∀ e, legacyLen S K e ≤ 3 := by
  intro e; unfold legacyLen; split_ifs <;> omega

theorem legacy_hlen : ∀ e, 1 ≤ legacyLen S K e := by
  intro e; unfold legacyLen; split_ifs <;> omega

theorem legacy_shaped : Shaped (legacyLen S K) (legacyTag S K) := by
  intro e
  unfold legacyLen legacyTag
  by_cases he : (e : ℕ) < S
  · simp [he]
  · simp only [he, ↓reduceIte]
    exact ⟨fun k hk => by simp [show k < 2 by omega], by simp⟩

end legacy

/-! ## PQSB-segwit -/

/-- Every entry has two links. -/
def segwitLen (_ : Fin E) : ℕ := 2

/-- Every entry hashes with SHA256, then RIPEMD160. -/
def segwitTag (_ : Fin E) (k : ℕ) : Tag := if k = 0 then .sha256 else .ripemd160

theorem segwit_hL : ∀ e : Fin E, segwitLen e ≤ 2 := fun _ => le_rfl

theorem segwit_hlen : ∀ e : Fin E, 1 ≤ segwitLen e := fun _ => by simp [segwitLen]

theorem segwit_shaped : Shaped (segwitLen (E := E)) segwitTag := by
  intro e
  refine ⟨fun k hk => ?_, by simp [segwitLen, segwitTag]⟩
  simp only [segwitLen] at hk
  simp [segwitTag, show k = 0 by omega]

end Introspection.PQSB
