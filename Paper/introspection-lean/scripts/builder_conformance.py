"""Compare the repo's Python key builders with the Lean model of them that the at-rest theorems use, key by key.

The builders. legacy_four.Lock.generate (legacy_four.py lines 84-109) at every level of legacy_four.LEVELS, and
p2wsh_pins.PinLock.generate and p2wsh_tags.TagLock.generate at every level of p2wsh_pins.LEVELS and
p2wsh_tags.LEVELS, which draw their secrets in p2wsh.Lock.generate (p2wsh.py lines 47-57) and which their user
runs again while check_setup refuses the key. They run unedited, in this process. A tap (class Tap) swaps the
names `secrets`, `os` and `hashlib` inside the qsb2 modules for stand-ins for the length of one run and puts the
real ones back. The stand-in generator is seeded, so a case can be replayed; every draw (cell shuffle, offset,
list secret, ordinary key) and every hash (name, input, output) is recorded; and a rig changes a draw or an
answer of a hash at a numbered call, the way an oracle is changed at a point (a rigged hash stays changed at its
input for the rest of the run, so the oracle of a run is one function). From the record the harness rebuilds
what each entry drew. PQSB-legacy: the draws in order, each entry's refused draws and the one it kept (the
loops of legacy_four.py lines 93-108, grouped by the rule `not is_strict_der(h) and h not in seen`, then
checked against the lock that generate returned). SegWit: each attempt of the user's loop, the refused ones
included (a refused key is read at check_setup, which sees it before it refuses). The harness stops with
an error (exit code 2) if its rebuilt record does not match the lock, so a comparison never rests on a guess.

The model. Lean evaluates, with `lake env lean --run` on a scratch file of the WSL build tree (deleted
afterwards), the definitions that the theorems are about, on the keys and draws of Python:
  * Introspection/PQSB/Sampling.lean: curveOrder, lo, hi, width, freeWidth, scalar (the cells), segwitF and
    legacyF (the secrets: the form that segwitKeyOk_of_support, AlphaKey.lean, and legacySignOk_of_support,
    GammaKey.lean, derive for a key of the builder); Der.lean: opening, isStrictDer, Dset; Layout.lean:
    enc, dec, segwitLen, segwitTag, legacyLen, legacyTag; Chain/Basic.lean: walk, pkOf; pqsb-lean
    PQSB/DER.lean: Lmax.
  * The builders' rules: Redraw.Rej and Redraw.Accepts (RedrawBasic.lean; Redraw.sel is the key of
    Redraw.deployedKey), Unbounded.scanUpTo (RealBasic.lean: the loop of legacy_four.py read from a table of
    draws, the model of Unbounded.redrawFuel), and Function.Injective on the commitments (Scheme.withRetry
    and Unbounded.rerunFuel of segwit_at_rest_real_wide).
  * Decision procedures written in the scratch file, each with a proof that it decides the proposition, as in
    pqv_conformance.py: inDset (mem_Dset_iff: membership of the noncomputable Dset); acceptsB over arrays of
    commitments (acceptsB_iff, lookup_eq: Redraw.Accepts Dset com J); sel_eq_of_accepts (a run of the builder
    is Redraw.sel) and legacy_scan_of_accepts (for such a run Unbounded.scanUpTo keeps the draws that Python
    kept); segSuppB (segSuppB_sound; segSupp_iff when the scalars are below 2^256 and the offsets below
    the width: it then decides exactly whether the secrets are `segwitF Lw a j (r j)` for a cell order a and
    offsets r); legSuppB (legSuppB_sound, legSupp_iff: the same for `legacyF`, with the cells kept abstract
    as in legacy_at_rest); segwit_support_oneShot and legacy_support_oneShot (through mem_support_oneShot_of),
    which turn an accepted key into a possible output of Redraw.oneShot aux (segwitF Lw) and of
    Redraw.oneShot aux (legacyF Lw n cell), the key generators of segwit_at_rest_real_wide and
    legacy_at_rest_script_real, for every aux and cell that can return the cells of the draws. The log lists
    the axioms of all these theorems.
The oracle H is a table that Python fills: every hash of the run, answered as the run answered it (SHA256 as
its 32 bytes, RIPEMD160 and SHA1 as 20 bytes padded to 32). A point that Python never hashed answers zero, so
a chain that Lean walks differently from the builder shows as a different commitment. The model is the random
oracle model: nothing here tests SHA256, RIPEMD160 or SHA1.

Compared, level by level (the names of the rows of the log):
  numbers          Lean's Lmax (maxD - 28), curveOrder, lo, hi, width n and freeWidth n against
                   predicate.bounds(max D)[1] (predicate.py line 25), ecc.N, and the free part that the builder
                   gave secrets.randbelow (legacy_four.py line 100, p2wsh.py line 56).
  counts           the hypotheses of the theorems on this key: 2^200 <= freeWidth (the test of legacy_four.py
                   line 95 and p2wsh.py line 54), 9 <= S + K <= 400 (legacy_at_rest_script_real),
                   4 <= E <= 126 and h + c <= E (segwit_at_rest_real_wide, tags_lock_at_rest_real),
                   4 <= E <= 110 and c <= h (segwit_lock_at_rest_any_real), Lmax (D_i - 28) <= Lw (hL of
                   legacySignOk_of_support).
  vectors          PQSB-legacy: the free part of every vector, at the size Ns[i] of the vector, is the
                   bound of its draws (hn), and the scalars of one vector are in distinct cells (hcell).
  scalar           scalar Lw n c o is the scalar s of the draw, for the cell c that the shuffle gave and the
                   offset o that randbelow returned (s = lo + c width + o).
  opening          opening s is the bytes that ecc.der(predicate.r, s) made.
  support          the secrets are in the support of the sampler: each scalar is in the cell of its draw (the
                   cell and the offset that Lean computes from the scalar are Python's), its offset is below
                   the free part, the cells are a permutation (SegWit) or the draws of an entry are all in one
                   cell (PQSB-legacy, where Lean leaves the cells abstract, as legacy_at_rest does), the list
                   secrets have 32 bytes. Every draw is checked, the refused ones too.
  windows          the acceptance windows of the scalars are apart (the hypotheses of accSet_disjoint and
                   window_self_disjoint) exactly when Python's check_setup does not refuse for overlapping
                   windows (p2wsh.py line 72, legacy_four.py line 248).
  draw commitment  PQSB-legacy: Lean's walk of a draw's secret along its chain (SHA1; or SHA256, SHA256,
                   RIPEMD160) under the oracle is the digest that the loop tested.
  strict DER       Dset membership of that commitment is is_strict_der(h) (script.py line 135).
  repeat           the commitment equals the commitment kept for an earlier entry exactly when `h in seen`.
  run              the draws that Python kept are a run of the builder: Redraw.Accepts (every earlier
                   draw of an entry refused, the kept one not), so Redraw.sel and Unbounded.scanUpTo keep them.
  commitment       Lean's pkOf on the kept secrets is the commitments of the lock (scoms and coms; coms).
  tag              Lean's chain value at depth 1 is the lock's tag (p2wsh_pins.py line 134,
                   p2wsh_tags.py line 244).
  refusal          Lean's Function.Injective on the commitments is the refusal of check_setup for equal
                   commitments (p2wsh.py line 69): every attempt, and so the rerun of the user.
  expected         the rigs fired and Python took the branch that the case plans (the attempts, the draws
                   refused as strict DER or as repeats, the message of the refusal).
Besides the rows: the strict DER corpus (random 20-byte strings, strings laid out as a signature with
random contents and the same with one byte at an edge value, the lookalikes that break one rule of BIP 66 each:
Dset membership against is_strict_der, one by one); the test of the free part at its edge (n = 126 passes and
n = 127 is refused at D = 59: generate against 2^200 <= freeWidth); and controls: corrupted copies of a record
(a secret, a commitment, a tag, a cell, an offset, a bound, a flag, a kept draw) that the named comparison
must catch, so that a row that says `same` could have said otherwise.

Cases, for every level: random keys (--seeds, default 10, from --rng), three fixed rng seeds, and rigged
cases that force each refusal. PQSB-legacy: strict DER at scalar and list draws; equal commitments among
scalar and list draws (a repeat of an earlier kept commitment, across the two kinds too); strict DER
lookalikes, which are kept; eight refusals of one entry; two secrets outside their cell, as negative controls
(an offset one past the free part, which Lean must put outside the support, exactly: the hypotheses of
segSupp_iff and legSupp_iff hold; and an offset in the next cell, where the cell that Lean computes from the
scalar is not the cell of the draw: SegWit, outside the support; PQSB-legacy, still inside it at rest, as the
model leaves the cells abstract, but two scalars of one vector share a cell and hcell fails); and the
constructor of the lock (check_setup) on rigged hashes: equal commitments, a commitment that reads as strict
DER, lookalikes. SegWit: equal commitments (entries 5 and 9, the first and the last, adjacent, three at once
and a second refused key), commitments that are equal but for the last byte (kept), and the same two offsets
outside the cell.

Not compared. The ordinary co-signature key (the last draw, legacy_four.py line 109, p2wsh.py line 57) and its
public key: Lean's lock takes them as an argument. The lock scripts and witnesses (script_bytes.py). The
quality of the random sources: the taps replace them by a seeded generator, and the model is uniform by
definition; the law of the cell shuffles is any law in the theorems. The order of the shuffles against the
draws (AtRestReal.lean): the harness sees that each vector is shuffled just before its draws, Lean draws all the
shuffles first, and that the law of the key is the same is an argument on paper. The list loop `while len(xs) <
K` (one loop for the K list secrets): its draws are grouped entry by entry, as Lean's one loop for each entry.
The other refusals of check_setup (a scalar outside its range, more than 201 operations, a script of more
than 10,000 bytes): they are not in the at-rest model, and never fire on a key of the sampler: no random
key was refused. Python's check_setup accepts a key whose scalar is one past its free part (a negative
control below): the sampler never makes it, check_setup tests window separation, not the cells. The bounds
themselves (arithmetic of the theorems). Sizes the builders cannot make at a level.

Lean runs in WSL on the build tree of check.sh, which must hold the built Introspection.PQSB.AtRestReal and
Introspection.Malleable.Chain.RealScan (check.sh on those files with --build); the script compares the sources
that it uses with the build tree's, line ends aside, and warns when they differ. WSL needs systemd-run
for the memory cap, as in pqv_conformance.py. At most two Lean jobs run at once on the machine: this script takes
one of /tmp/pqsb-lean.1.lock and /tmp/pqsb-lean.2.lock (--lock) and runs one Lean job at a time. The output is also written to
builder_conformance.log next to the script. Exit code: 0 when every comparison agrees, 1 when one differs, 2 when
the harness or Lean fails.

The default run (every level, 10 random keys a level) took about 4 minutes (248 s) on the machine of the log:
168 PQSB-legacy keys (59,376 secrets, 59,495 draws; 148 s of Lean on 19 MB of data), 260 keys of each SegWit
builder (43 s and 50 s of Lean), and 806,893 comparisons that all agreed. A run is replayed with the --rng
that its first line prints.

    python Paper/introspection-lean/scripts/builder_conformance.py [--seeds 10] [--rng N]
        [--builders legacy pins tags] [--levels 64 92 ...] [--lock 1|2] [--log PATH]
"""
import argparse
import contextlib
import copy
import hashlib
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[3]            # the checkout: Paper/introspection-lean/scripts/this file
sys.path.insert(0, str(ROOT / 'pqai-btc-everything' / 'implementation-app'))
from qsb2 import ecc, legacy_four, p2wsh, p2wsh_pins, p2wsh_tags, predicate as pr, script  # noqa: E402

LEAN_DIR = ROOT / 'Paper' / 'introspection-lean'
BUILD = '~/pqsb-build/introspection-lean'                      # the WSL build tree of check.sh
GEN = '.builder_conformance.%d' % os.getpid()                  # scratch directory in it, one for each run
MODEL = ['Introspection/PQSB/AtRest.lean', 'Introspection/PQSB/AtRestReal.lean',
         'Introspection/PQSB/Sampling.lean', 'Introspection/PQSB/Layout.lean',
         'Introspection/PQSB/Der.lean', 'Introspection/PQSB/Bytes.lean',
         'Introspection/Malleable/Chain/Basic.lean', 'Introspection/Malleable/Chain/RedrawBasic.lean',
         'Introspection/Malleable/Chain/RedrawSelect.lean', 'Introspection/Malleable/Chain/RealBasic.lean',
         'Introspection/Malleable/Chain/RealScan.lean']

N = ecc.N
LOG = pathlib.Path(__file__).with_name('builder_conformance.log')

LEAN = r'''
import Introspection.PQSB.AtRestReal
import Introspection.Malleable.Chain.RealScan
import PQSB.DER
import Std.Data.HashMap

/-! Scratch file of scripts/builder_conformance.py: the builder model of the at-rest theorems on
    the keys of the Python builders, read from a data file. -/
open Introspection.PQSB Introspection.Malleable Introspection.Malleable.Chain

/-! ## Strict DER: `Dset` -/

/-- The computable test of membership of `Dset`: the 20-byte strings that read as strict DER. -/
def inDset (b : Bytes) : Bool := b.val.length == 20 && isStrictDer b.val

theorem mem_Dset_iff (b : Bytes) : b ∈ Dset ↔ inDset b = true := by
  simp [Dset, inDset]

/-! ## PQSB-legacy: the refusal rule and the selection -/

/-- `Redraw.Rej Dset com J i j` decided. -/
def rejB {E T : ℕ} (com : Fin E → Fin (T + 1) → Bytes) (J : Fin E → Fin (T + 1)) (i : Fin E)
    (j : Fin (T + 1)) : Bool :=
  inDset (com i j) || (List.finRange E).any fun i' => decide (i' < i) && decide (com i j = com i' (J i'))

theorem rejB_iff {E T : ℕ} (com : Fin E → Fin (T + 1) → Bytes) (J : Fin E → Fin (T + 1)) (i : Fin E)
    (j : Fin (T + 1)) : rejB com J i j = true ↔ Redraw.Rej Dset com J i j := by
  simp [rejB, Redraw.Rej, mem_Dset_iff]

/-- `Redraw.Accepts Dset com J` decided: `J` is a run of the builder. -/
def acceptsB {E T : ℕ} (com : Fin E → Fin (T + 1) → Bytes) (J : Fin E → Fin (T + 1)) : Bool :=
  (List.finRange E).all fun i =>
    (List.finRange (T + 1)).all (fun j => !decide (j < J i) || rejB com J i j) && !rejB com J i (J i)

theorem acceptsB_iff {E T : ℕ} (com : Fin E → Fin (T + 1) → Bytes) (J : Fin E → Fin (T + 1)) :
    acceptsB com J = true ↔ Redraw.Accepts Dset com J := by
  have hf : ∀ i j, rejB com J i j = false ↔ ¬ Redraw.Rej Dset com J i j := fun i j => by
    rw [← rejB_iff]; simp
  simp only [acceptsB, Redraw.Accepts, Redraw.RejAll, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hf, rejB_iff]
  constructor
  · intro h
    exact ⟨fun i j hj => by
      rcases (h i).1 j with h1 | h1
      · exact absurd hj (not_lt.mpr h1)
      · exact h1, fun i => (h i).2⟩
  · rintro ⟨h1, h2⟩ i
    refine ⟨fun j => ?_, h2 i⟩
    by_cases hj : j < J i
    · exact Or.inr (h1 i j hj)
    · exact Or.inl (not_lt.mp hj)

/-- A run of the builder is the selection of `Redraw.sel` (the key of `Redraw.deployedKey`). -/
theorem sel_eq_of_accepts {E T : ℕ} (com : Fin E → Fin (T + 1) → Bytes) (J : Fin E → Fin (T + 1))
    (h : Redraw.Accepts Dset com J) : ∀ i, Redraw.sel Dset com i = J i := by
  have key : ∀ n : ℕ, ∀ i : Fin E, i.val = n → Redraw.sel Dset com i = J i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hn
      have ih' : ∀ i' : Fin E, i' < i → Redraw.sel Dset com i' = J i' := fun i' hi' =>
        ih i'.val (by rw [← hn]; exact hi') i' rfl
      have hp : ∀ j, (!decide (com i j ∈ Dset) &&
          !decide (∃ i' < i, com i j = com i' (Redraw.sel Dset com i'))) = true
          ↔ ¬ Redraw.Rej Dset com J i j := by
        intro j
        simp only [Redraw.Rej, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
          not_exists, not_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i' hi' hc => h2 i' hi' (by rw [ih' i' hi']; exact hc)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i' hi' hc => h2 i' hi' (by rw [← ih' i' hi']; exact hc)⟩
      rw [Redraw.sel_eq]
      obtain ⟨j0, hf, hj0, hlt⟩ := Redraw.find_finRange (fun j =>
        !decide (com i j ∈ Dset) && !decide (∃ i' < i, com i j = com i' (Redraw.sel Dset com i')))
        ((hp (J i)).mpr (h.2 i))
      rw [hf, Option.getD_some]
      rcases lt_trichotomy j0 (J i) with hlt' | heq | hgt
      · exact absurd ((hp j0).mp hj0) (not_not.mpr (h.1 i j0 hlt'))
      · exact heq
      · have h1 := hlt (J i) hgt
        have h2 := (hp (J i)).mpr (h.2 i)
        rw [h1] at h2
        exact absurd h2 (by simp)
  exact fun i => key i.val i rfl

/-- The table of candidates: candidate `j` of entry `i` is `cand i j`, at `Redraw.idx i j`. -/
def xOf {E T : ℕ} (cand : Fin E → Fin (T + 1) → Bytes) : Fin (E * (T + 1)) → Bytes :=
  fun k => cand (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem xOf_idx {E T : ℕ} (cand : Fin E → Fin (T + 1) → Bytes) (i : Fin E) (j : Fin (T + 1)) :
    xOf cand (Redraw.idx i j) = cand i j := by
  simp [xOf, Redraw.idx]

/-- The real builder (`Unbounded.scanUpTo`, the loop of `legacy_four.py` read from a table of
    candidates, `fresh` = `not is_strict_der(h) and h not in seen`) keeps `cand i (J i)` for every
    run `J` of the builder on the commitments of the candidates under `H`. -/
theorem legacy_scan_of_accepts {S K T : ℕ} (H : Point → Answer) (cand : Fin (S + K) → Fin (T + 1) → Bytes)
    (J : Fin (S + K) → Fin (T + 1))
    (hA : Redraw.Accepts Dset (fun i j => walk (enc (legacyTag S K)) (dec (legacyTag S K)) H i 0
      (legacyLen S K i) (cand i j)) J) :
    Unbounded.scanUpTo (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) Dset H (xOf cand)
      (S + K) le_rfl = some (fun i => cand i (J i)) := by
  have hc : Redraw.comOf (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) H (xOf cand) =
      fun i j => walk (enc (legacyTag S K)) (dec (legacyTag S K)) H i 0 (legacyLen S K i) (cand i j) := by
    funext i j
    simp [Redraw.comOf, xOf_idx]
  have hsel := sel_eq_of_accepts _ J (hc ▸ hA)
  have hne : ¬ Redraw.Exhausted Dset (Redraw.comOf (legacyLen S K) (enc (legacyTag S K))
      (dec (legacyTag S K)) H (xOf cand)) := by
    rintro ⟨i, hi⟩
    have h1 := hi (J i)
    rw [show Redraw.sel Dset (Redraw.comOf (legacyLen S K) (enc (legacyTag S K))
      (dec (legacyTag S K)) H (xOf cand)) = J from funext hsel, hc] at h1
    exact (hA.2 i) h1
  rw [Unbounded.scanUpTo_of_not_exhausted _ _ _ _ H (xOf cand) hne]
  congr 1
  funext i
  simp [Redraw.pick, hsel, xOf_idx]

/-- The commitments of the candidates, computed once into arrays; `lookup` reads them back. -/
def lookup {E T : ℕ} (arr : Array (Array Bytes)) (i : Fin E) (j : Fin (T + 1)) : Bytes :=
  ((arr.getD i.val #[]).getD j.val ⟨[], by simp⟩)

/-- `lookup arr` is `f`, checked at every candidate. -/
def memoOkB {E T : ℕ} (arr : Array (Array Bytes)) (f : Fin E → Fin (T + 1) → Bytes) : Bool :=
  (List.finRange E).all fun i => (List.finRange (T + 1)).all fun j => decide (lookup arr i j = f i j)

theorem lookup_eq {E T : ℕ} (arr : Array (Array Bytes)) (f : Fin E → Fin (T + 1) → Bytes)
    (h : memoOkB arr f = true) : lookup arr = f := by
  funext i j
  simp only [memoOkB, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h i j

/-! ## The samplers: the secrets of a key -/

theorem scalar_inj_of_lt {Lw n c c' o o' : ℕ} (ho : o < width Lw n) (ho' : o' < width Lw n)
    (h : scalar Lw n c o = scalar Lw n c' o') : c = c' ∧ o = o' := by
  have hw : 0 < width Lw n := lt_of_le_of_lt (Nat.zero_le _) ho
  have h' : o + width Lw n * c = o' + width Lw n * c' := by
    unfold scalar at h
    rw [Nat.mul_comm _ c, Nat.mul_comm _ c']
    omega
  have hd := congrArg (· / width Lw n) h'
  simp only [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt ho, Nat.div_eq_of_lt ho', zero_add] at hd
  subst hd
  omega

/-- PQSB-segwit: the secrets `x` are `segwitF Lw a j (r j)` for a cell order `a` and offsets `r`
    (`segwit_key_form`, `Compose/AlphaKey.lean`), given the cell `c j` and offset `o j` of entry `j`. -/
def segSuppB (Lw E : ℕ) (x : Fin E → Bytes) (c o : Fin E → ℕ) : Bool :=
  (List.finRange E).all (fun j =>
    decide (c j < E) && decide (o j < freeWidth Lw E) &&
      decide (x j = opening (scalar Lw E (c j) (o j)))) &&
  decide (Function.Injective c)

theorem segSuppB_sound {Lw E : ℕ} {x : Fin E → Bytes} {c o : Fin E → ℕ}
    (h : segSuppB Lw E x c o = true) :
    ∃ (a : Equiv.Perm (Fin E)) (r : Fin E → Fin (freeWidth Lw E)),
      x = fun j => segwitF Lw a j (r j) := by
  simp only [segSuppB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hc : ∀ j, c j < E := fun j => (h1 j).1.1
  have ho : ∀ j, o j < freeWidth Lw E := fun j => (h1 j).1.2
  let cf : Fin E → Fin E := fun j => ⟨c j, hc j⟩
  have hinj : Function.Injective cf := fun j j' hjj => h2 (Fin.mk.inj hjj)
  refine ⟨Equiv.ofBijective cf hinj.bijective_of_finite, fun j => ⟨o j, ho j⟩, funext fun j => ?_⟩
  exact (h1 j).2

/-- With the secrets `x j = opening (scalar c j, o j)` (`hx`), the scalars below `2^256` (`hs`)
    and the offsets below the width (`hw`), `segSuppB` decides the support exactly. -/
theorem segSupp_iff {Lw E : ℕ} {x : Fin E → Bytes} {c o : Fin E → ℕ}
    (hx : ∀ j, x j = opening (scalar Lw E (c j) (o j)))
    (hs : ∀ j, scalar Lw E (c j) (o j) < 2 ^ 256) (hw : ∀ j, o j < width Lw E) :
    (∃ (a : Equiv.Perm (Fin E)) (r : Fin E → Fin (freeWidth Lw E)),
      x = fun j => segwitF Lw a j (r j)) ↔ segSuppB Lw E x c o = true := by
  constructor
  · rintro ⟨a, r, hxa⟩
    have key : ∀ j, c j = (a j : ℕ) ∧ o j = (r j : ℕ) := fun j => by
      have h1 : opening (scalar Lw E (c j) (o j)) = opening (scalar Lw E (a j) (r j)) := by
        rw [← hx j]; exact congrFun hxa j
      have h2 := opening_injOn (hs j) (scalar_lt Lw (a j).2 (r j).2) h1
      exact scalar_inj_of_lt (hw j) (lt_of_lt_of_le (r j).2 (by unfold freeWidth; omega)) h2
    simp only [segSuppB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq]
    refine ⟨fun j => ⟨⟨?_, ?_⟩, hx j⟩, fun j j' hjj => ?_⟩
    · rw [(key j).1]; exact (a j).2
    · rw [(key j).2]; exact (r j).2
    · exact a.injective (Fin.ext (by rw [← (key j).1, ← (key j').1]; exact hjj))
  · exact segSuppB_sound

/-- PQSB-legacy: the same for the scalar entries (cell `c j`, offset `o j`, a vector of `n j`
    cells) and the 32-byte list entries (`legacyF`, the cells kept abstract). -/
def legSuppB (Lw S K : ℕ) (n : Fin S → ℕ) (x : Fin (S + K) → Bytes) (c o : Fin S → ℕ) : Bool :=
  (List.finRange (S + K)).all fun e =>
    if h : (e : ℕ) < S then
      decide (c ⟨e, h⟩ < n ⟨e, h⟩) && decide (o ⟨e, h⟩ < freeWidth Lw (n ⟨e, h⟩)) &&
        decide (x e = opening (scalar Lw (n ⟨e, h⟩) (c ⟨e, h⟩) (o ⟨e, h⟩)))
    else decide ((x e).val.length = 32)

theorem legSuppB_sound {Lw S K : ℕ} {n : Fin S → ℕ} {x : Fin (S + K) → Bytes} {c o : Fin S → ℕ}
    (h : legSuppB Lw S K n x c o = true) :
    ∃ (a : (j : Fin S) → Fin (n j)) (r : Fin (S + K) → LegacySeed Lw n),
      x = fun e => legacyF (K := K) Lw n (fun a => a) a e (r e) := by
  simp only [legSuppB, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hs : ∀ j : Fin S, c j < n j ∧ o j < freeWidth Lw (n j) ∧
      x (Fin.castAdd K j) = opening (scalar Lw (n j) (c j) (o j)) := by
    intro j
    have := h (Fin.castAdd K j)
    simp only [Fin.val_castAdd, j.2, dite_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hl : ∀ e : Fin (S + K), ¬ (e : ℕ) < S → (x e).val.length = 32 := by
    intro e he
    have := h e
    simpa [he] using this
  refine ⟨fun j => ⟨c j, (hs j).1⟩,
    fun e => (fun j => ⟨o j, (hs j).2.1⟩, fun i => (x e).val.getD i 0), funext fun e => ?_⟩
  by_cases he : (e : ℕ) < S
  · simp only [legacyF, he, dite_true]
    exact (hs ⟨e, he⟩).2.2
  · simp only [legacyF, he, dite_false]
    refine Subtype.ext ?_
    have hlen := hl e he
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    show (x e).val[i] = (List.ofFn fun i : Fin 32 => (x e).val.getD i 0)[i]'h2
    rw [List.getElem_ofFn]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- With the secrets of the scalar entries `x j = opening (scalar (c j) (o j))` (`hx`), the scalars
    below `2^256` (`hs`) and the offsets below the width (`hw`), `legSuppB` decides the support
    exactly. -/
theorem legSupp_iff {Lw S K : ℕ} {n : Fin S → ℕ} {x : Fin (S + K) → Bytes} {c o : Fin S → ℕ}
    (hx : ∀ j : Fin S, x (Fin.castAdd K j) = opening (scalar Lw (n j) (c j) (o j)))
    (hs : ∀ j, scalar Lw (n j) (c j) (o j) < 2 ^ 256) (hw : ∀ j, o j < width Lw (n j)) :
    (∃ (a : (j : Fin S) → Fin (n j)) (r : Fin (S + K) → LegacySeed Lw n),
      x = fun e => legacyF (K := K) Lw n (fun a => a) a e (r e)) ↔ legSuppB Lw S K n x c o = true := by
  constructor
  · rintro ⟨a, r, hxa⟩
    simp only [legSuppB, List.all_eq_true, List.mem_finRange, true_implies]
    intro e
    by_cases he : (e : ℕ) < S
    · simp only [he, dite_true]
      have hxe := congrFun hxa e
      simp only [legacyF, he, dite_true] at hxe
      have hx' := hx ⟨e, he⟩
      have hec : Fin.castAdd K (⟨e, he⟩ : Fin S) = e := Fin.ext rfl
      rw [hec] at hx'
      have h1 : opening (scalar Lw (n ⟨e, he⟩) (c ⟨e, he⟩) (o ⟨e, he⟩)) =
          opening (scalar Lw (n ⟨e, he⟩) (a ⟨e, he⟩) ((r e).1 ⟨e, he⟩)) := by
        rw [← hx', hxe]
      have h2 := opening_injOn (hs ⟨e, he⟩) (scalar_lt Lw (a ⟨e, he⟩).2 ((r e).1 ⟨e, he⟩).2) h1
      have h3 := scalar_inj_of_lt (hw ⟨e, he⟩)
        (lt_of_lt_of_le ((r e).1 ⟨e, he⟩).2 (by unfold freeWidth; omega)) h2
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, hx'⟩
      · rw [h3.1]; exact (a ⟨e, he⟩).2
      · rw [h3.2]; exact ((r e).1 ⟨e, he⟩).2
    · simp only [he, dite_false]
      have hxe := congrFun hxa e
      simp only [legacyF, he, dite_false] at hxe
      simp [hxe]
  · exact legSuppB_sound

open OracleComp OracleSpec in
/-- A key `fun i => f a i (r i)` with `a` possible for `aux` is a key of `Redraw.oneShot aux f`
    (`mem_support_oneShot`, `Sampling.lean`, is the converse). -/
theorem mem_support_oneShot_of {A R B : Type} {E : ℕ} [SampleableType R] {aux : ProbComp A}
    {f : A → Fin E → R → B} (a : A) (ha : a ∈ support aux) (r : Fin E → R) :
    (fun i => f a i (r i)) ∈ support (Redraw.oneShot aux f) := by
  simp only [Redraw.oneShot]
  rw [mem_support_bind_iff]
  refine ⟨a, ha, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨r, mem_support_uniformSample _, by simp⟩

open OracleComp OracleSpec in
/-- PQSB-segwit: when `segSuppB` accepts the secrets, they are a key of the builder
    `Redraw.oneShot aux (segwitF Lw)` of `segwit_at_rest_real_wide`, for every `aux` that can
    return the cell order of the draws. -/
theorem segwit_support_oneShot {Lw E : ℕ} [NeZero (freeWidth Lw E)] {x : Fin E → Bytes}
    {c o : Fin E → ℕ} (h : segSuppB Lw E x c o = true) :
    ∃ a : Equiv.Perm (Fin E), ∀ aux : ProbComp (Equiv.Perm (Fin E)), a ∈ support aux →
      x ∈ support (Redraw.oneShot aux (segwitF Lw)) := by
  obtain ⟨a, r, hx⟩ := segSuppB_sound h
  exact ⟨a, fun aux ha => hx ▸ mem_support_oneShot_of a ha r⟩

open OracleComp OracleSpec in
/-- PQSB-legacy: the same for `Redraw.oneShot aux (legacyF Lw n cell)` of `legacy_at_rest_script_real`:
    every `aux` and `cell` for which the cells of the draws are possible. -/
theorem legacy_support_oneShot {Lw S K : ℕ} {n : Fin S → ℕ} [∀ j, NeZero (freeWidth Lw (n j))]
    {x : Fin (S + K) → Bytes} {c o : Fin S → ℕ} (h : legSuppB Lw S K n x c o = true) :
    ∃ a : (j : Fin S) → Fin (n j), ∀ {A : Type} (aux : ProbComp A) (cell : A → (j : Fin S) → Fin (n j)),
      (∃ a' ∈ support aux, cell a' = a) →
      x ∈ support (Redraw.oneShot aux (legacyF (K := K) Lw n cell)) := by
  obtain ⟨a, r, hx⟩ := legSuppB_sound h
  refine ⟨a, fun aux cell ⟨a', ha', hc⟩ => ?_⟩
  have := mem_support_oneShot_of (f := legacyF (K := K) Lw n cell) a' ha' r
  have e : (fun i => legacyF (K := K) Lw n cell a' i (r i)) =
      fun e => legacyF (K := K) Lw n (fun a => a) a e (r e) := by
    funext e; simp only [legacyF, hc]
  rw [hx, ← e]
  exact this

/-- The window facts of a key (the hypotheses of `window_self_disjoint` and `accSet_disjoint`,
    `Compose/AlphaKey.lean`): every scalar is above `Lw` and `2 s + 2 Lw < q`, and any two scalars
    are more than `2 Lw` apart with `s + s' + 2 Lw < q`. `p2wsh.Lock.check_setup` tests the same
    thing as the gaps of the sorted values `s` and `q - s`. -/
def sepL (Lw : ℕ) (l : Array ℕ) : Bool :=
  (List.range l.size).all fun i =>
    decide (Lw < l.getD i 0 ∧ 2 * l.getD i 0 + 2 * Lw < curveOrder) &&
    (List.range i).all fun j =>
      (decide (l.getD j 0 + 2 * Lw < l.getD i 0) || decide (l.getD i 0 + 2 * Lw < l.getD j 0)) &&
        decide (l.getD i 0 + l.getD j 0 + 2 * Lw < curveOrder)

#print axioms mem_Dset_iff
#print axioms rejB_iff
#print axioms acceptsB_iff
#print axioms sel_eq_of_accepts
#print axioms legacy_scan_of_accepts
#print axioms lookup_eq
#print axioms segSuppB_sound
#print axioms segSupp_iff
#print axioms legSuppB_sound
#print axioms legSupp_iff
#print axioms segwit_support_oneShot
#print axioms legacy_support_oneShot

/-! ## The data file -/

structure Rd where
  d : ByteArray
  pos : IO.Ref Nat

def Rd.u8 (r : Rd) : IO Nat := do
  let p ← r.pos.get
  r.pos.set (p + 1)
  pure (r.d.get! p).toNat

def Rd.u16 (r : Rd) : IO Nat := do
  let a ← r.u8
  let b ← r.u8
  pure (a * 256 + b)

def Rd.u32 (r : Rd) : IO Nat := do
  let a ← r.u16
  let b ← r.u16
  pure (a * 65536 + b)

def Rd.big (r : Rd) (n : Nat) : IO Nat := do
  let mut v := 0
  for _ in [0:n] do
    let b ← r.u8
    v := v * 256 + b
  pure v

def Rd.bytes (r : Rd) (n : Nat) : IO (List Byte) := do
  let mut l : Array Byte := #[]
  for _ in [0:n] do
    let b ← r.u8
    l := l.push (Fin.ofNat 256 b)
  pure l.toList

/-- Bytes with a 16-bit length in front. -/
def Rd.lp (r : Rd) : IO (List Byte) := do
  let n ← r.u16
  r.bytes n

def emp : Bytes := ⟨[], by simp⟩

abbrev Tbl := Std.HashMap (List Byte) Answer

def zeroA : Answer := fun _ => 0
def ansOf (l : List Byte) : Answer := fun i => l.getD i.val 0

/-- A table of hash answers: input, 32 bytes. -/
def Rd.tbl (r : Rd) : IO Tbl := do
  let n ← r.u32
  let mut t : Tbl := {}
  for _ in [0:n] do
    let k ← r.lp
    let a ← r.bytes 32
    t := t.insert k (ansOf a)
  pure t

/-- The oracle `H : Point → Answer` of the case: what the Python run hashed, point by point (the
    answer at a point nobody hashed is zero). -/
def mkH (a b c : Tbl) : Point → Answer := fun p =>
  match p.1 with
  | .sha256 => a.getD p.2.val zeroA
  | .ripemd160 => b.getD p.2.val zeroA
  | .sha1 => c.getD p.2.val zeroA

def hexN (w n : ℕ) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (w - s.length) '0') ++ s

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- The first index at which `p` fails, or -1. -/
def firstBad {n : ℕ} (p : Fin n → Bool) : Int :=
  match (List.finRange n).find? fun j => !p j with
  | some j => j.val
  | none => -1

/-! ## One key of PQSB-segwit (an attempt of `generate`, accepted or refused) -/

def segRecord (r : Rd) (idx : Nat) : IO Unit := do
  let E ← r.u16
  let maxD ← r.u8
  let hasTags ← r.u8
  let h ← r.u8
  let nc ← r.u8
  let bound ← r.big 32
  let mut cs : Array Nat := #[]
  let mut os : Array Nat := #[]
  let mut ss : Array Nat := #[]
  let mut xs : Array Bytes := #[]
  let mut pc : Array (List Byte) := #[]
  let mut pt : Array (List Byte) := #[]
  for _ in [0:E] do
    let c ← r.u16
    let o ← r.big 32
    let s ← r.big 32
    let x ← r.lp
    let p ← r.bytes 20
    cs := cs.push c
    os := os.push o
    ss := ss.push s
    xs := xs.push (Bytes.ofList x)
    pc := pc.push p
    if hasTags == 1 then
      let t ← r.bytes 32
      pt := pt.push t
  let t256 ← r.tbl
  let trip ← r.tbl
  let t1 ← r.tbl
  let H := mkH t256 trip t1
  let Lw := PQSB.Lmax (maxD - 28)
  let c : Fin E → ℕ := fun j => cs.getD j.val 0
  let o : Fin E → ℕ := fun j => os.getD j.val 0
  let s : Fin E → ℕ := fun j => ss.getD j.val 0
  let x : Fin E → Bytes := fun j => xs.getD j.val emp
  -- the cell and the offset that the scalar itself has: `(s - lo) / width` and `(s - lo) % width`
  let cc : Fin E → ℕ := fun j => (s j - lo Lw) / width Lw E
  let oc : Fin E → ℕ := fun j => (s j - lo Lw) % width Lw E
  let pk := pkOf (segwitLen (E := E)) (enc segwitTag) (dec segwitTag) H x
  let badScal := firstBad fun j => decide (scalar Lw E (c j) (o j) = s j)
  let badOpen := firstBad fun j => decide (opening (s j) = x j)
  let cellOk := firstBad fun j => decide (cc j = c j ∧ oc j = o j)
  let freeBad := firstBad fun j => decide (o j < freeWidth Lw E)
  let hxc := firstBad fun j => decide (x j = opening (scalar Lw E (cc j) (oc j)))
  let slc := firstBad fun j => decide (scalar Lw E (cc j) (oc j) < 2 ^ 256)
  let owc := firstBad fun j => decide (oc j < width Lw E)
  let supp := segSuppB Lw E x cc oc
  let sep := sepL Lw ss
  let badCom := firstBad fun j => decide ((pk j).val = pc.getD j.val [])
  let badTag : Int :=
    if hasTags == 1 then
      firstBad fun j => decide ((walk (enc segwitTag) (dec segwitTag) H j 0 1 (x j)).val = pt.getD j.val [])
    else -2
  let inj := decide (Function.Injective pk)
  IO.println s!"S {idx} E={E} Lw={hexN 64 Lw} N={hexN 64 curveOrder} lo={hexN 64 (lo Lw)} hi={hexN 64 (hi Lw)} width={hexN 64 (width Lw E)} free={hexN 64 (freeWidth Lw E)} bound={hexN 64 bound} m200={b2n (decide (2 ^ 200 ≤ freeWidth Lw E))} er126={b2n (decide (4 ≤ E ∧ E ≤ 126))} er110={b2n (decide (4 ≤ E ∧ E ≤ 110))} hc={b2n (decide (0 < h ∧ nc ≤ h ∧ h + nc ≤ E))} hg={b2n (decide (0 < h ∧ h + nc ≤ E))} scal={badScal} open={badOpen} cell={cellOk} free_={freeBad} hxc={hxc} slc={slc} owc={owc} supp={b2n supp} sep={b2n sep} com={badCom} tag={badTag} inj={b2n inj}"

/-! ## One key of PQSB-legacy -/

structure Draw where
  o : Nat
  s : Nat
  x : Bytes
  dig : List Byte
  pst : Bool
  prp : Bool

structure Ent where
  kind : Nat
  vec : Nat
  c : Nat
  draws : Array Draw
  pycom : List Byte

def emptyDraw : Draw := ⟨0, 0, emp, [], false, false⟩
def emptyEnt : Ent := ⟨0, 0, 0, #[], []⟩

def legRecord (r : Rd) (idx : Nat) : IO Unit := do
  let S ← r.u16
  let K ← r.u16
  let nv ← r.u8
  let mut Ns : Array Nat := #[]
  let mut Dv : Array Nat := #[]
  let mut bounds : Array Nat := #[]
  for _ in [0:nv] do
    let n ← r.u16
    let d ← r.u8
    let b ← r.big 32
    Ns := Ns.push n
    Dv := Dv.push d
    bounds := bounds.push b
  let maxD ← r.u8
  let T1 ← r.u16
  let mut ents : Array Ent := #[]
  for _ in [0:S + K] do
    let kind ← r.u8
    let mut vec := 0
    let mut c := 0
    if kind == 0 then
      vec ← r.u8
      c ← r.u16
    let nd ← r.u16
    let mut ds : Array Draw := #[]
    for _ in [0:nd] do
      let o ← r.big 32
      let s ← r.big 32
      let x ← r.lp
      let dig ← r.bytes 20
      let pst ← r.u8
      let prp ← r.u8
      ds := ds.push ⟨o, s, Bytes.ofList x, dig, pst == 1, prp == 1⟩
    let pycom ← r.bytes 20
    ents := ents.push ⟨kind, vec, c, ds, pycom⟩
  let t256 ← r.tbl
  let trip ← r.tbl
  let t1 ← r.tbl
  let H := mkH t256 trip t1
  let Lw := PQSB.Lmax (maxD - 28)
  let T := T1 - 1
  let en (e : Nat) : Ent := ents.getD e emptyEnt
  let dr (e j : Nat) : Draw := let d := (en e).draws; d.getD (min j (d.size - 1)) emptyDraw
  -- the model's data
  let n : Fin S → ℕ := fun j => Ns.getD (en j.val).vec 0
  let cell : Fin S → ℕ := fun j => (en j.val).c
  let cand : Fin (S + K) → Fin (T + 1) → Bytes := fun e j => (dr e.val j.val).x
  let J : Fin (S + K) → Fin (T + 1) := fun e => Fin.ofNat (T + 1) ((en e.val).draws.size - 1)
  let leg := legacyLen S K
  let encL := enc (legacyTag S K)
  let decL := dec (legacyTag S K)
  let com : Fin (S + K) → Fin (T + 1) → Bytes := fun e j => walk encL decL H e 0 (leg e) (cand e j)
  let arr : Array (Array Bytes) := ((List.finRange (S + K)).map fun e =>
    ((List.finRange (T + 1)).map fun j => com e j).toArray).toArray
  let memo := memoOkB arr com
  let acc := acceptsB (lookup arr) J
  -- the cell and offset that the scalar of draw `j` of scalar entry `e` itself has
  let canon (e j : Nat) : ℕ × ℕ :=
    let d := dr e j
    let nn := Ns.getD (en e).vec 0
    ((d.s - lo Lw) / width Lw nn, (d.s - lo Lw) % width Lw nn)
  let acell : Fin S → ℕ := fun ee => (canon ee.val 0).1
  let mut scalBad : Int := -1
  let mut openBad : Int := -1
  let mut cellBad : Int := -1
  let mut freeBad : Int := -1
  let mut hxBad : Int := -1
  let mut slBad : Int := -1
  let mut csBad : Int := -1
  for ee in List.finRange S do
    let e := ee.val
    let nn := n ee
    for j in [0:(en e).draws.size] do
      let d := dr e j
      let (cc, oc) := canon e j
      if scalBad < 0 && scalar Lw nn (cell ee) d.o != d.s then scalBad := e * 1000 + j
      if openBad < 0 && opening d.s != d.x then openBad := e * 1000 + j
      if cellBad < 0 && (cc != cell ee || oc != d.o) then cellBad := e * 1000 + j
      if freeBad < 0 && !decide (d.o < freeWidth Lw nn) then freeBad := e * 1000 + j
      if hxBad < 0 && d.x != opening (scalar Lw nn cc oc) then hxBad := e * 1000 + j
      if slBad < 0 && !decide (scalar Lw nn cc oc < 2 ^ 256) then slBad := e * 1000 + j
      if csBad < 0 && cc != acell ee then csBad := e * 1000 + j
  -- the support of the sampler, column by column (every draw, the refused ones included)
  let mut suppBad : Int := -1
  for j in [0:T + 1] do
    let xj : Fin (S + K) → Bytes := fun e => (dr e.val j).x
    let oj : Fin S → ℕ := fun e => (canon e.val j).2
    if !(legSuppB Lw S K n xj acell oj) && suppBad < 0 then suppBad := j
  -- the draws: commitments, refusal reasons
  let mut drawCom : Int := -1
  let mut strictBad : Int := -1
  let mut repBad : Int := -1
  for e in List.finRange (S + K) do
    for j in List.finRange (T + 1) do
      if j.val < (en e.val).draws.size then
        let cm : Bytes := lookup arr e j
        let dd := dr e.val j.val
        if drawCom < 0 && cm.val != dd.dig then drawCom := e.val * 1000 + j.val
        if strictBad < 0 && inDset cm != dd.pst then strictBad := e.val * 1000 + j.val
        let rep := (List.finRange (S + K)).any fun e' => decide (e' < e) && cm == lookup arr e' (J e')
        if repBad < 0 && rep != dd.prp then repBad := e.val * 1000 + j.val
  -- the kept commitments
  let keptX : Fin (S + K) → Bytes := fun e => cand e (J e)
  let pk := pkOf leg encL decL H keptX
  let comBad := firstBad fun e : Fin (S + K) => decide ((pk e).val = (en e.val).pycom)
  -- the layout facts of legacySignOk_of_support (hn, hcell, hL) and the counts of the theorems
  let hnBad := firstBad fun v : Fin nv => decide (freeWidth Lw (Ns.getD v.val 0) = bounds.getD v.val 0)
  let hcell := !((List.finRange S).any fun e => (List.finRange S).any fun e' =>
    decide (e < e') && (en e.val).vec == (en e'.val).vec && acell e == acell e')
  let hL := (List.finRange nv).all fun v => decide (PQSB.Lmax (Dv.getD v.val 0 - 28) ≤ Lw)
  let hm := (List.finRange S).all fun j => decide (2 ^ 200 ≤ freeWidth Lw (n j))
  let sep := (List.range nv).all fun v => sepL Lw ((List.range S).filterMap fun e =>
    if (en e).vec == v then some (dr e ((en e).draws.size - 1)).s else none).toArray
  let free := String.intercalate "," ((List.finRange nv).map fun v => hexN 64 (freeWidth Lw (Ns.getD v.val 0)))
  IO.println s!"L {idx} S={S} K={K} Lw={hexN 64 Lw} N={hexN 64 curveOrder} lo={hexN 64 (lo Lw)} hi={hexN 64 (hi Lw)} free={free} sk={b2n (decide (9 ≤ S + K ∧ S + K ≤ 400))} m200={b2n hm} hn={hnBad} hcell={b2n hcell} hL={b2n hL} scal={scalBad} open={openBad} cell={cellBad} free_={freeBad} hxc={hxBad} slc={slBad} cs={csBad} supp={suppBad} sep={b2n sep} memo={b2n memo} acc={b2n acc} drawcom={drawCom} strict={strictBad} rep={repBad} com={comBad}"

/-! ## Strict DER: the commitments the builder refuses -/

def derRecord (r : Rd) (idx : Nat) : IO Unit := do
  let n ← r.u32
  let mut bits := ""
  for _ in [0:n] do
    let l ← r.bytes 20
    bits := bits ++ (if inDset (Bytes.ofList l) then "1" else "0")
  IO.println s!"D {idx} n={n} bits={bits}"

/-! ## The test of the free part: `2^200 ≤ freeWidth Lw n` at the edge -/

def edgeRecord (r : Rd) (idx : Nat) : IO Unit := do
  let n ← r.u16
  let mut bits := ""
  for _ in [0:n] do
    let maxD ← r.u8
    let k ← r.u32
    bits := bits ++ (if decide (2 ^ 200 ≤ freeWidth (PQSB.Lmax (maxD - 28)) k) then "1" else "0")
  IO.println s!"B {idx} bits={bits}"

def main (args : List String) : IO Unit := do
  let d ← IO.FS.readBinFile args[0]!
  let r : Rd := ⟨d, ← IO.mkRef 0⟩
  let nrec ← r.u32
  IO.println s!"V {Lean.versionString}"
  for idx in [0:nrec] do
    let kind ← r.u8
    if kind == 1 then segRecord r idx
    else if kind == 2 then legRecord r idx
    else if kind == 4 then edgeRecord r idx
    else derRecord r idx
'''


# ------------------------------------------------------------------------------------------ the taps
class HarnessError(Exception):
    """The harness, not the builders or the model, went wrong: nothing is compared."""


REAL = {'sha256': lambda b: hashlib.sha256(b).digest(),
        'sha1': lambda b: hashlib.sha1(b).digest(),
        'ripemd160': lambda b: hashlib.new('ripemd160', b).digest()}


class Digest:
    def __init__(self, out):
        self._out = out

    def digest(self):
        return self._out

    def hexdigest(self):
        return self._out.hex()


class Tap:
    """Stands in, for one run of a builder, for `secrets`, `os.urandom` and `hashlib` inside the qsb2
    modules (the modules are not edited: their names are swapped, and put back). It draws from a seeded
    generator, records every draw and every hash (name, input, output), and changes answers where the
    rigs say so. A rigged hash stays changed at its input for the rest of the run, so the oracle of a run
    is one function. Calls are numbered per kind: ('off', k) the k-th draw of an offset, ('key', 0) the
    draw of the ordinary key (it ends the draws of generate: after it the phase is 'init', the hashing of
    the Lock constructor), and (phase, name, k) the k-th hash of that name in that phase."""

    def __init__(self, seed, rigs=None):
        self.rng = random.Random(seed)
        self.rigs = dict(rigs or {})
        self.events, self.count, self.result, self.override, self.fired = [], {}, {}, {}, []
        self.oracle = {n: {} for n in REAL}
        self.phase = 'loop'
        self.locks = []                                    # the locks that reached check_setup, first first

    def _key(self, *k):
        n = self.count.get(k, 0)
        self.count[k] = n + 1
        return k + (n,)

    def _resolve(self, spec, n=None):
        t = spec[0]
        if t == 'over': return n + spec[1]                 # an offset beyond the draw's bound
        if t == 'lit': return spec[1]
        if t == 'same': return self.result[spec[1]]        # the output of an earlier call
        if t == 'flip':
            b = bytearray(self.result[spec[1]])
            b[spec[2]] ^= 1
            return bytes(b)
        raise HarnessError('rig %r' % (spec,))

    def randbelow(self, n):
        last = n == N - 1
        k = self._key('key' if last else 'off')
        if last: self.phase = 'init'
        v = self.rng.randrange(n)
        if k in self.rigs:
            v = self._resolve(self.rigs[k], n)
            self.fired.append(k)
        self.events.append(('randbelow', n, v, 'key' if last else 'off'))
        return v

    def hash(self, name, data):
        k = self._key(self.phase, name)
        out = self.override.get((name, data))
        if out is None:
            out = REAL[name](data)
            if k in self.rigs:
                out = self._resolve(self.rigs[k])
                self.override[(name, data)] = out
                self.fired.append(k)
        self.result[k] = out
        if self.oracle[name].setdefault(data, out) != out:
            raise HarnessError('two answers at one point: %s %s' % (name, data.hex()))
        self.events.append(('hash', name, data, out))
        return Digest(out)


class HashShim:
    def __init__(self, tap):
        self.tap = tap

    def sha256(self, data=b''):
        return self.tap.hash('sha256', bytes(data))

    def sha1(self, data=b''):
        return self.tap.hash('sha1', bytes(data))

    def new(self, name, data=b''):
        if name != 'ripemd160': raise HarnessError('hashlib.new(%r)' % name)
        return self.tap.hash('ripemd160', bytes(data))


class RngShim:
    def __init__(self, tap):
        self.tap = tap

    def shuffle(self, x):
        self.tap.rng.shuffle(x)
        self.tap.events.append(('shuffle', list(x)))


class SecretsShim:
    def __init__(self, tap):
        self.tap = tap

    def SystemRandom(self):
        return RngShim(self.tap)

    def randbelow(self, n):
        return self.tap.randbelow(n)


class OsShim:
    def __init__(self, tap):
        self.tap = tap

    def urandom(self, n):
        b = self.tap.rng.randbytes(n)
        self.tap.events.append(('urandom', b))
        return b

    def __getattr__(self, name):
        return getattr(os, name)


@contextlib.contextmanager
def tapped(tap):
    saved = []

    def swap(obj, name, new):
        saved.append((obj, name, getattr(obj, name)))
        setattr(obj, name, new)
    for m in (legacy_four, p2wsh, p2wsh_pins, p2wsh_tags, script):
        swap(m, 'hashlib', HashShim(tap))
    for m in (legacy_four, p2wsh):
        swap(m, 'secrets', SecretsShim(tap))
    swap(legacy_four, 'os', OsShim(tap))
    for cls in (legacy_four.Lock, p2wsh.Lock):
        def check(self, _orig=cls.check_setup):
            tap.locks.append(self)
            return _orig(self)
        swap(cls, 'check_setup', check)
    try:
        yield tap
    finally:
        for obj, name, old in reversed(saved):
            setattr(obj, name, old)


# -------------------------------------------------------------------------------------------- builds
def der_scalar(opening):
    """The scalar s of an opening ecc.der(predicate.r, s)."""
    lr = opening[3]
    ls = opening[5 + lr]
    return int.from_bytes(opening[6 + lr:6 + lr + ls], 'big')


def segwit_build(kind, bits, seed, rigs, tries=8):
    """Run the builder of a SegWit level as its user does, again after each refusal, until it returns a
    lock. Returns (tap, attempts); an attempt: its events, the lock of p2wsh.py that reached check_setup
    first (its secrets and commitments, even when check_setup refuses them), the lock returned (or None)
    and the refusal."""
    tap = Tap(seed, rigs)
    cls = p2wsh_pins.PinLock if kind == 'pins' else p2wsh_tags.TagLock
    atts = []
    with tapped(tap):
        for _ in range(tries):
            tap.locks.clear()
            start = len(tap.events)
            try:
                lock, err = cls.level(bits), None
            except ValueError as e:
                lock, err = None, str(e)
            if not tap.locks: raise HarnessError('no key reached check_setup (%s)' % err)
            atts.append(dict(ev=tap.events[start:], base=tap.locks[0], lock=lock, err=err))
            if lock is not None: break
        else:
            raise HarnessError('%d refused keys in a row' % tries)
    return tap, atts


def seg_params(kind, bits):
    if kind == 'pins':
        limits, n, k = p2wsh_pins.LEVELS[bits]
        return dict(limits=limits, n=n, nc=k, pins=k)
    limits, n, sched, joins, cap = p2wsh_tags.LEVELS[bits]
    return dict(limits=limits, n=n, nc=len(joins), sched=sched, joins=joins)


def seg_record(kind, bits, att):
    """What Python did in one attempt, as the numbers the model is asked about."""
    base, lock, ev = att['base'], att['lock'], att['ev']
    par = seg_params(kind, bits)
    n = base.n
    shuf = [e for e in ev if e[0] == 'shuffle']
    offs = [e for e in ev if e[0] == 'randbelow' and e[3] == 'off']
    if len(shuf) != 1 or len(offs) != n or n != par['n']:
        raise HarnessError('segwit attempt: %d shuffles, %d offsets, %d entries' % (len(shuf), len(offs), n))
    bound = offs[0][1]
    if any(e[1] != bound for e in offs): raise HarnessError('offsets with different bounds')
    L = pr.bounds(max(par['limits']))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    width = (hi - lo + 1) // n
    ents = []
    for j in range(n):
        c, o = shuf[0][1][j], offs[j][2]
        s = base.s[j]
        if s != lo + c * width + o or base.openings[j] != ecc.der(pr.r, s):
            raise HarnessError('entry %d: the scalar is not lo + c width + o' % j)
        ents.append(dict(c=c, o=o, s=s, x=base.openings[j], com=base.coms[j],
                         tag=lock.tags[j] if lock is not None else None))
    if lock is not None and (lock.s != base.s or lock.coms != base.coms):
        raise HarnessError('the lock returned is not the key checked')
    return dict(kind='seg', E=n, maxD=max(par['limits']), h=len(par['limits']), nc=par['nc'], bound=bound,
                tags=lock is not None, ents=ents, L=L, lo=lo, hi=hi, width=width,
                dup=att['err'] == 'two commitments are the same', err=att['err'], built=lock is not None)


def legacy_build(bits, seed, rigs):
    D, t, K, Ns = legacy_four.LEVELS[bits]
    tap = Tap(seed, rigs)
    with tapped(tap):
        try:
            lock, err = legacy_four.Lock.level(bits), None
        except ValueError as e:
            lock, err = None, str(e)
    if not tap.locks: raise HarnessError('no key reached check_setup (%s)' % err)
    return tap, dict(base=tap.locks[0], lock=lock, err=err)


def legacy_record(bits, tap, res):
    """The draws of generate, rebuilt from the taps: the entries in order (the four vectors, then the
    list), each with the draws it took, the last of them kept."""
    D, t, K, Ns = legacy_four.LEVELS[bits]
    base = res['base']
    kidx = next(i for i, e in enumerate(tap.events) if e[0] == 'randbelow' and e[3] == 'key')
    loop = tap.events[:kidx]
    scal, lst, cells, vec, pend, i = [], [], [], -1, None, 0
    while i < len(loop):
        e = loop[i]
        if e[0] == 'shuffle':
            vec += 1
            cells.append(e[1])
        elif e[0] == 'randbelow':
            pend = e
        elif e[0] == 'hash' and e[1] == 'sha1':
            scal.append(dict(vec=vec, o=pend[2], bound=pend[1], x=e[2], dig=e[3]))
        elif e[0] == 'urandom':
            h = loop[i + 1:i + 4]
            if [(a[0], a[1]) for a in h] != [('hash', 'sha256'), ('hash', 'sha256'), ('hash', 'ripemd160')] \
                    or h[0][2] != e[1] or h[1][2] != h[0][3] or h[2][2] != h[1][3]:
                raise HarnessError('a list draw is not urandom, sha256, sha256, ripemd160')
            lst.append(dict(x=e[1], dig=h[2][3], o=0, s=0))
            i += 3
        else:
            raise HarnessError('unexpected event %r' % (e[:2],))
        i += 1
    L = pr.bounds(max(D))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    seen, ents = set(), []
    sd, ld = iter(scal), iter(lst)

    def group(it):
        grp = []
        for d in it:
            d['strict'], d['rep'] = script.is_strict_der(d['dig']), d['dig'] in seen
            grp.append(d)
            if not d['strict'] and not d['rep']: break
        else:
            raise HarnessError('the draws end before the entries do')
        seen.add(grp[-1]['dig'])
        return grp
    bound = []
    for v, n in enumerate(Ns):
        width = (hi - lo + 1) // n
        for k in range(n):
            grp = group(sd)
            for d in grp:
                d['s'] = der_scalar(d['x'])
                if d['s'] != lo + cells[v][k] * width + d['o'] or ecc.der(pr.r, d['s']) != d['x']:
                    raise HarnessError('scalar of vector %d, entry %d is not lo + c width + o' % (v, k))
            if grp[-1]['x'] != base.sigmas[v][k] or grp[-1]['dig'] != base.scoms[v][k]:
                raise HarnessError('the kept scalar of vector %d, entry %d is not the lock\'s' % (v, k))
            ents.append(dict(kind=0, vec=v, c=cells[v][k], draws=grp, com=base.scoms[v][k]))
        bs = {d['bound'] for e in ents if e['kind'] == 0 and e['vec'] == v for d in e['draws']}
        if len(bs) != 1 or bs != {width - 2 * L - 1}: raise HarnessError('bounds of vector %d: %s' % (v, bs))
        bound.append(bs.pop())
    for e in range(K):
        grp = group(ld)
        if grp[-1]['x'] != base.x[e] or grp[-1]['dig'] != base.coms[e]:
            raise HarnessError('the kept list secret %d is not the lock\'s' % e)
        ents.append(dict(kind=1, vec=0, c=0, draws=grp, com=base.coms[e]))
    if next(sd, None) is not None or next(ld, None) is not None: raise HarnessError('draws left over')
    nd = [len(e['draws']) for e in ents]
    return dict(kind='leg', S=sum(Ns), K=K, Ns=Ns, D=D, bound=bound, maxD=max(D), T1=max(nd), ents=ents,
                L=L, lo=lo, hi=hi, refused=sum(n - 1 for n in nd), built=res['lock'] is not None, err=res['err'],
                strict=sum(d['strict'] for e in ents for d in e['draws']),
                rep=sum(d['rep'] and not d['strict'] for e in ents for d in e['draws']))


def legacy_ctor(bits, seed, rigs):
    """The constructor of a legacy lock on the secrets of an honest key, with its hashes rigged: the
    second place where Python refuses equal or strict DER commitments (check_setup, which a lock loaded
    from a file passes through). One draw an entry, and none of them redrawn."""
    D, t, K, Ns = legacy_four.LEVELS[bits]
    with tapped(Tap(seed)):
        honest = legacy_four.Lock.level(bits)
    tap = Tap(seed + 1, rigs)
    tap.phase = 'init'                                  # the constructor's hashes only
    with tapped(tap):
        try:
            lock, err = legacy_four.Lock(D, t, honest.s, honest.x, honest.key), None
        except ValueError as e:
            lock, err = None, str(e)
    base = tap.locks[0]
    L = pr.bounds(max(D))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    seen, ents = set(), []
    for v, n in enumerate(Ns):
        width = (hi - lo + 1) // n
        for k in range(n):
            s = base.s[v][k]
            draw = dict(o=(s - lo) % width, s=s, x=base.sigmas[v][k], dig=base.scoms[v][k])
            ents.append(dict(kind=0, vec=v, c=(s - lo) // width, draws=[draw], com=draw['dig']))
            draw['strict'], draw['rep'] = script.is_strict_der(draw['dig']), draw['dig'] in seen
            seen.add(draw['dig'])
    for e in range(K):
        draw = dict(o=0, s=0, x=base.x[e], dig=base.coms[e])
        ents.append(dict(kind=1, vec=0, c=0, draws=[draw], com=draw['dig']))
        draw['strict'], draw['rep'] = script.is_strict_der(draw['dig']), draw['dig'] in seen
        seen.add(draw['dig'])
    bound = [(hi - lo + 1) // n - 2 * L - 1 for n in Ns]
    return tap, dict(kind='leg', S=sum(Ns), K=K, Ns=Ns, D=D, bound=bound, maxD=max(D), T1=1, ents=ents, L=L, lo=lo,
                     hi=hi, refused=0, built=lock is not None, err=err, ctor=True,
                     strict=sum(d['strict'] for e in ents for d in e['draws']),
                     rep=sum(d['rep'] and not d['strict'] for e in ents for d in e['draws']))


# --------------------------------------------------------------------------------------- the data file
class Buf(bytearray):
    def u8(self, v):
        self.append(v)
        return self

    def u16(self, v):
        self.extend(v.to_bytes(2, 'big'))
        return self

    def u32(self, v):
        self.extend(v.to_bytes(4, 'big'))
        return self

    def big(self, v):
        self.extend(v.to_bytes(32, 'big'))
        return self

    def lp(self, b):
        self.u16(len(b))
        self.extend(b)
        return self


def put_tables(buf, tap):
    for name in ('sha256', 'ripemd160', 'sha1'):
        tbl = tap.oracle[name]
        buf.u32(len(tbl))
        for inp, out in tbl.items():
            buf.lp(inp)
            buf.extend(out.ljust(32, b'\0'))


def put_seg(buf, rec, tap):
    buf.u8(1).u16(rec['E']).u8(rec['maxD']).u8(1 if rec['tags'] else 0).u8(rec['h']).u8(rec['nc'])
    buf.big(rec['bound'])
    for e in rec['ents']:
        buf.u16(e['c']).big(e['o']).big(e['s']).lp(e['x']).extend(e['com'])
        if rec['tags']: buf.extend(e['tag'])
    put_tables(buf, tap)


def put_leg(buf, rec, tap):
    buf.u8(2).u16(rec['S']).u16(rec['K']).u8(len(rec['Ns']))
    for n, d, b in zip(rec['Ns'], rec['D'], rec['bound']):
        buf.u16(n).u8(d).big(b)
    buf.u8(rec['maxD']).u16(rec['T1'])
    for e in rec['ents']:
        buf.u8(e['kind'])
        if e['kind'] == 0: buf.u8(e['vec']).u16(e['c'])
        buf.u16(len(e['draws']))
        for d in e['draws']:
            buf.big(d['o']).big(d['s']).lp(d['x']).extend(d['dig'])
            buf.u8(d['strict']).u8(d['rep'])
        buf.extend(e['com'])
    put_tables(buf, tap)


# ------------------------------------------------------------------------------- strict DER lookalikes
STRICT = [bytes([0x30, 0x11, 0x02, 0x01, 0x01, 0x02, 0x0c]) + bytes(range(0x21, 0x2d)) + b'\x01',
          bytes([0x30, 0x11, 0x02, 0x05]) + bytes(range(0x11, 0x16)) + bytes([0x02, 0x08])
          + bytes(range(0x31, 0x39)) + b'\x01',
          bytes([0x30, 0x11, 0x02, 0x0c]) + bytes(range(0x41, 0x4d)) + bytes([0x02, 0x01, 0x05]) + b'\x01']


def near_misses():
    """20-byte strings that break one rule of BIP 66 each: not strict DER, so no builder refuses them."""
    ok = STRICT[0]

    def mut(i, v):
        b = bytearray(ok)
        b[i] = v
        return bytes(b)
    out = [mut(4, 0x81),                                                    # R negative
           bytes([0x30, 0x11, 0x02, 0x00, 0x02, 0x0d]) + bytes(range(0x21, 0x2e)) + b'\x01',     # R empty
           bytes([0x30, 0x11, 0x02, 0x02, 0x00, 0x11, 0x02, 0x0b]) + bytes(range(0x21, 0x2c)) + b'\x01',  # R padded
           mut(7, 0x91),                                                    # S negative
           bytes([0x30, 0x11, 0x02, 0x0b]) + bytes(range(0x21, 0x2c)) + bytes([0x02, 0x02, 0x00, 0x11]) + b'\x01',
           mut(5, 0x03), mut(1, 0x12), mut(1, 0x10), mut(0, 0x31), mut(2, 0x03),
           bytes([0x30, 0x11, 0x02, 0x0d]) + bytes(range(0x21, 0x2e)) + bytes([0x02, 0x00]) + b'\x01']  # S empty
    for s in STRICT: assert len(s) == 20 and script.is_strict_der(s)
    for s in out: assert len(s) == 20 and not script.is_strict_der(s), s.hex()
    return out


def der_corpus(rng):
    """20-byte strings for the strict DER test: random ones, ones laid out as a signature with random
    contents, and each of those with one byte set to an edge value."""
    out = [rng.randbytes(20) for _ in range(200)] + list(STRICT) + near_misses()
    edge = (0x00, 0x01, 0x02, 0x10, 0x11, 0x12, 0x30, 0x7f, 0x80, 0xff)
    skel = []
    for lr in range(0, 14):
        for _ in range(40):
            ls = 13 - lr
            r = bytes([rng.choice((0x00, 0x01, 0x7f, 0x80, 0xff, rng.getrandbits(8)))]) + rng.randbytes(max(lr - 1, 0))
            s = bytes([rng.choice((0x00, 0x01, 0x7f, 0x80, 0xff, rng.getrandbits(8)))]) + rng.randbytes(max(ls - 1, 0))
            skel.append(bytes([0x30, 0x11, 0x02, lr]) + r[:lr] + bytes([0x02, ls]) + s[:ls] + bytes([rng.getrandbits(8)]))
    out += skel
    good = [s for s in skel if script.is_strict_der(s)] + list(STRICT)
    for s in rng.sample(good, min(len(good), 40)):
        for pos in range(20):
            for v in edge:
                m = bytearray(s)
                m[pos] = v
                out.append(bytes(m))
    return out


# ---------------------------------------------------------------------------------------------- cases
class Case:
    def __init__(self, builder, bits, name, seed, rigs=None, **expect):
        self.builder, self.bits, self.name, self.seed = builder, bits, name, seed
        self.rigs, self.expect = rigs or {}, expect
        self.kind = name.split()[0].rstrip(':')


def legacy_rigged(bits):
    D, t, K, Ns = legacy_four.LEVELS[bits]
    L = pr.bounds(max(D))[1]
    sh = lambda k: ('loop', 'sha1', k)
    rp = lambda k: ('loop', 'ripemd160', k)
    lit = lambda b: ('lit', b)
    same = lambda k: ('same', k)
    near = near_misses()
    kept = {**{sh(40 + i): lit(m) for i, m in enumerate(near[:10])},
            **{rp(30 + i): lit(m[:19] + bytes([m[19] ^ 0x40])) for i, m in enumerate(near[1:11])}}
    eight = {sh(30 + i): lit(STRICT[i // 2 % 3]) if i % 2 == 0 else same(sh(5 + i // 2)) for i in range(8)}

    def C(name, rigs, **ex):
        return Case('legacy', bits, 'rigged: ' + name, 0x5eed0000 + len(name), rigs, **ex)
    return [
        C('strict DER at scalar draws 3 and 70 and list draw 17',
          {sh(3): lit(STRICT[0]), sh(70): lit(STRICT[1]), rp(17): lit(STRICT[2])}, fired=3, strict=3, rep=0),
        C('strict DER at the first scalar draw and the last list draw',
          {sh(0): lit(STRICT[1]), rp(K - 1): lit(STRICT[0])}, fired=2, strict=2, rep=0),
        C('equal scalar commitments (draw 20 repeats 7, draw 60 repeats 1)',
          {sh(20): same(sh(7)), sh(60): same(sh(1))}, fired=2, strict=0, rep=2),
        C('list draws repeat a scalar and a list commitment',
          {rp(2): same(sh(5)), rp(9): same(rp(3))}, fired=2, strict=0, rep=2),
        C('strict DER lookalikes are kept (10 scalar, 10 list)', kept, fired=20, strict=0, rep=0),
        C('eight refusals of one entry', eight, fired=8, strict=4, rep=4),
        C('offset one past the free part', {('off', 11): ('over', 0)}, fired=1, outside='free'),
        C('offset in the next cell', {('off', 11): ('over', 2 * L + 5)}, fired=1, outside='cell'),
        C('constructor: equal scalar commitments (entries 3 and 9)', {('init', 'sha1', 9): same(('init', 'sha1', 3))},
          ctor=True, fired=1, err='two commitments are the same'),
        C('constructor: a list commitment that reads as strict DER', {('init', 'ripemd160', 12): lit(STRICT[0])},
          ctor=True, fired=1, err='a commitment reads as a strict DER signature'),
        C('constructor: strict DER lookalikes are accepted',
          {('init', 'sha1', 20): lit(near[0]), ('init', 'ripemd160', 7): lit(near[1][:19] + b'\x00')},
          ctor=True, fired=2, err=None)]


def segwit_rigged(kind, bits):
    par = seg_params(kind, bits)
    n = par['n']
    L = pr.bounds(max(par['limits']))[1]
    rp = lambda k: ('init', 'ripemd160', k)
    same = lambda k: ('same', k)

    def C(name, rigs, **ex):
        return Case(kind, bits, 'rigged: ' + name, 0x5eed0000 + len(name), rigs, **ex)
    return [
        C('two equal commitments (entries 5 and 9)', {rp(9): same(rp(5))}, fired=1, attempts=2, dups=1),
        C('equal commitments, first and last entry', {rp(n - 1): same(rp(0))}, fired=1, attempts=2, dups=1),
        C('equal commitments, adjacent entries', {rp(n - 1): same(rp(n - 2))}, fired=1, attempts=2, dups=1),
        C('three equal commitments, then a second refused key',
          {rp(7): same(rp(3)), rp(11): same(rp(3)), rp(n + 4): same(rp(n + 2))}, fired=3, attempts=3, dups=2),
        C('commitments equal but for the last byte', {rp(9): ('flip', rp(5), 19)}, fired=1, attempts=1, dups=0),
        C('offset one past the free part', {('off', 3): ('over', 0)}, fired=1, outside='free'),
        C('offset in the next cell', {('off', 3): ('over', 2 * L + 5)}, fired=1, outside='cell')]


def cases_for(builder, bits, rng, nseeds):
    out = [Case(builder, bits, 'random %d' % k, rng.getrandbits(64)) for k in range(nseeds)]
    out += [Case(builder, bits, 'fixed: rng seed %d' % s, s) for s in (0, 1, 0xFFFFFFFF)]
    return out + (legacy_rigged(bits) if builder == 'legacy' else segwit_rigged(builder, bits))


LEVELS = {'legacy': legacy_four.LEVELS, 'pins': p2wsh_pins.LEVELS, 'tags': p2wsh_tags.LEVELS}


def describe(builder, bits):
    if builder == 'legacy':
        D, t, K, Ns = legacy_four.LEVELS[bits]
        return 'legacy_four.LEVELS[%d]: %d scalars in vectors of %s, %d list secrets, D %s' % (
            bits, sum(Ns), '+'.join(map(str, Ns)), K, D)
    par = seg_params(builder, bits)
    what = '%d pins' % par['nc'] if builder == 'pins' else 'schedule %s, joins %s' % (par['sched'], par['joins'])
    return '%s.LEVELS[%d]: %d entries, %d positions (lengths %d..%d), %s' % (
        'p2wsh_pins' if builder == 'pins' else 'p2wsh_tags', bits, par['n'], len(par['limits']),
        min(par['limits']), max(par['limits']), what)


# ------------------------------------------------------------------------------------------- Lean runs
def shq(s):
    return "'" + s.replace("'", "'\\''") + "'"


def wsl(cmd, stdin=''):
    r = subprocess.run(['wsl', '-d', 'Ubuntu-24.04', '-e', 'bash', '-lc', cmd], input=stdin,
                       capture_output=True, text=True, encoding='utf-8')
    return r.returncode, r.stdout, r.stderr


def wslpath(p):
    rc, out, err = wsl('wslpath -a %s' % shq(str(pathlib.Path(p).resolve()).replace('\\', '/')))
    if rc: raise HarnessError('wslpath failed: ' + err)
    return out.strip()


AXIOMS = {}                                           # theorem of the scratch file -> axioms it depends on
META = {}                                             # what ran: the Lean version


def run_lean(tmp, data, lock):
    """Lean on the data file, in WSL, on the build tree: one line for each record."""
    (tmp / 'cases.bin').write_bytes(bytes(data))
    src = wslpath(LEAN_DIR)
    stale = ' '.join(MODEL)
    # a memory cap, so that a runaway evaluation cannot take the WSL VM down
    # the sources of the checkout and of the build tree must agree (the checkout may have CRLF line ends)
    cmd = ('export PATH=$HOME/.elan/bin:$PATH && cd %s && '
           'for f in %s; do cmp -s <(tr -d "\\r" < %s/$f) <(tr -d "\\r" < $f) || echo "STALE $f" >&2; done; '
           'cmp -s <(tr -d "\\r" < %s) <(tr -d "\\r" < $HOME/pqsb-build/pqsb-lean/PQSB/DER.lean) || echo "STALE pqsb-lean/PQSB/DER.lean" >&2; '
           'mkdir -p %s && cat > %s/Gen.lean && flock /tmp/pqsb-lean.%d.lock '
           'systemd-run --user --scope -q -p MemoryMax=4500M -p MemorySwapMax=0 '
           'lake env lean --run %s/Gen.lean %s; rc=$?; rm -rf %s; exit $rc'
           % (BUILD, stale, shq(src), shq(wslpath(ROOT / 'pqsb-lean' / 'PQSB' / 'DER.lean')), GEN, GEN, lock, GEN,
              shq(wslpath(tmp / 'cases.bin')), GEN))
    rc, stdout, err = wsl(cmd, LEAN)
    if 'STALE' in err:
        print('warning: the WSL build tree differs from the sources:\n' + err)
    rows = []
    for ln in stdout.splitlines():
        if ln.startswith("'") and ' depends on axioms: ' in ln:        # `#print axioms` of the theorems of the file
            name, ax = ln.split(' depends on axioms: ')
            AXIOMS[name.strip("'")] = [a.strip() for a in ax.strip('[]').split(',')]
            continue
        f = ln.split()
        if f and f[0] == 'V':
            META['lean'] = ' '.join(f[1:])
            continue
        if f and f[0] in ('S', 'L', 'D', 'B'):
            rows.append((f[0], int(f[1]), dict(x.split('=', 1) for x in f[2:])))
    if rc:
        raise HarnessError('Lean failed:\n' + stdout[-3000:] + err[-3000:])
    return rows


# ------------------------------------------------------------------------------------------ comparison
class Stat:
    """What was compared, and where Python and the model differ, for the cases of one level."""

    def __init__(self):
        self.n, self.bad, self.info = {}, {}, {}

    def cmp(self, prop, ok, who, detail='', n=1):
        self.n[prop] = self.n.get(prop, 0) + n
        if not ok: self.bad.setdefault(prop, []).append('%s: %s' % (who, detail))
        return ok

    def add(self, key, v=1):
        self.info[key] = self.info.get(key, 0) + v


def hx(out, k):
    return int(out[k], 16)


def check_seg(kind, rec, out, ex, attempt, st, who):
    """One attempt of a SegWit builder against the model's answers."""
    E = rec['E']
    mode = ex.get('outside') if attempt == 0 else None            # a rigged offset: 'free' or 'cell'

    def flag(prop, key, what, n=E):
        v = int(out[key])
        return st.cmp(prop, v == -1, who, 'attempt %d: %s%s' % (attempt, what, '' if v < 0 else ' (entry %d)' % v), n)
    for name, key, want in [('L', 'Lw', rec['L']), ('q', 'N', N), ('lo', 'lo', rec['lo']), ('hi', 'hi', rec['hi']),
                            ('width', 'width', rec['width']), ('free part (the bound of randbelow)', 'free', rec['bound'])]:
        st.cmp('numbers', hx(out, key) == want, who, 'attempt %d: %s: Lean %#x, Python %#x' % (
            attempt, name, hx(out, key), want))
    st.cmp('counts', (out['er110'] == '1' and out['hc'] == '1') if kind == 'pins' else
           (out['er126'] == '1' and out['hg'] == '1'), who,
           'attempt %d: %s' % (attempt, '4 <= E <= 110, c <= h, h + c <= E' if kind == 'pins' else
                                '4 <= E <= 126, h + c <= E'))
    st.cmp('counts', out['m200'] == '1', who, 'attempt %d: 2^200 <= free part' % attempt)
    flag('scalar', 'scal', 'Lean lo + c width + o differs from the scalar')
    flag('opening', 'open', 'opening(s) differs from ecc.der(r, s)')
    exact = out['hxc'] == out['slc'] == out['owc'] == '-1'          # the hypotheses of segSupp_iff
    if mode is None:
        flag('support', 'cell', 'the scalar is not in the cell that Python drew')
        flag('support', 'free_', 'the offset is not below the free part')
        st.cmp('support', out['supp'] == '1' and exact, who, 'attempt %d: Lean says the secrets are outside the '
               'sampler\'s support (exact %s)' % (attempt, exact), E)
    else:                                              # a negative control: outside the sampler, and decided
        want = int(out['free_']) >= 0 if mode == 'free' else int(out['cell']) >= 0
        st.cmp('support', want and out['supp'] == '0' and exact, who,
               'negative control (%s): cell %s, free %s, support %s, exact %s' % (
                   mode, out['cell'], out['free_'], out['supp'], exact), E)
    st.cmp('windows', out['sep'] == ('0' if rec['err'] == 'two acceptance windows overlap' else '1'), who,
           'attempt %d: Lean says the windows are %s, Python: %s' % (
               attempt, 'apart' if out['sep'] == '1' else 'not apart', rec['err'] or 'built'))
    flag('commitment', 'com', 'Lean commitment differs from the lock\'s')
    if rec['tags']: flag('tag', 'tag', 'Lean depth-1 chain value differs from the lock\'s tag')
    st.cmp('refusal', int(out['inj']) == (0 if rec['dup'] else 1), who,
           'attempt %d: Python %s, Lean says the commitments are %s' % (
               attempt, 'refused the key as equal commitments' if rec['dup'] else 'kept it (%s)' % (rec['err'] or 'built'),
               'distinct' if out['inj'] == '1' else 'not distinct'))
    st.add('attempts')
    st.add('refused attempts', rec['dup'])
    st.add('refused for another reason', (not rec['built']) and not rec['dup'])
    st.add('secrets', E)


def check_leg(rec, out, ex, st, who):
    """One key of PQSB-legacy against the model's answers."""
    S, K = rec['S'], rec['K']
    nd = sum(len(e['draws']) for e in rec['ents'])
    nsc = sum(len(e['draws']) for e in rec['ents'] if e['kind'] == 0)
    mode = ex.get('outside')                                          # a rigged offset: 'free' or 'cell'

    def flag(prop, key, what, n):
        v = int(out[key])
        return st.cmp(prop, v == -1, who, '%s%s' % (what, '' if v < 0 else ' (entry %d, draw %d)' % (v // 1000, v % 1000)), n)
    for name, key, want in [('L', 'Lw', rec['L']), ('q', 'N', N), ('lo', 'lo', rec['lo']), ('hi', 'hi', rec['hi'])]:
        st.cmp('numbers', hx(out, key) == want, who, '%s: Lean %#x, Python %#x' % (name, hx(out, key), want))
    st.cmp('counts', out['sk'] == '1' and out['m200'] == '1' and out['hL'] == '1', who,
           '9 <= S + K <= 400: %s; 2^200 <= free parts: %s; L_(D_i - 28) <= Lw: %s' % (out['sk'], out['m200'], out['hL']))
    st.cmp('vectors', out['hn'] == '-1', who, 'hn: Lean free part of vector %s differs from the bound of randbelow' % out['hn'])
    if mode != 'cell':
        st.cmp('vectors', out['hcell'] == '1', who, 'hcell: two scalars of one vector share a cell')
    flag('scalar', 'scal', 'Lean lo + c width + o differs from the scalar', nsc)
    flag('opening', 'open', 'opening(s) differs from ecc.der(r, s)', nsc)
    exact = out['hxc'] == '-1' and out['slc'] == '-1'                 # the hypotheses of the exact decision
    if mode is None:
        flag('support', 'cell', 'the scalar is not in the cell that Python drew', nsc)
        flag('support', 'free_', 'the offset is not below the free part', nsc)
        flag('support', 'cs', 'the draws of one entry are not in one cell', nsc)
        st.cmp('support', out['supp'] == '-1' and exact, who,
               'Lean says the draws are outside the sampler\'s support (first column %s, exact %s)' % (out['supp'], exact), nd)
    else:                                              # a negative control: outside what the model assumes
        free_bad, cell_bad = int(out['free_']) >= 0, int(out['cell']) >= 0
        failed = int(out['supp']) >= 0 or out['hcell'] == '0' or int(out['cs']) >= 0
        want = (free_bad and not cell_bad and int(out['supp']) >= 0) if mode == 'free' else (cell_bad and failed)
        st.cmp('support', want and exact, who, 'negative control (%s): cell %s, free %s, support %s, hcell %s, exact %s' % (
            mode, out['cell'], out['free_'], out['supp'], out['hcell'], exact), nd)
    st.cmp('windows', out['sep'] == ('0' if rec['err'] == 'two acceptance windows of one vector overlap' else '1'), who,
           'Lean says the windows of the vectors are %s, Python: %s' % (
               'apart' if out['sep'] == '1' else 'not apart', rec['err'] or 'built'))
    flag('draw commitment', 'drawcom', 'Lean commitment differs from the digest Python tested', nd)
    flag('strict DER', 'strict', 'Dset membership differs from is_strict_der', nd)
    flag('repeat', 'rep', 'repeat of an earlier kept commitment differs from `h in seen`', nd)
    st.cmp('run', out['memo'] == '1' and out['acc'] == ('1' if rec['built'] or not rec.get('ctor') else '0'), who,
           'Redraw.Accepts: the kept draws are not a run of the builder (memo %s, accepts %s)' % (out['memo'], out['acc']),
           S + K)
    flag('commitment', 'com', 'kept commitment differs from the lock\'s', S + K)
    st.add('keys')
    st.add('secrets', S + K)
    st.add('draws', nd)
    st.add('refused draws', rec['refused'])
    st.add('refused: strict DER', rec['strict'])
    st.add('refused: repeat', rec['rep'])


# -------------------------------------------------------------------------------------------- driver
class Job:
    def __init__(self, case, bits, rec, attempt, ncase, control=None):
        self.case, self.bits, self.rec, self.attempt, self.ncase, self.control = case, bits, rec, attempt, ncase, control


def mutants(rec):
    """Corrupted copies of a record, each with the comparison that has to catch it: they show that a
    line that says `same` could have said otherwise."""
    out = []

    def flip(b, i=-2):
        b = bytearray(b)
        b[i] ^= 1
        return bytes(b)

    def M(name, prop, f):
        r = copy.deepcopy(rec)
        f(r)
        out.append((name, prop, r))
    ents = lambda r: r['ents']
    if rec['kind'] == 'seg':
        M('a secret differs in one byte', 'opening', lambda r: ents(r)[2].update(x=flip(ents(r)[2]['x'])))
        M('a commitment differs in one byte', 'commitment', lambda r: ents(r)[5].update(com=flip(ents(r)[5]['com'], -1)))
        if rec['tags']:
            M('a tag differs in one byte', 'tag', lambda r: ents(r)[7].update(tag=flip(ents(r)[7]['tag'], 0)))
        M('Python says "equal commitments" of a key whose commitments are distinct', 'refusal', lambda r: r.update(dup=True))
        M('a cell differs by one', 'scalar', lambda r: ents(r)[3].update(c=ents(r)[3]['c'] + 1))
        M('an offset differs by one', 'scalar', lambda r: ents(r)[4].update(o=ents(r)[4]['o'] + 1))
        M('the bound of randbelow differs by one', 'numbers', lambda r: r.update(bound=r['bound'] + 1))
        return out
    first = next(i for i, e in enumerate(rec['ents']) if len(e['draws']) > 1)

    def keep_refused(r):
        ents(r)[first]['draws'] = ents(r)[first]['draws'][:-1]
        r['T1'] = max(len(e['draws']) for e in ents(r))
    M('a secret differs in one byte', 'opening', lambda r: ents(r)[10]['draws'][-1].update(x=flip(ents(r)[10]['draws'][-1]['x'])))
    M('a kept commitment differs in one byte', 'commitment', lambda r: ents(r)[20].update(com=flip(ents(r)[20]['com'], -1)))
    M('a refused draw is kept (the last draw of an entry is dropped)', 'run', keep_refused)
    M('Python says "strict DER" of a commitment that is not', 'strict DER',
      lambda r: ents(r)[30]['draws'][0].update(strict=not ents(r)[30]['draws'][0]['strict']))
    M('Python says "repeat" of a commitment that is not', 'repeat',
      lambda r: ents(r)[40]['draws'][0].update(rep=not ents(r)[40]['draws'][0]['rep']))
    M('a digest differs in one byte', 'draw commitment',
      lambda r: ents(r)[50]['draws'][0].update(dig=flip(ents(r)[50]['draws'][0]['dig'], -1)))
    M('a cell differs by one', 'scalar', lambda r: ents(r)[5].update(c=ents(r)[5]['c'] + 1))
    M('a vector\'s bound of randbelow differs by one', 'vectors', lambda r: r.update(bound=[r['bound'][0] + 1] + r['bound'][1:]))
    return out


def check_expect(case, tap, recs, st, who):
    ex = case.expect
    pairs = [('fired', len(tap.fired), 'rigs fired'),
             ('attempts', len(recs), 'attempts of the builder'),
             ('dups', sum(r.get('dup', False) for r in recs), 'attempts refused as equal commitments'),
             ('strict', recs[0].get('strict'), 'draws refused as strict DER'),
             ('rep', recs[0].get('rep'), 'draws refused as repeats'),
             ('maxdraws', recs[0].get('T1'), 'most draws of one entry'),
             ('err', recs[0].get('err'), 'refusal of the lock')]
    for key, got, what in pairs:
        if key in ex: st.cmp('expected', got == ex[key], who, '%s: %s, planned %s' % (what, got, ex[key]))
    if case.kind in ('random', 'fixed'):                  # a key of the sampler is never refused for another reason
        st.cmp('expected', len(recs) == 1 and recs[0]['built'], who,
               '%d keys, the last %s' % (len(recs), 'built' if recs[-1]['built'] else 'refused: %s' % recs[-1]['err']))


def build_jobs(builder, bits, cases, body, stat):
    """Run Python's builder on every case of a level, write what it did for Lean."""
    jobs = []
    for ncase, case in enumerate(cases):
        who = '%s %d, %s' % (builder, bits, case.name)
        if builder == 'legacy' and case.expect.get('ctor'):
            tap, rec = legacy_ctor(bits, case.seed, case.rigs)
            recs = [rec]
            put_leg(body, rec, tap)
        elif builder == 'legacy':
            tap, res = legacy_build(bits, case.seed, case.rigs)
            recs = [legacy_record(bits, tap, res)]
            put_leg(body, recs[0], tap)
        else:
            tap, atts = segwit_build(builder, bits, case.seed, case.rigs)
            recs = [seg_record(builder, bits, a) for a in atts]
            for r in recs: put_seg(body, r, tap)
        check_expect(case, tap, recs, stat, who)
        for a, r in enumerate(recs):
            jobs.append(Job(case, bits, r, a, ncase))
            jobs[-1].tap = tap
    return jobs


TOT = {}                                              # per builder: what was run and compared

PROPS = {'legacy': ['numbers', 'counts', 'vectors', 'scalar', 'opening', 'support', 'windows', 'draw commitment', 'strict DER',
                    'repeat', 'run', 'commitment', 'expected'],
         'pins': ['numbers', 'counts', 'scalar', 'opening', 'support', 'windows', 'commitment', 'tag', 'refusal', 'expected'],
         'tags': ['numbers', 'counts', 'scalar', 'opening', 'support', 'windows', 'commitment', 'tag', 'refusal', 'expected']}


def py_summary(case, recs):
    if recs[0]['kind'] == 'leg':
        r = recs[0]
        what = ['%d draws for %d entries' % (sum(len(e['draws']) for e in r['ents']), r['S'] + r['K'])]
        if r['refused']: what.append('%d refused (%d strict DER, %d repeats)' % (r['refused'], r['strict'], r['rep']))
        if not r['built']: what.append('lock refused: ' + r['err'])
        return ', '.join(what)
    what = ['%d key%s' % (len(recs), '' if len(recs) == 1 else 's')]
    for k, r in enumerate(recs):
        if r['dup']: what.append('key %d refused: equal commitments' % k)
        elif not r['built']: what.append('key %d refused: %s' % (k, r['err']))
    return ', '.join(what)


def lean_summary(case, rows):
    if rows[0][2].get('acc') is not None:
        o = rows[0][2]
        return 'run %s, support %s, cells %s' % ('accepted' if o['acc'] == '1' else 'REJECTED',
                                                 'in' if o['supp'] == '-1' else 'out at draw column %s' % o['supp'],
                                                 'distinct' if o['hcell'] == '1' else 'shared')
    return 'injective %s, support %s' % (','.join(r[2]['inj'] for r in rows), ','.join('in' if r[2]['supp'] == '1' else 'out' for r in rows))


def run_builder(builder, levels, nseeds, rng, tmp, lock, extras=()):
    """Python's builder and the model on every case of every level of one builder. Returns the number
    of differences."""
    stats, jobs, order = {}, [], []
    body, t0 = Buf(), time.time()
    for bits in levels:
        stats[bits] = Stat()
        cases = cases_for(builder, bits, rng, nseeds)
        jobs += build_jobs(builder, bits, cases, body, stats[bits])
        order.append((bits, cases))
    # controls: corrupted copies of an honest key (of a rigged one with refusals, for PQSB-legacy)
    src = next(j for j in jobs if j.case.kind == ('rigged' if builder == 'legacy' else 'fixed') and j.attempt == 0
               and (builder != 'legacy' or j.rec['refused']))
    nreal = len(jobs)
    for name, prop, mrec in mutants(src.rec):
        (put_leg if builder == 'legacy' else put_seg)(body, mrec, src.tap)
        jobs.append(Job(Case(builder, src.bits, 'control: ' + name, 0), src.bits, mrec, 0, -1, (name, prop)))
    data = Buf().u32(len(jobs) + len(extras))
    for x in extras: data.extend(x)
    data.extend(body)
    print('\n%s: %d keys built in %.0f s, %d KB for Lean' % (builder, len(jobs), time.time() - t0, len(data) // 1024),
          flush=True)
    t0 = time.time()
    rows = run_lean(tmp, data, lock)
    print('%s: Lean answered in %.0f s' % (builder, time.time() - t0), flush=True)
    if len(rows) != len(jobs) + len(extras):
        raise HarnessError('Lean printed %d records for %d' % (len(rows), len(jobs) + len(extras)))
    extra_rows = rows[:len(extras)]
    rows = rows[len(extras):]
    per_case, controls = {}, []
    for job, (kind, idx, out) in zip(jobs, rows):
        if job.control:                                   # a corrupted record: the comparison must catch it
            ctl = Stat()
            if builder == 'legacy':
                check_leg(job.rec, out, {}, ctl, 'control')
            else:
                check_seg(builder, job.rec, out, {}, 0, ctl, 'control')
            controls.append((job.control[0], job.control[1], bool(ctl.bad.get(job.control[1]))))
            continue
        st = stats[job.bits]
        who = '%s %d, %s' % (builder, job.bits, job.case.name)
        before = sum(len(v) for v in st.bad.values())
        if builder == 'legacy':
            check_leg(job.rec, out, job.case.expect, st, who)
        else:
            check_seg(builder, job.rec, out, job.case.expect, job.attempt, st, who)
        per_case.setdefault((job.bits, job.ncase), []).append((job, out, sum(len(v) for v in st.bad.values()) - before))
    diffs = 0
    TOT[builder] = dict(levels=len(order), cases=sum(len(c) for _, c in order), keys=0, secrets=0, draws=0,
                        compared=sum(sum(s.n.values()) for s in stats.values()), controls=len(controls))
    for st in stats.values():
        TOT[builder]['keys'] += st.info.get('keys', st.info.get('attempts', 0))
        TOT[builder]['secrets'] += st.info.get('secrets', 0)
        TOT[builder]['draws'] += st.info.get('draws', 0)
    for bits, cases in order:
        st = stats[bits]
        print('\n%s level %d\n  %s' % (builder, bits, describe(builder, bits)))
        kinds = {}
        for ncase, case in enumerate(cases):
            got = per_case[(bits, ncase)]
            kinds[case.kind] = kinds.get(case.kind, 0) + 1
            if case.kind != 'random':
                new = sum(g[2] for g in got)
                recs = [g[0].rec for g in got]
                print('  %-62s %s  py: %s; Lean: %s' % (case.name, 'ok' if not new else 'DIFFERS',
                                                         py_summary(case, recs),
                                                         lean_summary(case, [(None, None, g[1]) for g in got])))
        info = st.info
        line = ', '.join('%d %s' % (v, k) for k, v in kinds.items())
        if builder == 'legacy':
            print('  %s: %d keys, %d secrets, %d draws (%d refused: %d strict DER, %d repeats)' % (
                line, info['keys'], info['secrets'], info['draws'], info['refused draws'],
                info['refused: strict DER'], info['refused: repeat']))
        else:
            print('  %s: %d keys built (%d refused as equal commitments, %d for another reason), %d secrets' % (
                line, info['attempts'], info['refused attempts'], info['refused for another reason'], info['secrets']))
        for prop in PROPS[builder]:
            d = st.bad.get(prop, [])
            print('  %-16s %s' % (prop, ('same (%d compared)' % st.n.get(prop, 0)) if not d else
                                 '%d DIFFER, e.g. %s' % (len(d), d[0])))
            diffs += len(d)
        sys.stdout.flush()
    print('\n%s: the comparisons catch corrupted records (%d of %d caught, by the comparison named)' % (
        builder, sum(c[2] for c in controls), len(controls)))
    for name, prop, caught in controls:
        print('  %-72s %s' % (name, ('caught by %s' % prop) if caught else 'NOT CAUGHT by %s' % prop))
    diffs += sum(not c[2] for c in controls)
    return diffs, extra_rows


def run_corpus(corpus, strings):
    """The row of the strict DER test, compared with is_strict_der."""
    want = ''.join('1' if len(s) == 20 and script.is_strict_der(s) else '0' for s in strings)
    got = corpus[2]['bits']
    bad = [i for i, (a, b) in enumerate(zip(want, got)) if a != b]
    n1 = want.count('1')
    print('\nstrict DER: %d strings of 20 bytes (%d read as strict DER, %d do not)' % (len(strings), n1, len(strings) - n1))
    print('  %-16s %s' % ('Dset membership', 'same (%d compared)' % len(strings) if not bad and len(got) == len(want) else
                         '%d DIFFER, e.g. %s: is_strict_der %s, Lean %s' % (
                             len(bad) or 1, strings[bad[0]].hex() if bad else '-', want[bad[0]] if bad else '-',
                             got[bad[0]] if bad else '-')))
    return len(bad) + (len(got) != len(want))


def edge_points():
    """(maxD, n) at the edge of the test of the free part: the largest n whose free part holds 2^200
    values, and its neighbours, for the longest position of the locks (59) and a shorter one."""
    pts = []
    for D in (59, 58):
        L = pr.bounds(D)[1]
        lo, hi = L + 1, (N - 1) // 2 - L
        ok = lambda n: (hi - lo + 1) // n - 2 * L - 1 >= 1 << 200
        a, b = 1, 1 << 20
        while a < b:                                      # the largest n with ok(n)
            mid = (a + b + 1) // 2
            a, b = (mid, b) if ok(mid) else (a, mid - 1)
        pts += [(D, n) for n in ((4, 79, 113) if D == 59 else ()) + (a - 1, a, a + 1, a + 2)]
    return pts


def edge_guard(builder, maxD, n):
    """Whether generate gets past its test of the free part (it raises 'too narrow' before it draws)."""
    try:
        if builder == 'legacy':
            legacy_four.Lock.generate((maxD,) * 4, (4, 4, 4), 206, (n, 30, 30, 30))
        else:
            p2wsh.Lock.generate((maxD,) * 9, n)
    except Exception as e:                                # whatever comes after the test is not what is asked
        return 'too narrow' not in str(e)
    return True


def run_edges(builder, pts, row):
    """The row of the test of the free part, compared with what generate does."""
    py = ''.join('1' if edge_guard(builder, D, n) else '0' for D, n in pts)
    got = row[2]['bits']
    bad = [i for i, (a, b) in enumerate(zip(py, got)) if a != b]
    print('\n%s: the test of the free part (2^200 <= free part) at %d edge points' % (builder, len(pts)))
    print('  %-16s %s' % ('free part test', ('same (%d compared)' % len(pts)) if not bad and len(got) == len(py) else
                          '%d DIFFER, e.g. D %d, n %d: generate %s, Lean %s' % (
                              len(bad), *pts[bad[0]], 'builds' if py[bad[0]] == '1' else 'refuses',
                              'accepts' if got[bad[0]] == '1' else 'refuses')))
    print('  ' + ', '.join('n=%d (D %d): %s' % (n, D, 'passes' if c == '1' else 'refused') for (D, n), c in zip(pts, py)))
    return len(bad) + (len(got) != len(py))


class Tee:
    def __init__(self, *files):
        self.files = files

    def write(self, s):
        for f in self.files: f.write(s)

    def flush(self):
        for f in self.files: f.flush()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--seeds', type=int, default=10, help='random seeds per level (default 10)')
    ap.add_argument('--rng', type=int, help='seed of the random cases (default: random)')
    ap.add_argument('--builders', nargs='+', choices=sorted(LEVELS), default=['legacy', 'pins', 'tags'])
    ap.add_argument('--levels', type=int, nargs='+', help='only these levels (default: every level of each builder)')
    ap.add_argument('--lock', type=int, choices=(1, 2), default=1, help='which of the two Lean job locks to take')
    ap.add_argument('--log', default=str(LOG), help='where the output is also written (default: %s)' % LOG.name)
    args = ap.parse_args()
    logf = open(args.log, 'w', encoding='utf-8')
    sys.__stdout__.reconfigure(errors='replace')            # a Lean message must not break the console
    sys.stdout = Tee(sys.__stdout__, logf)
    t0 = time.time()
    rngseed = args.rng if args.rng is not None else int.from_bytes(os.urandom(8), 'big')
    rng = random.Random(rngseed)
    try:
        head = subprocess.run(['git', '-C', str(ROOT), 'rev-parse', '--short', 'HEAD'], capture_output=True,
                              text=True).stdout.strip() or '?'
    except OSError:
        head = '?'
    print('builder_conformance.py: random cases from --rng %d; checkout %s, Python %s, %s' % (
        rngseed, head, sys.version.split()[0], time.strftime('%Y-%m-%d %H:%M')), flush=True)
    diffs = 0
    try:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            strings = der_corpus(rng)
            pts = edge_points()
            der = Buf().u8(3).u32(len(strings))
            for s in strings: der.extend(s)
            edge = Buf().u8(4).u16(len(pts))
            for D, n in pts: edge.u8(D).u32(n)
            for builder in args.builders:
                levels = [b for b in sorted(LEVELS[builder]) if not args.levels or b in args.levels]
                if not levels: continue
                extras = (der, edge) if builder == args.builders[0] else (edge,)
                d, rows = run_builder(builder, levels, args.seeds, rng, tmp, args.lock, extras)
                diffs += d
                if len(extras) == 2: diffs += run_corpus(rows[0], strings)
                diffs += run_edges('legacy' if builder == 'legacy' else 'segwit', pts, rows[-1])
    except HarnessError as e:
        print('\nharness error: %s' % e)
        sys.exit(2)
    print('\ntotals')
    for b, t in TOT.items():
        print('  %-7s %2d levels, %3d cases, %4d keys, %6d secrets%s, %7d comparisons' % (
            b, t['levels'], t['cases'], t['keys'], t['secrets'], ', %6d draws' % t['draws'] if t['draws'] else '',
            t['compared']))
    axioms = sorted({a for v in AXIOMS.values() for a in v})
    print('  Lean %s; theorems of the scratch file: %s' % (META.get('lean', '?'), ', '.join(sorted(AXIOMS))))
    print('  axioms they depend on: %s' % ', '.join(axioms))
    if 'sorryAx' in axioms: diffs += 1
    print('\n%s; %.0f s' % ('every comparison agrees' if not diffs else '%d DIFFERENCES' % diffs, time.time() - t0))
    sys.exit(1 if diffs else 0)


if __name__ == '__main__':
    main()
