"""Compare the Favilla KEY's code (pqv_derive in g0/src/pqv.c of favilla-key) with its Lean model
(PQSB/FavillaKey64.lean, Chain/FavKey64Basic.lean with the 64-byte seed and root; with --model32
PQSB/FavillaKeyBasic.lean, Chain/FavKeyBasic.lean, PQSB/FavillaKey.lean), vault by vault.

The code. A small C harness (HARNESS below) is linked in WSL with g0/src/pqv.c of a favilla-key
clone and its own dependencies (g0/lib/g0crypto: SHA256, SHA512/HMAC, RIPEMD160; the vendored
g0/lib/secp256k1), as g0/tests/run_pqv.sh builds them, with the same sanitizers. favilla-key is
GPL-3.0: nothing of it is copied here, the clone is an argument, and the build happens in a
temporary directory. pqv.c is compiled unchanged, except that its two calls hmac_sha512 and
hash160 go through wrappers of the harness (-D on the command line): the wrappers call the real
functions, print the key and the message of every call of hmac_sha512, record the last counter
drawn for each "scal" entry and for "ckey", and, for the rigged cases only, replace given
answers. For a seed, an index and a level the harness prints the calls of hmac_sha512, the
return code of pqv_derive and, for every entry j, the last counter drawn, the scalar s_j, its
DER opening, its commitment and pqv_coarse(s_j) = s_j >> 204. The cell of entry j is read back
from the scalar, (s_j - lo) / width (the offset is below spread < width).

The model. Lean evaluates, with `lake env lean --run` on a scratch file of the WSL build tree
(deleted afterwards), the model's `vaultSeed64` (what `keyGen64` returns for the words, the
model with the seed and the root of 64 bytes, PQSB/FavillaKey64.lean) with
`keyTry (keyBits L 79) (freeWidth L 79)`, `keySec L cells`, `ckeyOk ck`, `segwitLen`,
`enc segwitTag`, `dec segwitTag`, for L = 2^247 - 1, 79 entries, 66 tries (C = 65), and decides
its `Vault.made` (`madeSeed64`: a decision procedure of the scratch file, built from
`vaultOf_of_samples` and `not_ok_vaultOf`, so Lean checks that it decides that proposition).
With --model32 it evaluates the model with 32-byte seed and root instead (`vaultSeed`,
`madeSeed`, PQSB/FavillaKey.lean). The oracle H is a table that Python fills:
  * the seed and root points: the 64-byte seed of the case and root =
    HMAC-SHA512("Favilla PQSB lock v1", seed) (hashlib). The 64-byte model answers half b of
    the seed (`seedPt64 () b`) with its first (b = false) or last 32 bytes. The 32-byte model
    answers the seed point with the first 32 bytes of the seed and the root point with the
    first 32 bytes of the root.
  * item points: the first 32 bytes of HMAC-SHA512(root, tag | index | level | item | ctr),
    keyed by the whole 64-byte root, computed here with hashlib (not by the C code), for every
    "scal" entry and counter 0..65, every "perm" item and every "ckey" counter. The 32-byte
    model answers the item points under the first 32 bytes of the root with these values, and
    every other key with zero.
  * the 64-byte model, digit by digit: byte i of its answer at half b of the root of a seed s
    (`rootPt64 s b`) is byte i of half b of the root, plus 1 when byte i of s differs from byte
    i of the seed (in either half); byte i of its answer at an item under a root r
    (`itemPt64 r j`) is byte i of the value above, plus 1 when byte i of r differs from byte i of
    the root. So it answers the true seed and root with the values above, and any other seed or
    root with a different value at every byte where they differ. The answer at the last half of
    an item is zero. (Lean evaluates an answer again at each byte read; comparing whole keys,
    as the 32-byte model does, made a 64-byte vault take about 3 minutes.)
  * chain points: SHA256 of each opening that the code printed, and RIPEMD160 of that digest
    (hashlib), the 20 bytes padded to 32. A Lean opening that differs from the code's finds no
    entry (the answer is zero), so it shows as a different commitment as well.
The other items are I = perm(0..78) + ckey(0..65), ck c = ckey c, and the cells are the code's
Fisher-Yates on the perm values (j = aval(perm i) mod (i + 1), i = 78 .. 1), computed in Lean
from the item values; the theorems hold for any cells function of the other values, and the
vault is evaluated with the constant function of this case's order, which is the Fisher-Yates
function at the only argument the model reads. Per entry Lean prints the first counter that
keyTry accepts, the cell, `scalar L 79 cell o` for the offset o of `samples`, the secret
`v.key.1 j` (the opening), the commitment `v.key.2 j` and `topBits` of the scalar; the scratch
file proves that `leakOf` of the secret, the first half of `keyLeak`, is that `topBits`.
Lean also prints, for every item j of the KEY (perm i, ckey c, scal j c), the 17 bytes
`pqvBytes (itemMsg index level (keyMsgI index level) j)` of PQSB/FavillaKeyMsg.lean, the message
of `draw` in the model, for the case's index and level.

Compared, per entry: counter, cell, scalar, opening, commitment, s >> 204 (code's pqv_coarse,
Python's s >> 204 of the code's scalar, Lean's topBits); per vault: made (code: PQV_OK) and the
co-signature key's counter; and the calls of hmac_sha512: 'hmac key' (the code computes the root
once, as HMAC-SHA512 keyed by the label on the 64-byte seed, and keys every other call by the
whole 64-byte root), 'message' (every other call hashes a 17-byte message that is, byte for byte,
Lean's message of an item, the items distinct and in the order of the code's loops: perm 78..1,
then for each entry j the tries 0 .. its last counter, then the co-signature key's tries).
Cases, for levels 80 and 88: random seeds and indices, four fixed
seeds, and rigged answers (the oracle of both sides changed the same way): the sampler's edges
(65 rejected tries, a try equal to spread, spread - 1, high bits set above the 248 kept bits,
offset 0), a scalar that accepts no try, a co-signature key that is never valid or valid only at
the last try, perm values 0 and 2^256 - 1, and two equal commitments (hash160 of the code and the
RIPEMD160 answer of the model changed the same way).

Lean runs in WSL on the build tree of check.sh, which must hold a built
Introspection.PQSB.FavillaKey64 and Introspection.PQSB.FavillaKeyMsg (check.sh
Introspection/PQSB/FavillaKey64.lean --build, and the same for FavillaKeyMsg); WSL needs
gcc. Lean interprets the model: the 64-byte model took 31 s for 11 vaults (--seeds 1, one
level); the 32-byte model takes about 30 s per vault (its default run, 2 x 60 vaults, took
68 minutes), in one Lean job capped at 4.5 GB.

    python Paper/introspection-lean/scripts/pqv_conformance.py FAVILLA_KEY_CLONE [--seeds 50]
        [--levels 80 88] [--model32]
    python Paper/introspection-lean/scripts/pqv_conformance.py FAVILLA_KEY_CLONE --dump SEEDHEX INDEX LEVEL
"""
import argparse
import hashlib
import hmac
import os
import pathlib
import random
import subprocess
import sys
import tempfile

LEAN_DIR = pathlib.Path(__file__).resolve().parents[1]       # Paper/introspection-lean
BUILD = '~/pqsb/Paper/introspection-lean'                      # the WSL mirror of this checkout (~/pqsb-sync.sh)
GEN = '.pqv_conformance'                                       # scratch directory in it
MODEL = ['Introspection/PQSB/FavillaKeyBasic.lean', 'Introspection/PQSB/FavillaKey.lean',
         'Introspection/Malleable/Chain/FavKeyBasic.lean', 'Introspection/PQSB/FavillaKey64.lean',
         'Introspection/Malleable/Chain/FavKey64Basic.lean',
         'Introspection/Malleable/Chain/Derive64.lean', 'Introspection/PQSB/FavillaKeyMsg.lean']

N_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
E, TRIES = 79, 66
LW = 2 ** 247 - 1
LO = LW + 1
WIDTH = ((N_ORDER - 1) // 2 - LW - LO + 1) // E
SPREAD = WIDTH - 2 * LW - 1
assert SPREAD == 274822996607554261290121008723151680028758378880060454797115019851724401705  # freeWidth_key
LABEL = b'Favilla PQSB lock v1'

HARNESS = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "pqv.h"
#ifndef PQV_N
#define PQV_N PQV_N_PINS /* pqv.h after 09174b0 splits PQV_N into PQV_N_PINS and PQV_N_TAGS */
#endif
#include "sha512.h"
#include "ripemd160.h"

void secp256k1_default_illegal_callback_fn(const char *m, void *d) { (void)d; fprintf(stderr, "ILLEGAL: %s\n", m); abort(); }
void secp256k1_default_error_callback_fn(const char *m, void *d) { (void)d; fprintf(stderr, "ERROR: %s\n", m); abort(); }

typedef struct { char tag[4]; unsigned item, ctr; uint8_t v[32]; } rig_t;
static rig_t rigs[512];
static int nrigs, last_scal[PQV_N], last_ckey, hcalls, coll_a, coll_b;
static uint8_t saved[20];

static unsigned be32(const uint8_t *p) { return (unsigned)p[0] << 24 | (unsigned)p[1] << 16 | (unsigned)p[2] << 8 | p[3]; }
static void phex(const uint8_t *p, size_t n) { if (!n) putchar('-'); for (size_t i = 0; i < n; i++) printf("%02x", p[i]); }

/* pqv.c calls these through -Dhmac_sha512=rig_hmac_sha512 -Dhash160=rig_hash160 */
void rig_hmac_sha512(const uint8_t *key, size_t klen, const uint8_t *msg, size_t mlen, uint8_t out[64]) {
    hmac_sha512(key, klen, msg, mlen, out);
    printf("H "); phex(key, klen); putchar(' '); phex(msg, mlen); putchar('\n');   /* every call */
    if (mlen != 17) return;                                    /* the root */
    unsigned item = be32(msg + 9), ctr = be32(msg + 13);
    if (!memcmp(msg, "scal", 4) && item < PQV_N) last_scal[item] = (int)ctr;
    if (!memcmp(msg, "ckey", 4)) last_ckey = (int)ctr;
    for (int i = 0; i < nrigs; i++)
        if (!memcmp(rigs[i].tag, msg, 4) && rigs[i].item == item && rigs[i].ctr == ctr) memcpy(out, rigs[i].v, 32);
}
void rig_hash160(const uint8_t *d, size_t n, uint8_t out[20]) {
    hash160(d, n, out);
    if (hcalls == coll_a) memcpy(saved, out, 20);
    if (hcalls == coll_b) memcpy(out, saved, 20);
    hcalls++;
}

static int unhex(const char *h, uint8_t *o, size_t n) {
    if (strlen(h) != 2 * n) return 0;
    for (size_t i = 0; i < n; i++) { unsigned v; if (sscanf(h + 2 * i, "%2x", &v) != 1) return 0; o[i] = (uint8_t)v; }
    return 1;
}

int main(void) {
    secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    static pqv_lock_t L;
    char seedhex[129], tag[5], vh[65]; unsigned index, level;
    while (scanf("%128s %u %u %d %d %d", seedhex, &index, &level, &coll_a, &coll_b, &nrigs) == 6) {
        uint8_t seed[64];
        if (!unhex(seedhex, seed, 64) || nrigs < 0 || nrigs > 512) return 2;
        for (int i = 0; i < nrigs; i++) {
            if (scanf("%4s %u %u %64s", tag, &rigs[i].item, &rigs[i].ctr, vh) != 4 || !unhex(vh, rigs[i].v, 32)) return 2;
            memcpy(rigs[i].tag, tag, 4);
        }
        for (int j = 0; j < PQV_N; j++) last_scal[j] = -1;
        last_ckey = -1; hcalls = 0;
        int rc = pqv_derive(ctx, seed, index, (uint8_t)level, &L);
        printf("RC %d %d\n", rc, last_ckey);
        for (int j = 0; j < PQV_N; j++) {
            uint8_t co[7]; pqv_coarse(L.s[j], co);
            printf("S %d %d ", j, last_scal[j]); phex(L.s[j], 32); putchar(' ');
            phex(L.open[j], L.open_len[j]); putchar(' '); phex(L.com[j], L.open_len[j] ? 20 : 0); putchar(' ');
            phex(co, 7); putchar('\n');
        }
        printf("END\n");
    }
    secp256k1_context_destroy(ctx);
    return 0;
}
'''

FLAGS = ('-O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all '
         '-Isrc -Ilib/secp256k1/include -Ilib/secp256k1/src -Ilib/secp256k1 -Ilib/g0crypto '
         '-DECMULT_WINDOW_SIZE=2 -DCOMB_BLOCKS=2 -DCOMB_TEETH=5 -DENABLE_MODULE_EXTRAKEYS=1 '
         '-DENABLE_MODULE_SCHNORRSIG=1 -DENABLE_MODULE_ECDH=1 -DENABLE_MODULE_RECOVERY=1 '
         '-DUSE_EXTERNAL_DEFAULT_CALLBACKS=1')
LIBS = ('lib/g0crypto/sha256.c lib/g0crypto/sha512.c lib/g0crypto/ripemd160.c lib/secp256k1/src/secp256k1.c '
        'lib/secp256k1/src/precomputed_ecmult.c lib/secp256k1/src/precomputed_ecmult_gen.c')

LEAN = r'''
import Introspection.PQSB.FavillaKey64
import Introspection.PQSB.FavillaKeyMsg
import Std.Data.HashMap

/-! Scratch file of scripts/pqv_conformance.py: the KEY's model on oracle answers from a file. -/
open Introspection.PQSB Introspection.Malleable Introspection.Malleable.Chain
  Introspection.Malleable.Chain.Fav Introspection.Malleable.Chain.FavKey

abbrev Lw : ℕ := 2 ^ 247 - 1
/-- The other items: `perm i` and `ckey c`. -/
abbrev OI := Fin 79 ⊕ Fin 66
abbrev P := @@P@@

def ck (c : Fin (65 + 1)) : OI := .inr c
def kt : Answer → Option (Fin (freeWidth Lw 79)) := keyTry (keyBits Lw 79) (freeWidth Lw 79)

/-- The cell order of `pqv_derive`: Fisher-Yates on the perm values, `j = r mod (i + 1)`. -/
def fisherYates (w : OI → Answer) : Array ℕ :=
  (List.range 78).foldl (fun a k =>
    let i := 78 - k
    a.swapIfInBounds i (aval (w (.inl (Fin.ofNat 79 i))) % (i + 1))) (Array.range 79)

def cellsOf (t : Array ℕ) : (OI → Answer) → Fin 79 → Fin 79 := fun _ j => Fin.ofNat 79 (t.getD j 0)

section gen
variable {Mn I R B D Y : Type} {E C : ℕ} [DecidableEq B] [Inhabited R]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (decode : Y → Option R)
  (sec : (I → Y) → Fin E → R → B) (okc : (I → Y) → Prop) [DecidablePred okc]

/-- `made` of the vault of the item values `v`, decided: when the sampler gives the offsets `o`,
    the vault is `offVault` of them (`vaultOf_of_samples`); otherwise it is not `ok`
    (`not_ok_vaultOf`). Stated for any arguments, so that elaboration never evaluates a
    concrete vault. -/
def madeOf (v : Item I E C → Y) (H : Pt D Mn Y (Item I E C) → Y) :
    Decidable (vaultOf len enc dec decode sec okc v H).made :=
  match h : samples decode (scalOf v) with
  | some o =>
    decidable_of_iff (okc (otherOf v) ∧
        (List.ofFn (pkOf len (chainPt enc) dec H fun i => sec (otherOf v) i (o i))).Nodup)
      (by rw [vaultOf_of_samples len enc dec decode sec okc h H]
          exact and_congr_right' List.nodup_ofFn)
  | none => isFalse fun hm => not_ok_vaultOf len enc dec decode sec okc h H hm.1

/-- `made` of what `keyGen` returns for the seed `k`. -/
def madeSeed (k : Y) (H : Pt D Mn Y (Item I E C) → Y) :
    Decidable (vaultSeed len enc dec decode sec okc k H).made :=
  madeOf len enc dec decode sec okc (fun j => H (itemPt (H (rootPt k)) j)) H

/-- `made` of what `keyGen64` returns for the 64-byte seed `k`. -/
def madeSeed64 (k : Y × Y) (H : Pt64 D Mn Y (Item I E C) → Y) :
    Decidable (vaultSeed64 len enc dec decode sec okc k H).made :=
  madeOf len enc dec decode sec okc
    (fun j => H (itemPt64 (H (rootPt64 k false), H (rootPt64 k true)) j)) H

end gen

instance (y : Answer) : Decidable (keyValid y) :=
  decidable_of_iff (0 < aval y ∧ aval y < curveOrder) Iff.rfl

instance {I : Type} {C : ℕ} (ck : Fin (C + 1) → I) : DecidablePred (ckeyOk ck) := fun w =>
  decidable_of_iff (∃ c, keyValid (w (ck c))) Iff.rfl

/-- The leak of a secret (`keyLeak`) is `topBits` of its scalar. -/
theorem leak_eq (cells : (OI → Answer) → Fin 79 → Fin 79) (w : OI → Answer) (i : Fin 79)
    (o : Fin (freeWidth Lw 79)) :
    leakOf (keySec Lw cells w i o) = topBits (scalar Lw 79 (cells w i) o) := by
  rw [keySec, leakOf, unopen_opening (scalar_lt Lw (cells w i).2 o.2)]

def b8 (d : ByteArray) (i : ℕ) : ℕ := (d.get! i).toNat
def answerAt (d : ByteArray) (off : ℕ) : Answer := fun i => Fin.ofNat 256 (b8 d (off + i.val))
def zeroA : Answer := fun _ => 0
def hexN (w n : ℕ) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (w - s.length) '0') ++ s
def hexB (l : List Byte) : String := String.join (l.map fun b => hexN 2 b.val)
def optS : Option ℕ → String
  | some n => toString n
  | none => "-1"

def main (args : List String) : IO Unit := do
  let d ← IO.FS.readBinFile args[0]!
  let mut off := 2
  for _ in [0:b8 d 0 * 256 + b8 d 1] do
    let s0 := answerAt d off
    let s1 := answerAt d (off + 32)
    let r0 := answerAt d (off + 64)
    let r1 := answerAt d (off + 96)
    let S := off + 128
    let Pp := S + 79 * 66 * 32
    let K := Pp + 79 * 32
    let T := K + 66 * 32
    let mut sha : Std.HashMap (List Byte) Answer := {}
    let mut rip : Std.HashMap (List Byte) Answer := {}
    let mut q := T + 1
    for _ in [0:b8 d T] do
      let len := b8 d q
      let op := (List.range len).map fun i => (Fin.ofNat 256 (b8 d (q + 1 + i)) : Byte)
      let s := answerAt d (q + 1 + len)
      sha := sha.insert op s
      rip := rip.insert (List.ofFn s) (answerAt d (q + 33 + len))
      q := q + 65 + len
    -- the vault's index and level, then the next record
    let index : Fin (2 ^ 32) :=
      Fin.ofNat _ (((b8 d q * 256 + b8 d (q + 1)) * 256 + b8 d (q + 2)) * 256 + b8 d (q + 3))
    let level : Byte := Fin.ofNat 256 (b8 d (q + 4))
    off := q + 5
    let shaT := sha
    let ripT := rip
    let item : Item OI 79 65 → Answer := fun
      | .inl (.inl i) => answerAt d (Pp + 32 * i.val)
      | .inl (.inr c) => answerAt d (K + 32 * c.val)
      | .inr (i, c) => answerAt d (S + 32 * (66 * i.val + c.val))
    let H : P → Answer := fun
      | .inl (.sha256, b) => shaT.getD b.val zeroA
      | .inl (.ripemd160, b) => ripT.getD b.val zeroA
      | .inl (.sha1, _) => zeroA
@@H@@
@@V@@
    let w := otherOf v
    let cells := cellsOf (fisherYates w)
@@KEY@@
    let o := samples kt (scalOf v)
    let kc := (List.finRange 66).findIdx? fun c => decide (keyValid (w (ck c)))
    let fmt := fun (s : ℕ) (x c : Bytes) =>
      s!"{hexN 64 s} {hexB x.val} {hexB c.val} {hexN 13 (topBits s).val}"
    IO.println s!"CASE {if made then 1 else 0} {optS kc}"
    for i in List.finRange 79 do
      let ctr := (List.finRange 66).findIdx? fun c => (kt (v (.inr (i, c)))).isSome
      let c := cells w i
      -- the vault's secret and commitment; when some entry accepts no try (the KEY refuses),
      -- the sampler and the secret of each entry that accepts one
      let rest := match o with
        | some o => fmt (scalar Lw 79 c (o i)) (V.key.1 i) (V.key.2 i)
        | none => match firstTry (C := 65) kt (fun c => scalOf v (i, c)) with
          | some oi =>
            let x := keySec Lw cells w i oi
            fmt (scalar Lw 79 c oi) x
              (pkOf segwitLen (chainPt (enc segwitTag)) (dec segwitTag) H (fun _ => x) i)
          | none => "- - - -"
      IO.println s!"E {i} {optS ctr} {c} {rest}"
    -- the 17-byte message of `draw` of every item (`PQSB/FavillaKeyMsg.lean`)
    let msg := fun (j : Item OI 79 65) =>
      hexB (pqvBytes (itemMsg index level (keyMsgI index level) j)).val
    for i in List.finRange 79 do
      IO.println s!"M perm {i} {msg (.inl (.inl i))}"
    for c in List.finRange 66 do
      IO.println s!"M ckey {c} {msg (.inl (.inr c))}"
    for i in List.finRange 79 do
      for c in List.finRange 66 do
        IO.println s!"M scal {i} {c} {msg (.inr (i, c))}"
'''

# The parts of the scratch file that depend on the model: the point type, the answers at the
# seed, root and item points (the chain points come before), the item values, and the vault.
MODELS = {
    '64': {'P': 'FavPoint64 Unit OI 79 65',
           'H': '''\
      | .inr (.inl (.inl (), h)) => if h then s1 else s0
      | .inr (.inl (.inr (.inl k), h)) => fun i =>
        let y := if h then r1 i else r0 i
        if k.1 i = s0 i ∧ k.2 i = s1 i then y else y + 1
      | .inr (.inl (.inr (.inr (k, j)), h)) => fun i =>
        if h then 0 else if k.1 i = r0 i ∧ k.2 i = r1 i then item j i else item j i + 1
      | .inr (.inr _) => zeroA''',
           'V': '''\
    -- the seed, and the item values that `vaultSeed64` reads
    let sd := (H (seedPt64 () false), H (seedPt64 () true))
    let v : Item OI 79 65 → Answer := fun j =>
      H (itemPt64 (H (rootPt64 sd false), H (rootPt64 sd true)) j)''',
           'KEY': '''\
    -- what `keyGen64` returns for the words: `vaultSeed64` at the seed `sd`
    let V := vaultSeed64 segwitLen (enc segwitTag) (dec segwitTag) kt (keySec Lw cells)
      (ckeyOk ck) sd H
    let made := @decide _ (madeSeed64 segwitLen (enc segwitTag) (dec segwitTag) kt
      (keySec Lw cells) (ckeyOk ck) sd H)'''},
    '32': {'P': 'FavPoint Unit OI 79 65',
           'H': '''\
      | .inr (.inl ()) => s0
      | .inr (.inr (.inl k)) => if k = s0 then r0 else zeroA
      | .inr (.inr (.inr (k, j))) => if k = r0 then item j else zeroA''',
           'V': '''\
    -- the item values that `vaultSeed` reads
    let v : Item OI 79 65 → Answer := fun j => H (itemPt (H (rootPt (H (seedPt ())))) j)''',
           'KEY': '''\
    -- what `keyGen` returns for the words: `vaultSeed` at the seed `H (seedPt ())`
    let V := vaultSeed segwitLen (enc segwitTag) (dec segwitTag) kt (keySec Lw cells) (ckeyOk ck)
      (H (seedPt ())) H
    let made := @decide _ (madeSeed segwitLen (enc segwitTag) (dec segwitTag) kt (keySec Lw cells)
      (ckeyOk ck) (H (seedPt ())) H)'''}}


def lean_source(model):
    src = LEAN
    for k, v in MODELS[model].items():
        src = src.replace('@@%s@@' % k, v)
    return src


def wsl(cmd, stdin=''):
    r = subprocess.run(['wsl', '-d', 'Ubuntu-24.04', '-e', 'bash', '-lc', cmd], input=stdin,
                       capture_output=True, text=True, encoding='utf-8')
    return r.returncode, r.stdout, r.stderr


def wslpath(p):
    rc, out, err = wsl('wslpath -a %s' % shq(str(pathlib.Path(p).resolve()).replace('\\', '/')))
    if rc:
        sys.exit('wslpath failed: ' + err)
    return out.strip()


def shq(s):
    return "'" + s.replace("'", "'\\''") + "'"


def be(x):
    return x.to_bytes(32, 'big')


class Case:
    def __init__(self, name, level, seed, index, rigs=(), coll=(-1, -1), expect=None):
        self.name, self.level, self.seed, self.index = name, level, seed, index
        self.rigs, self.coll, self.expect = list(rigs), coll, expect or {}

    def line(self):
        return ' '.join([self.seed.hex(), str(self.index), str(self.level), str(self.coll[0]),
                         str(self.coll[1]), str(len(self.rigs))] +
                        ['%s %d %d %s' % (t, i, c, v.hex()) for t, i, c, v in self.rigs])

    def answers(self):
        """The oracle answers at the item points: the first 32 bytes of the HMAC, or the rig."""
        root = hmac.digest(LABEL, self.seed, 'sha512')
        rig = {(t, i, c): v for t, i, c, v in self.rigs}

        def draw(tag, item, ctr):
            msg = tag.encode() + self.index.to_bytes(4, 'big') + bytes([self.level]) + \
                item.to_bytes(4, 'big') + ctr.to_bytes(4, 'big')
            return rig.get((tag, item, ctr), hmac.digest(root, msg, 'sha512')[:32])
        scal = b''.join(draw('scal', j, c) for j in range(E) for c in range(TRIES))
        perm = b''.join(draw('perm', i, 0) for i in range(E))
        ckey = b''.join(draw('ckey', 0, c) for c in range(TRIES))
        return root, scal + perm + ckey


def cases_for(level, rng, nseeds):
    out = [Case('random %d' % k, level, rng.randbytes(64), rng.getrandbits(32)) for k in range(nseeds)]
    base = bytes(range(64))
    out += [Case('fixed: seed 00..00, index 0', level, bytes(64), 0),
            Case('fixed: seed ff..ff, index 2^32-1', level, b'\xff' * 64, 0xFFFFFFFF),
            Case('fixed: seed 00 01 .. 3f, index 0', level, base, 0),
            Case('fixed: seed 00 01 .. 3f, index 1', level, base, 1)]
    ff = b'\xff' * 32
    bad = [be(0), be(N_ORDER), ff, be(N_ORDER + 1)]              # not secret keys
    edges = [('scal', 0, c, ff) for c in range(TRIES - 1)] + [('scal', 0, TRIES - 1, be(12345))]
    edges += [('scal', 10, 0, be(SPREAD)), ('scal', 10, 1, be(SPREAD - 1)),
              ('scal', 11, 0, be(0xAB << 248)),
              ('scal', 12, 0, be((1 << 248) + SPREAD)), ('scal', 12, 1, be((0xFF << 248) + SPREAD - 1))]
    edges += [('ckey', 0, c, bad[c % 4]) for c in range(TRIES - 1)] + [('ckey', 0, TRIES - 1, be(N_ORDER - 1))]
    out += [
        Case('rigged: sampler edges, key valid at try 65', level, base, 7, edges,
             expect={'made': True, 'ckey': 65, 0: (65, 12345), 10: (1, SPREAD - 1), 11: (0, 0),
                     12: (1, SPREAD - 1)}),
        Case('rigged: scalar 5 accepts none of its 66 tries', level, base, 7,
             [('scal', 5, c, ff) for c in range(TRIES)], expect={'made': False}),
        Case('rigged: no valid co-signature key in 66 tries', level, base, 7,
             [('ckey', 0, c, bad[c % 4]) for c in range(TRIES)], expect={'made': False}),
        Case('rigged: commitments 3 and 7 equal', level, base, 7, coll=(3, 7), expect={'made': False}),
        Case('rigged: perm values 0, key 1 at try 0', level, base, 7,
             [('perm', i, 0, be(0)) for i in range(1, E)] + [('ckey', 0, 0, be(1))],
             expect={'made': True, 'ckey': 0}),
        Case('rigged: perm values 2^256 - 1', level, base, 7, [('perm', i, 0, ff) for i in range(1, E)],
             expect={'made': True})]
    return out


def run_harness(clone, tmp, cases):
    """Build the harness in tmp (a Windows directory) and run pqv_derive on every case."""
    (tmp / 'harness.c').write_text(HARNESS, newline='\n')
    g0, out = wslpath(pathlib.Path(clone) / 'g0'), wslpath(tmp)
    cmd = ('set -e; cd %s; gcc %s -Dhmac_sha512=rig_hmac_sha512 -Dhash160=rig_hash160 -c src/pqv.c -o %s/pqv.o; '
           'gcc %s %s/harness.c %s/pqv.o %s -o %s/harness; %s/harness < %s/cases.txt'
           % (shq(g0), FLAGS, out, FLAGS, out, out, LIBS, out, out, out))
    # the cases go in by file: through a pipe, wsl.exe stops draining the harness's output (deadlock)
    (tmp / 'cases.txt').write_text(''.join(c.line() + '\n' for c in cases), newline='\n')
    rc, stdout, err = wsl(cmd)
    if rc:
        sys.exit('harness failed:\n' + err[-3000:])
    results, cur, calls = [], None, []
    for ln in stdout.splitlines():
        f = ln.split()
        if f[0] == 'H':                                   # a call of hmac_sha512: key, message
            calls.append((f[1], f[2]))
        elif f[0] == 'RC':
            cur = {'rc': int(f[1]), 'ckey': int(f[2]), 'e': {}, 'h': calls}
            calls = []
        elif f[0] == 'S':
            j, ctr = int(f[1]), int(f[2])
            cur['e'][j] = {'ctr': ctr, 's': int(f[3], 16), 'open': f[4], 'com': f[5], 'coarse': int(f[6], 16)}
        elif f[0] == 'END':
            results.append(cur)
    if len(results) != len(cases):
        sys.exit('harness printed %d vaults for %d cases' % (len(results), len(cases)))
    return results


def oracle_file(cases, code):
    """The answers of the oracle for Lean, one record per case."""
    out = bytearray(len(cases).to_bytes(2, 'big'))
    for case, c in zip(cases, code):
        root, items = case.answers()
        out += case.seed + root + items
        opens = {j: bytes.fromhex(e['open']) for j, e in c['e'].items() if e['open'] != '-'}
        out.append(len(opens))
        for j, op in sorted(opens.items()):
            sha = hashlib.sha256(op).digest()
            src = opens[case.coll[0]] if j == case.coll[1] else op      # the rigged hash160
            rip = hashlib.new('ripemd160', hashlib.sha256(src).digest()).digest()
            out += bytes([len(op)]) + op + sha + rip + bytes(12)
        out += case.index.to_bytes(4, 'big') + bytes([case.level])
    return bytes(out)


def run_lean(tmp, data, n, model):
    (tmp / 'oracle.bin').write_bytes(data)
    src = wslpath(LEAN_DIR)
    stale = ' '.join(MODEL)
    # a memory cap, so that a runaway evaluation cannot take the WSL VM down
    cmd = ('export PATH=$HOME/.elan/bin:$PATH && cd %s && '
           'for f in %s; do cmp -s %s/$f $f || echo "STALE $f" >&2; done; '
           'mkdir -p %s && cat > %s/Gen.lean && flock $HOME/.pqsb-lean.lock '
           'lake env lean --run %s/Gen.lean %s; rc=$?; rm -rf %s; exit $rc'
           % (BUILD, stale, shq(src), GEN, GEN, GEN, shq(wslpath(tmp / 'oracle.bin')), GEN))
    rc, stdout, err = wsl(cmd, lean_source(model))
    if 'STALE' in err:
        print('warning: the WSL build tree differs from the sources:\n' + err)
    results, cur = [], None
    for ln in stdout.splitlines():
        f = ln.split()
        if f and f[0] == 'CASE':
            cur = {'made': f[1] == '1', 'ckey': int(f[2]), 'e': {}, 'm': {}}
            results.append(cur)
        elif f and f[0] == 'E':
            e = {'ctr': int(f[2]), 'cell': int(f[3])}
            if f[4] != '-':
                e.update(s=int(f[4], 16), open=f[5], com=f[6], top=int(f[7], 16))
            cur['e'][int(f[1])] = e
        elif f and f[0] == 'M':                           # an item and its 17-byte message
            cur['m'][tuple(f[1:-1])] = f[-1]
    if rc or len(results) != n:
        sys.exit('Lean failed:\n' + stdout[-3000:] + err[-3000:])
    return results


FIELDS = ['made', 'ckey ctr', 'ctr', 'cell', 'scalar', 'opening', 'commitment', 's >> 204', 'hmac key',
          'message', 'expected']


def compare(case, c, m):
    """Mismatches between the code c and the model m: {field: [detail]}; entries compared; and
    messages compared."""
    bad, n = {}, 0

    def check(field, ok, detail):
        if not ok:
            bad.setdefault(field, []).append(detail)
    made = c['rc'] == 0
    check('made', made == m['made'], 'code rc %d, Lean made %s' % (c['rc'], m['made']))
    if c['ckey'] >= 0:                                    # the code reached the co-signature key
        want = c['ckey'] if made or c['ckey'] < TRIES - 1 else -1
        check('ckey ctr', m['ckey'] == want, 'code %d, Lean %d' % (c['ckey'], m['ckey']))
    for j in range(E):
        ce, me = c['e'][j], m['e'][j]
        if ce['open'] == '-':                             # not derived: the failing entry, or after it
            if ce['ctr'] >= 0:
                check('ctr', me['ctr'] == -1, 'entry %d: code failed, Lean ctr %d' % (j, me['ctr']))
            continue
        n += 1
        s = ce['s']
        cell, off = divmod(s - LO, WIDTH)
        check('ctr', me['ctr'] == ce['ctr'], 'entry %d: code %d, Lean %d' % (j, ce['ctr'], me['ctr']))
        check('cell', 0 <= cell < E and off < SPREAD and me['cell'] == cell,
              'entry %d: code %d (offset %d), Lean %d' % (j, cell, off, me['cell']))
        if 's' not in me:
            check('scalar', False, 'entry %d: Lean has no offsets' % j)
            continue
        check('scalar', me['s'] == s, 'entry %d' % j)
        check('opening', me['open'] == ce['open'], 'entry %d' % j)
        check('commitment', me['com'] == ce['com'], 'entry %d' % j)
        check('s >> 204', me['top'] == ce['coarse'] == s >> 204,
              'entry %d: code %x, python %x, Lean %x' % (j, ce['coarse'], s >> 204, me['top']))
    if made and sorted(divmod(c['e'][j]['s'] - LO, WIDTH)[0] for j in range(E)) != list(range(E)):
        check('cell', False, 'the cells are not a permutation')
    ex = case.expect
    if 'made' in ex:
        check('expected', made == ex['made'], 'code made %s' % made)
    if 'ckey' in ex:
        check('expected', c['ckey'] == ex['ckey'], 'code ckey ctr %d' % c['ckey'])
    for j, (ctr, off) in ((k, v) for k, v in ex.items() if isinstance(k, int)):
        got = (c['e'][j]['ctr'], (c['e'][j]['s'] - LO) % WIDTH)
        check('expected', got[0] == ctr and off in (None, got[1]), 'entry %d: code %s' % (j, got))
    # The calls of hmac_sha512: the root HMAC-SHA512(label, seed), then the 17-byte messages of
    # draw, each keyed by the whole 64-byte root and equal, byte for byte, to Lean's message of an
    # item, the items in the order of the code's loops.
    root = hmac.digest(LABEL, case.seed, 'sha512').hex()
    other = [(k, x) for k, x in c['h'] if len(x) != 34]
    check('hmac key', other == [(LABEL.hex(), case.seed.hex())], 'calls %s' % other[:2])
    lean = {x: it for it, x in m['m'].items()}
    check('message', len(lean) == len(m['m']) == E * TRIES + E + TRIES,
          'Lean has %d items, %d distinct messages' % (len(m['m']), len(lean)))
    got = []
    for k, x in c['h']:
        if len(x) != 34:
            continue
        check('hmac key', k == root, 'message %s keyed by %s.., not the root' % (x, k[:16]))
        check('message', x in lean, 'code message %s is no item message of Lean' % x)
        got.append(lean.get(x))
    want = [('perm', str(i)) for i in range(E - 1, 0, -1)]
    for j in range(E):
        want += [('scal', str(j), str(k)) for k in range(c['e'][j]['ctr'] + 1)]
    want += [('ckey', str(k)) for k in range(c['ckey'] + 1)]
    if got != want:
        i = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
        check('message', False, 'call %d: the code hashes %s, its loops draw %s' % (
            i, got[i] if i < len(got) else 'nothing', want[i] if i < len(want) else 'nothing'))
    return bad, n, len(got)


def dump(clone, seedhex, index, level):
    case = Case('dump', level, bytes.fromhex(seedhex), index)
    with tempfile.TemporaryDirectory() as tmp:
        c = run_harness(clone, pathlib.Path(tmp), [case])[0]
    print('pqv_derive rc %d, co-signature key at try %d' % (c['rc'], c['ckey']))
    print('cell order (cell of entry 0..78):',
          ' '.join(str((e['s'] - LO) // WIDTH) if e['open'] != '-' else '-' for e in c['e'].values()))
    print('j try scalar opening commitment s>>204')
    for j, e in c['e'].items():
        print(j, e['ctr'], '%064x' % e['s'], e['open'], e['com'], '%013x' % e['coarse'])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('clone', help='path of a favilla-key clone (commit 09174b0 was checked)')
    ap.add_argument('--seeds', type=int, default=50, help='random seeds per level (default 50)')
    ap.add_argument('--rng', type=int, help='seed of the random cases (default: random)')
    ap.add_argument('--levels', type=int, nargs='+', default=[80, 88],
                    help='levels to check (default 80 88)')
    ap.add_argument('--model32', action='store_true',
                    help='check the model with 32-byte seed and root (PQSB/FavillaKey.lean)')
    ap.add_argument('--dump', nargs=3, metavar=('SEEDHEX', 'INDEX', 'LEVEL'),
                    help='only print what the code derives for one seed')
    args = ap.parse_args()
    if args.dump:
        return dump(args.clone, args.dump[0], int(args.dump[1], 0), int(args.dump[2]))
    rngseed = args.rng if args.rng is not None else int.from_bytes(os.urandom(8), 'big')
    rng = random.Random(rngseed)
    cases = [c for level in args.levels for c in cases_for(level, rng, args.seeds)]
    print('random cases from --rng %d' % rngseed, flush=True)
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        code = run_harness(args.clone, tmp, cases)
        for level in args.levels:
            idx = [k for k, cs in enumerate(cases) if cs.level == level]
            model = run_lean(tmp, oracle_file([cases[k] for k in idx], [code[k] for k in idx]), len(idx),
                             '32' if args.model32 else '64')
            rows = [(cases[k], code[k], m) for k, m in zip(idx, model)]
            bad, n, nm, kinds = {}, 0, 0, {}
            ctrs = [c['e'][j]['ctr'] for cs, c, _ in rows if cs.name.startswith('random') for j in range(E)]
            print('\nlevel %d' % level)
            for cs, c, m in rows:
                b, k, km = compare(cs, c, m)
                n, nm = n + k, nm + km
                kind = cs.name.split()[0]
                kinds[kind] = kinds.get(kind, 0) + 1
                for f, d in b.items():
                    bad.setdefault(f, []).extend('%s: %s' % (cs.name, x) for x in d)
                if kind != 'random':
                    print('  %-50s %s  code %-8s Lean %-8s %s' % (
                        cs.name, 'ok' if not b else 'DIFFERS', 'made' if c['rc'] == 0 else 'rc %d' % c['rc'],
                        'made' if m['made'] else 'refused', '; '.join('%s: %s' % (f, d[0]) for f, d in b.items())))
            made = sum(c['rc'] == 0 for _, c, _ in rows)
            print('  %s; code made %d, refused %d; %d scalars and %d messages compared' % (
                ', '.join('%d %s' % (v, k.rstrip(':')) for k, v in kinds.items()), made, len(rows) - made, n,
                nm))
            print('  random seeds: %d scalars, %d accepted at try 0, %d later (most %d tries)' % (
                len(ctrs), ctrs.count(0), len(ctrs) - ctrs.count(0), max(ctrs) + 1 if ctrs else 0))
            for f in FIELDS:
                d = bad.get(f, [])
                print('  %-11s %s' % (f, 'same' if not d else '%d DIFFER, e.g. %s' % (len(d), d[0])))
            sys.stdout.flush()
            total += sum(len(d) for d in bad.values())
    sys.exit(1 if total else 0)


if __name__ == '__main__':
    main()
