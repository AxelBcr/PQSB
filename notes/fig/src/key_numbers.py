"""Exact constants of the Favilla KEY (pqv.c 09174b0) and the numbers printed in favilla-key.tex.

Every value is recomputed from the code's constants (lines 207-217, 212-217 of pqv.c) or from the bounds stated in the
note, then asserted against the value v1 of the note prints, so a figure never drifts from the text.
"""
import mpmath as mp

mp.mp.dps = 60

N_COM = 79          # PQV_N, commitments in a lock (pqv.h line 26)
POSITIONS = 9       # PQV_H
PINS = 4            # PQV_K
TRIES = 66          # counters 0..65: the test ctr > 64 (line 236) comes after the acceptance test (line 235)
N_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141   # secp256k1 group order q

# pqv_derive, lines 207-217: bounds(59) gives L = 2^247 - 1 (b = 59 - 28 = 31 bytes, L = 2^(8b-1) - 1)
L = 2 ** (8 * (59 - 28) - 1) - 1
LO = L + 1
HI = (N_ORDER - 1) // 2 - L
WIDTH = (HI - LO + 1) // N_COM
SPREAD = WIDTH - 2 * L - 1
SBITS = SPREAD.bit_length()          # the mask keeps the low SBITS = 248 bits of a try


def lg_int(x):
    return mp.log(mp.mpf(x), 2)


def r2(x, d=2):
    return round(float(x), d)


# ---- the sampler -------------------------------------------------------------------------------------------------
RHO = mp.mpf(2 ** SBITS - SPREAD) / 2 ** SBITS            # a masked try is rejected with this probability
LOG2_SPREAD = lg_int(SPREAD)                               # free part holds about 2^247.28 values
LOG2_WIDTH = lg_int(WIDTH)
BITS_REJECT = -mp.log(RHO, 2)                              # -log2(rho)
BITS_ALL_FAIL = -TRIES * mp.log(RHO, 2)                    # all 66 tries of one scalar fail: rho^66
BITS_NO_VAULT = BITS_ALL_FAIL - mp.log(N_COM, 2)           # some of the 79 scalars fails: 79 * rho^66
# a try of the co-signature key is no secret key when it is 0 or >= q
BITS_CKEY_TRY = -mp.log(mp.mpf(2 ** 256 - N_ORDER + 1) / 2 ** 256, 2)

assert L == 2 ** 247 - 1 and SBITS == 248
assert r2(RHO, 3) == 0.392
assert r2(LOG2_SPREAD) == 247.28
assert r2(BITS_ALL_FAIL) == 89.07
assert r2(BITS_NO_VAULT) == 82.77
assert r2(BITS_CKEY_TRY) == 127.65

# ---- the leak s >> 204: blocks of 2^204 values in the free part of each cell --------------------------------------
BLOCK = 2 ** 204


def end_blocks():
    """(first, last) block sizes of the free part of every cell, in number of values."""
    out = []
    for c in range(N_COM):
        start = LO + WIDTH * c
        end = start + SPREAD                                    # exclusive
        first = min((start // BLOCK + 1) * BLOCK - start, BLOCK)
        last = end - (end // BLOCK) * BLOCK or BLOCK
        out.append((first, last))
    return out


END_BLOCKS = end_blocks()
LOG2_END = [(float(lg_int(f)), float(lg_int(l))) for f, l in END_BLOCKS]
LOG2_SHORTEST = min(min(p) for p in LOG2_END)
N_BLOCKS_CELL0 = ((LO + SPREAD - 1) // BLOCK) - (LO // BLOCK) + 1
LOG2_AVG_GUESS = -float(mp.log(mp.mpf(N_BLOCKS_CELL0) / SPREAD, 2))      # average over the leak, computed exactly
LOG2_LEAN_AVG = float(-mp.log(mp.mpf(2) ** -204 + 2 * mp.mpf(2) ** -200, 2))   # 2^-204 + 2*2^-200

assert r2(LOG2_SHORTEST) == 197.70
assert abs(LOG2_AVG_GUESS - 204.0) < 1e-9
assert r2(LOG2_LEAN_AVG) == 198.96

# ---- bits per query at rest: -log2(bound / Q), bound = (Q(kappa + 2^-511) + (Q+1) 2^-152)(1 + 2^-81) ----------------


def bits_per_query(Q, h):
    """h = -log2(kappa), the entropy of the words and passphrase together."""
    Q = mp.mpf(Q)
    kappa = mp.mpf(2) ** (-h)
    bound_over_q = ((kappa + mp.mpf(2) ** -511) + (Q + 1) / Q * mp.mpf(2) ** -152) * (1 + mp.mpf(2) ** -81)
    return -mp.log(bound_over_q, 2)


assert r2(bits_per_query(1, 256)) == 151.00
assert r2(bits_per_query(11, 256)) == 151.87
assert r2(bits_per_query(2 ** 20, 256)) == 152.00
assert r2(bits_per_query(1, 128)) == r2(bits_per_query(11, 128)) == r2(bits_per_query(2 ** 20, 128)) == 128.00

# ---- in flight ---------------------------------------------------------------------------------------------------
ALPHA_80, ALPHA_88 = 80.093, 88.093          # alpha <= 2^-80.093 (level 80), 2^-88.093 (level 88)
T_LOG2, R_LOG2 = 64, 256                     # T <= 2^64 rounds, |R| = 2^256
