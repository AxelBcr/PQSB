/* Line driver for the Favilla KEY's strong vault (g0/src/pqv.c and the command layer g0/src/pqv_glue.inc of
 * favilla-key b69cae1, both compiled unchanged). checks_strong.py sends one command a line on stdin; every answer
 * ends with "END".
 *
 * The G0's command layer, as the ESP32 drives it (the same stubs as g0/tests/host_pqv_glue.c: a seed that
 * get_seed() returns, a record page on RAM that behaves as NOR flash):
 *   seed SEEDHEX128                 the seed get_seed() hands out
 *   page reset | page dump          blank the record page | print it (hex)
 *   op OP LEVEL INDEX REQHEX|-      one command, as host_pqv_glue.c run(): prints RC, PAY, HMAC (hmac_sha512 calls)
 * The KEY's functions called directly, on one lock held by the driver:
 *   dk SEEDHEX128 INDEX LEVEL STRONG  pqv_derive_kind into the lock; prints its parts
 *   setsecret J SHEX                  overwrite secret J of the lock (the script stays: for the zero-bucket check)
 *   apprhash OUTSHEX PREVHEX VOUT AMOUNT   pqv_appr_hash
 *   nonce APPRHASHHEX                 pqv_nonce on the lock
 *   strong_hash REQHEX | strong_check REQHEX APPRHASHHEX   the two steps of the strong option
 *   spend REVEAL REQHEX               pqv_spend on the lock with the one record (as driver.c)
 *   reset                             clear the record
 *   ctest DHEX E COARSEHEX D | czero Z0HEX Z1HEX E COARSEHEX | coarse SHEX | room LEVEL
 *   consts                            the macros of pqv.h the checks compare with
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "secp256k1.h"
#include "sha256.h"
#include "sha512.h"

void secp256k1_default_illegal_callback_fn(const char *m, void *d) { (void)d; fprintf(stderr, "ILLEGAL: %s\n", m); abort(); }
void secp256k1_default_error_callback_fn(const char *m, void *d) { (void)d; fprintf(stderr, "ERROR: %s\n", m); abort(); }

/* hmac_sha512 calls, counted through the linker's --wrap (build_strong.sh): pqv.c stays unchanged */
static unsigned long n_hmac = 0;
void __real_hmac_sha512(const uint8_t *key, size_t klen, const uint8_t *msg, size_t mlen, uint8_t out[64]);
void __wrap_hmac_sha512(const uint8_t *key, size_t klen, const uint8_t *msg, size_t mlen, uint8_t out[64]) {
    n_hmac++; __real_hmac_sha512(key, klen, msg, mlen, out);
}

/* ---- what main.c gives the glue (g0/tests/host_pqv_glue.c) */
#define G0_ST_SIG_READY 0x03
#define G0_ST_BUSY 0x02
static volatile uint8_t g_status = 0;
static secp256k1_context *g_ctx;
static void secure_wipe(void *p, size_t n) { volatile uint8_t *q = p; while (n--) *q++ = 0; }
static int accepting(void) { return 1; }
static uint8_t s_seed[64];
static uint8_t get_seed(uint8_t seed[64], int *step, uint8_t d[8]) { (void)step; (void)d; memcpy(seed, s_seed, 64); return 0; }
static uint8_t fake[2048];
#define PQV_MAP(a) (fake + ((uint32_t)(a) - 0x0801D000u))
static int ks_pqv_erase(void) { memset(fake, 0xFF, sizeof fake); return 0; }
static int ks_pqv_program(uint32_t addr, const uint8_t *d, size_t n) {
    if (addr < 0x0801D000u || addr + n > 0x0801D000u + 2048 || (addr & 7u) || (n & 7u)) return -1;
    uint8_t *p = fake + (addr - 0x0801D000u);
    for (size_t i = 0; i < n; i++) { if (p[i] != 0xFF) return -1; p[i] = d[i]; }   /* programmed once */
    return 0;
}
#include "pqv_glue.inc"

static int run(uint8_t op, uint8_t level, uint32_t index, const uint8_t *req, size_t rl, uint8_t *pay, size_t *pl) {
    uint8_t in[PQV_IN_LEN] = {0};
    in[0] = op; in[1] = level; in[2] = (uint8_t)index; in[3] = (uint8_t)(index >> 8); in[4] = (uint8_t)(index >> 16); in[5] = (uint8_t)(index >> 24);
    in[6] = (uint8_t)rl; in[7] = (uint8_t)(rl >> 8); if (req) memcpy(in + 8, req, rl);
    g_status = 0;
    pqv_commit_write(G0_REG_PQV_IN, in, sizeof in);
    do_pqv();
    g_pqv_in_valid = 0;
    g_status = G0_ST_SIG_READY;
    uint8_t hdr[9], off0[2] = {0, 0}; pqv_commit_write(G0_REG_PQV_OUT, off0, 2);
    for (int i = 0; i < 9; i++) { const uint8_t *b = pqv_tx_byte((uint16_t)i); hdr[i] = b ? *b : 0; }
    if (memcmp(hdr, "PQVO", 4) || hdr[4] != 1) return -1000;
    size_t n = hdr[7] | (size_t)hdr[8] << 8;
    for (size_t at = 0; at < n; at += 512) {
        uint16_t o = (uint16_t)(9 + at); uint8_t ob[2] = { (uint8_t)o, (uint8_t)(o >> 8) };
        pqv_commit_write(G0_REG_PQV_OUT, ob, 2);
        for (size_t i = 0; i < 512 && at + i < n; i++) { const uint8_t *b = pqv_tx_byte((uint16_t)i); pay[at + i] = b ? *b : 0; }
    }
    *pl = n;
    return hdr[6];
}

static pqv_lock_t L;
static pqv_record_t rec;

static void phex(const uint8_t *p, size_t n) { if (!n) putchar('-'); for (size_t i = 0; i < n; i++) printf("%02x", p[i]); }
static int unhex(const char *h, uint8_t *o, size_t n) {
    if (strlen(h) != 2 * n) return 0;
    for (size_t i = 0; i < n; i++) { unsigned v; if (sscanf(h + 2 * i, "%2x", &v) != 1) return 0; o[i] = (uint8_t)v; }
    return 1;
}

int main(void) {
    g_ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    memset(fake, 0xFF, sizeof fake);
    static char word[32], a1[16384], a2[16384], a3[64];
    static uint8_t req[8192], out[8192], pay[PQV_OUT_MAX], b1[8192], b2[8192];
    while (scanf("%31s", word) == 1) {
        if (!strcmp(word, "seed")) {
            if (scanf("%16383s", a1) != 1 || !unhex(a1, s_seed, 64)) return 2;
        } else if (!strcmp(word, "page")) {
            if (scanf("%63s", a3) != 1) return 2;
            if (!strcmp(a3, "reset")) memset(fake, 0xFF, sizeof fake); else { printf("PAGE "); phex(fake, sizeof fake); putchar('\n'); }
        } else if (!strcmp(word, "op")) {
            unsigned op, level, index;
            if (scanf("%u %u %u %16383s", &op, &level, &index, a1) != 4) return 2;
            size_t n = strcmp(a1, "-") ? strlen(a1) / 2 : 0;
            if (n > PQV_IN_LEN - 8 || (n && !unhex(a1, req, n))) { printf("RC 193\nPAY -\nHMAC 0\n"); }
            else {
                size_t pl = 0; unsigned long h0 = n_hmac;
                int rc = run((uint8_t)op, (uint8_t)level, index, req, n, pay, &pl);
                printf("RC %d\nPAY ", rc); phex(pay, pl); printf("\nHMAC %lu\n", n_hmac - h0);
            }
        } else if (!strcmp(word, "dk")) {
            unsigned index, level, strong; uint8_t seed[64];
            if (scanf("%16383s %u %u %u", a1, &index, &level, &strong) != 4 || !unhex(a1, seed, 64)) return 2;
            memset(&rec, 0, sizeof rec);
            int rc = pqv_derive_kind(g_ctx, seed, index, (uint8_t)level, (int)strong, &L);
            printf("DERIVE %d %u %u %u %u\n", rc, L.n, L.h, L.level, L.strong);
            if (rc == PQV_OK) {
                printf("D "); phex(L.D, L.h); putchar('\n');
                printf("KEY "); phex(L.key, 32); putchar('\n');
                printf("PUB "); phex(L.pub, 33); putchar('\n');
                printf("PROGRAM "); phex(L.program, 32); putchar('\n');
                printf("NKEY "); phex(L.nkey, 32); putchar('\n');
                printf("CODES"); for (int i = 0; i <= L.h; i++) printf(" %u", L.codes[i]); putchar('\n');
                for (int j = 0; j < L.n; j++) { printf("S %d ", j); phex(L.s[j], 32); putchar('\n'); }
                static uint8_t exp[PQV_EXPORT_MAX];
                size_t n = pqv_export(&L, exp, sizeof exp);
                printf("FVPL "); phex(exp, n); putchar('\n');
            }
        } else if (!strcmp(word, "setsecret")) {
            unsigned j; uint8_t s[32];
            if (scanf("%u %16383s", &j, a1) != 2 || j >= PQV_N_MAX || !unhex(a1, s, 32)) return 2;
            memcpy(L.s[j], s, 32);
        } else if (!strcmp(word, "apprhash")) {
            unsigned vout; unsigned long long amount; uint8_t prev[32], h[32];
            if (scanf("%16383s %16383s %u %llu", a1, a2, &vout, &amount) != 4) return 2;
            size_t n = strcmp(a1, "-") ? strlen(a1) / 2 : 0;
            if ((n && !unhex(a1, b1, n)) || !unhex(a2, prev, 32)) return 2;
            pqv_appr_hash(b1, n, prev, vout, amount, h);
            printf("H "); phex(h, 32); putchar('\n');
        } else if (!strcmp(word, "nonce")) {
            uint8_t h[32], nn[32];
            if (scanf("%16383s", a1) != 1 || !unhex(a1, h, 32)) return 2;
            pqv_nonce(&L, h, nn);
            printf("NONCE "); phex(nn, 32); putchar('\n');
        } else if (!strcmp(word, "strong_hash")) {
            uint8_t h[32];
            if (scanf("%16383s", a1) != 1) return 2;
            size_t n = strlen(a1) / 2; if (!unhex(a1, req, n)) return 2;
            unsigned long h0 = n_hmac;
            int rc = pqv_strong_hash(&L, req, n, h);
            printf("RC %d\nH ", rc); phex(h, 32); printf("\nHMAC %lu\n", n_hmac - h0);
        } else if (!strcmp(word, "strong_check")) {
            uint8_t h[32];
            if (scanf("%16383s %16383s", a1, a2) != 2 || !unhex(a2, h, 32)) return 2;
            size_t n = strlen(a1) / 2; if (!unhex(a1, req, n)) return 2;
            unsigned long h0 = n_hmac;
            int rc = pqv_strong_check(&L, req, n, h);
            printf("RC %d\nHMAC %lu\n", rc, n_hmac - h0);
        } else if (!strcmp(word, "spend")) {
            int reveal;
            if (scanf("%d %16383s", &reveal, a1) != 2) return 2;
            size_t n = strlen(a1) / 2;
            if (n > sizeof req || !unhex(a1, req, n)) return 2;
            pqv_summary_t sum; size_t ol = 0;
            int rc = pqv_spend(g_ctx, &L, req, n, reveal, &rec, &sum, out, sizeof out, &ol);
            printf("SPEND %d %zu\nOUT ", rc, ol); phex(out, ol); printf("\nREC %u ", rec.used); phex(rec.req, 32); putchar('\n');
        } else if (!strcmp(word, "reset")) {
            memset(&rec, 0, sizeof rec);
        } else if (!strcmp(word, "ctest")) {
            int e; unsigned D; uint8_t d[32], c[7];
            if (scanf("%16383s %d %16383s %u", a1, &e, a2, &D) != 4 || !unhex(a1, d, 32) || !unhex(a2, c, 7)) return 2;
            printf("R %d\n", pqv_coarse_test(d, e, c, (uint8_t)D));
        } else if (!strcmp(word, "czero")) {
            int e; uint8_t z0[32], z1[32], c[7];
            if (scanf("%16383s %16383s %d %63s", a1, a2, &e, a3) != 4 || !unhex(a1, z0, 32) || !unhex(a2, z1, 32) || !unhex(a3, c, 7)) return 2;
            printf("R %d\n", pqv_coarse_zero(z0, z1, e, c));
        } else if (!strcmp(word, "coarse")) {
            uint8_t s[32], c[7];
            if (scanf("%16383s", a1) != 1 || !unhex(a1, s, 32)) return 2;
            pqv_coarse(s, c); printf("C "); phex(c, 7); putchar('\n');
        } else if (!strcmp(word, "room")) {
            unsigned level;
            if (scanf("%u", &level) != 1) return 2;
            printf("ROOM %llu\n", (unsigned long long)pqv_room((uint8_t)level));
        } else if (!strcmp(word, "consts")) {
            printf("CONSTS %d %d %d %d %d %d %d %d %d %d %d %d %d %u %u %u %d\n", PQV_E_ARG, PQV_E_LOCK, PQV_E_OUTPUTS, PQV_E_UNDECIDED,
                   PQV_E_PINS, PQV_E_TWICE, PQV_E_INTERNAL, PQV_E_TIMELOCK, PQV_E_ROOM, PQV_E_NONCE, PQV_E_APPROVAL,
                   PQV_MAX_OUT, PQV_CAP_TAGS, PQV_LT_START, PQV_LT_COUNT, PQV_SEQ_NO_RELATIVE, PQV_P);
        } else return 2;
        (void)b2;
        printf("END\n"); fflush(stdout);
    }
    secp256k1_context_destroy(g_ctx);
    return 0;
}
