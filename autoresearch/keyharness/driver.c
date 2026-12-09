/* Line driver for the Favilla KEY's vault code (g0/src/pqv.c, linked unchanged): the checks_keyharness.py
 * checks derive a lock and ask pqv_spend through it. One command a line on stdin, every answer ends with "END".
 *   derive SEEDHEX128 INDEX LEVEL     pqv_derive into the one lock, print it (hex)
 *   spend REVEAL REQHEX               pqv_spend on the lock with the one record, print rc, openings, record
 *   reset                             clear the record
 *   consts                            the macros of pqv.h the checks compare with the Python side */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "pqv.h"

void secp256k1_default_illegal_callback_fn(const char *m, void *d) { (void)d; fprintf(stderr, "ILLEGAL: %s\n", m); abort(); }
void secp256k1_default_error_callback_fn(const char *m, void *d) { (void)d; fprintf(stderr, "ERROR: %s\n", m); abort(); }

static pqv_lock_t L;
static pqv_record_t rec;

static void phex(const uint8_t *p, size_t n) { if (!n) putchar('-'); for (size_t i = 0; i < n; i++) printf("%02x", p[i]); }
static int unhex(const char *h, uint8_t *o, size_t n) {
    if (strlen(h) != 2 * n) return 0;
    for (size_t i = 0; i < n; i++) { unsigned v; if (sscanf(h + 2 * i, "%2x", &v) != 1) return 0; o[i] = (uint8_t)v; }
    return 1;
}

int main(void) {
    secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    static char word[32], hexbuf[16384];
    static uint8_t req[8192], out[8192];
    while (scanf("%31s", word) == 1) {
        if (!strcmp(word, "derive")) {
            unsigned index, level; uint8_t seed[64];
            if (scanf("%16383s %u %u", hexbuf, &index, &level) != 3 || !unhex(hexbuf, seed, 64)) return 2;
            memset(&rec, 0, sizeof rec);
            int rc = pqv_derive(ctx, seed, index, (uint8_t)level, &L);
            printf("DERIVE %d %u %u %u\n", rc, L.n, L.h, L.level);
            if (rc == PQV_OK) {
                printf("D "); phex(L.D, L.h); putchar('\n');
                printf("KEY "); phex(L.key, 32); putchar('\n');
                printf("PUB "); phex(L.pub, 33); putchar('\n');
                printf("PROGRAM "); phex(L.program, 32); putchar('\n');
                printf("SCRIPT %u ", L.script_len); phex(L.script, L.script_len); putchar('\n');
                printf("CODES"); for (int i = 0; i <= L.h; i++) printf(" %u", L.codes[i]); putchar('\n');
                for (int j = 0; j < L.n; j++) {
                    printf("S %d ", j); phex(L.s[j], 32); putchar(' '); phex(L.open[j], L.open_len[j]); putchar(' '); phex(L.com[j], 20); putchar('\n');
                }
                static uint8_t exp[PQV_EXPORT_MAX];
                size_t n = pqv_export(&L, exp, sizeof exp);
                printf("FVPL "); phex(exp, n); putchar('\n');
            }
        } else if (!strcmp(word, "spend")) {
            int reveal;
            if (scanf("%d %16383s", &reveal, hexbuf) != 2) return 2;
            size_t n = strlen(hexbuf) / 2;
            if (n > sizeof req || !unhex(hexbuf, req, n)) return 2;
            pqv_summary_t sum; size_t ol = 0;
            int rc = pqv_spend(ctx, &L, req, n, reveal, &rec, &sum, out, sizeof out, &ol);
            printf("SPEND %d %zu\n", rc, ol);
            printf("OUT "); phex(out, ol); putchar('\n');
            printf("REC %u ", rec.used); phex(rec.req, 32); putchar('\n');
            if (rc == PQV_OK) {
                printf("SUM %llu %llu %u ", (unsigned long long)sum.amount, (unsigned long long)sum.fee, sum.n_out);
                phex(sum.txid, 32); putchar('\n');
            }
        } else if (!strcmp(word, "reset")) {
            memset(&rec, 0, sizeof rec);
        } else if (!strcmp(word, "consts")) {
            printf("CONSTS %d %d %d %d %d %d %d %d %u %u %u %d %d %d %d %d %d %d %d %d\n", PQV_N_PINS, PQV_H_PINS, PQV_K,
                   PQV_N_TAGS, PQV_H_TAGS, PQV_G, PQV_CAP_TAGS, PQV_CUTOFF, PQV_LT_START, PQV_LT_COUNT,
                   PQV_SEQ_NO_RELATIVE, PQV_E_ARG, PQV_E_LOCK, PQV_E_OUTPUTS, PQV_E_UNDECIDED, PQV_E_PINS, PQV_E_TWICE,
                   PQV_E_INTERNAL, PQV_E_TIMELOCK, PQV_P);
        } else return 2;
        printf("END\n"); fflush(stdout);
    }
    secp256k1_context_destroy(ctx);
    return 0;
}
