// Certified base data by lifting. Table T[v] = bitmask of cut contexts (a,b,c) with which the generalised
// difference v (sum in {-1,0,1}) is realised by a position triple of the Keranen word K with gaps g1,g2 >= 1,
// g1-g2 = sum(v). Seeds come from a direct scan of a prefix of K; then the exact lifting lemma
//   (d, a,b,c) -> (M d + 2Q_{s2}(b) - Q_{s1}(a) - Q_{s3}(c), phi(a)[s1], phi(b)[s2], phi(c)[s3]),
//   sum' = 85 sum + 2 s2 - s1 - s3 in {-1,0,1},
// is applied until no new (v, context) pairs with |v| <= RMAX appear.
// Usage: lift L MMAX RMAX ESRC out.bin   (ESRC: only use corrections with |e| <= ESRC when lifting)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static const char *P = "0120232123203231301020103101213121021232021013010203212320231210212320232132303132120";
static int PH[4][85], Qt[4][86][4], Mx[4][4];
static int RMAX, W;  // W = 2*RMAX+1
static uint64_t *T;
#pragma pack(push,1)
typedef struct { uint32_t cell, x; uint16_t m; uint8_t ctx, type, pctx, s1, s2, s3; } Rec;
#pragma pack(pop)
static FILE *LOG; static long NREC = 0;
static void logrec(uint32_t cell, uint8_t ctx, uint8_t type, uint32_t x, uint16_t m, uint8_t pctx, uint8_t s1, uint8_t s2, uint8_t s3) {
    Rec r = {cell, x, m, ctx, type, pctx, s1, s2, s3}; fwrite(&r, sizeof r, 1, LOG); NREC++; }
static inline long ix(int v0, int v1, int v2, int s) { return (((long)(s + 1) * W + (v0 + RMAX)) * W + (v1 + RMAX)) * W + (v2 + RMAX); }
static inline int inb(const int *v) {
    int s = v[0] + v[1] + v[2] + v[3];
    if (s < -1 || s > 1) return 0;
    long q = (long)v[0] * v[0] + (long)v[1] * v[1] + (long)v[2] * v[2] + (long)v[3] * v[3];
    return q <= (long)RMAX * RMAX;
}
int main(int argc, char **argv) {
    long L = atol(argv[1]); int MMAX = atoi(argv[2]); RMAX = atoi(argv[3]); double ESRC = atof(argv[4]);
    W = 2 * RMAX + 1; LOG = fopen(argv[6], "wb");
    for (int c = 0; c < 4; c++) for (int j = 0; j < 85; j++) PH[c][j] = ((P[j] - '0') + c) & 3;
    int cnt[4] = {0};
    for (int j = 0; j < 85; j++) cnt[P[j] - '0']++;
    for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) Mx[a][c] = cnt[(a - c + 4) & 3];
    for (int x = 0; x < 4; x++) for (int r = 0; r <= 85; r++) {
        for (int c = 0; c < 4; c++) Qt[x][r][c] = 0;
        for (int j = 0; j < r; j++) Qt[x][r][PH[x][j]]++;
    }
    T = calloc((size_t)3 * W * W * W, sizeof(uint64_t));
    // generate K prefix
    unsigned char *K = malloc(L + 200), *tmp = malloc(L + 200);
    long have = 85; for (int j = 0; j < 85; j++) K[j] = PH[0][j];
    while (have < L) { long o = 0; for (long i = 0; i < have && o < L; i++) for (int j = 0; j < 85; j++) tmp[o++] = PH[K[i]][j];
        if (o > L) o = L; memcpy(K, tmp, o); have = o; }
    int *C = malloc(sizeof(int) * 4 * (L + 1));
    memset(C, 0, 16);
    for (long i = 0; i < L; i++) { for (int c = 0; c < 4; c++) C[4 * (i + 1) + c] = C[4 * i + c]; C[4 * (i + 1) + K[i]]++; }
    long seeds = 0;
    for (int m = 1; m <= MMAX; m++) for (int g2 = m - 1; g2 <= m + 1; g2++) {
        if (g2 < 1) continue;
        for (long i = 0; i + m + g2 < L; i++) {
            int v[4];
            for (int c = 0; c < 4; c++) v[c] = 2 * C[4 * (i + m) + c] - C[4 * i + c] - C[4 * (i + m + g2) + c];
            if (!inb(v)) continue;
            int ctx = K[i] * 16 + K[i + m] * 4 + K[i + m + g2];
            long cell = ix(v[0], v[1], v[2], v[0] + v[1] + v[2] + v[3]);
            uint64_t *t = &T[cell];
            if (!(*t >> ctx & 1)) { *t |= 1ULL << ctx; seeds++; logrec((uint32_t)cell, ctx, 0, (uint32_t)i, (uint16_t)m, 0, 0, 0, (uint8_t)(g2 - m + 1)); }
        }
    }
    fprintf(stderr, "seed (vector,context) pairs: %ld\n", seeds);
    // shift triples grouped by D2 = 2 s2 - s1 - s3
    // lifting rounds
    for (int round = 1;; round++) {
        long added = 0;
        for (int s = -1; s <= 1; s++) for (int v0 = -RMAX; v0 <= RMAX; v0++) for (int v1 = -RMAX; v1 <= RMAX; v1++) for (int v2 = -RMAX; v2 <= RMAX; v2++) {
            uint64_t mask = T[ix(v0, v1, v2, s)];
            if (!mask) continue;
            int d[4] = {v0, v1, v2, s - v0 - v1 - v2};
            int Md[4];
            for (int a = 0; a < 4; a++) { Md[a] = 0; for (int c = 0; c < 4; c++) Md[a] += Mx[a][c] * d[c]; }
            long q = (long)Md[0] * Md[0] + (long)Md[1] * Md[1] + (long)Md[2] * Md[2] + (long)Md[3] * Md[3];
            double nm = __builtin_sqrt((double)q);
            if (nm > RMAX + ESRC) continue;
            for (int sp = -1; sp <= 1; sp++) {
                int D2 = sp - 85 * s;
                for (int s1 = 0; s1 < 85; s1++) for (int s3 = 0; s3 < 85; s3++) {
                    int t2 = D2 + s1 + s3; if (t2 & 1) continue; int s2 = t2 / 2; if (s2 < 0 || s2 > 84) continue;
                    for (int ctx = 0; ctx < 64; ctx++) {
                        if (!(mask >> ctx & 1)) continue;
                        int a = ctx >> 4, b = (ctx >> 2) & 3, c = ctx & 3;
                        int nv[4]; long e2 = 0;
                        for (int k = 0; k < 4; k++) { int e = 2 * Qt[b][s2][k] - Qt[a][s1][k] - Qt[c][s3][k]; e2 += (long)e * e; nv[k] = Md[k] + e; }
                        if (e2 > ESRC * ESRC) continue;
                        if (!inb(nv)) continue;
                        int nctx = PH[a][s1] * 16 + PH[b][s2] * 4 + PH[c][s3];
                        long ncell = ix(nv[0], nv[1], nv[2], sp);
                        uint64_t *t = &T[ncell];
                        if (!(*t >> nctx & 1)) { *t |= 1ULL << nctx; added++;
                            logrec((uint32_t)ncell, nctx, 1, (uint32_t)ix(v0, v1, v2, s), 0, ctx, s1, s2, s3); }
                    }
                }
            }
        }
        fprintf(stderr, "round %d: added %ld\n", round, added);
        if (!added) break;
    }
    // sanity: no (zero vector, sum 0) entry (K is abelian-square-free)
    if (T[ix(0, 0, 0, 0)]) { fprintf(stderr, "ERROR: zero difference realised\n"); return 1; }
    long tot = 0, found = 0;
    for (int s = -1; s <= 1; s++) for (int v0 = -RMAX; v0 <= RMAX; v0++) for (int v1 = -RMAX; v1 <= RMAX; v1++) for (int v2 = -RMAX; v2 <= RMAX; v2++) {
        int v[4] = {v0, v1, v2, s - v0 - v1 - v2};
        if (!inb(v) || (!v0 && !v1 && !v2 && !v[3])) continue;
        tot++; if (T[ix(v0, v1, v2, s)]) found++;
    }
    fprintf(stderr, "vectors with |v|<=%d: %ld, realised: %ld\n", RMAX, tot, found);
    fclose(LOG); fprintf(stderr, "certificate records: %ld\n", NREC);
    FILE *f = fopen(argv[5], "wb"); fwrite(T, sizeof(uint64_t), (size_t)3 * W * W * W, f); fclose(f);
    return 0;
}
