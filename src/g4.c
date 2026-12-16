// Exhaustive DFS for g(T): the maximum length of an additive-square-free word
// over a finite integer alphabet T. Usage: g4 cap a0 a1 a2 a3 [...]
// Prints: alphabet, g (or ">=cap" if cap reached), nodes explored, and one maximal witness.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 200000
static long long S[MAXN + 2];
static int W[MAXN + 1], best[MAXN + 1], choice[MAXN + 1];

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: g4 cap letters...\n"); return 1; }
    int cap = atoi(argv[1]);
    int m = argc - 2;
    long long T[16];
    for (int i = 0; i < m; i++) T[i] = atoll(argv[i + 2]);
    if (cap > MAXN) cap = MAXN;
    int n = 0, bestn = 0;
    long long nodes = 0;
    S[0] = 0;
    choice[0] = -1;  // choice[n] = index of last letter tried at position n
    while (1) {
        int c = choice[n] + 1;
        int placed = 0;
        for (; c < m; c++) {
            long long x = T[c];
            long long Sn1 = S[n] + x;
            int len = n + 1, ok = 1;
            for (int k = 1; 2 * k <= len; k++) {
                if (2 * S[len - k] == Sn1 + S[len - 2 * k]) { ok = 0; break; }
            }
            if (ok) {
                choice[n] = c;
                W[n] = c;
                S[n + 1] = Sn1;
                n++;
                nodes++;
                if (n > bestn) { bestn = n; memcpy(best, W, sizeof(int) * n); }
                if (n >= cap) goto done;
                choice[n] = -1;
                placed = 1;
                break;
            }
        }
        if (!placed) {
            if (n == 0) break;
            n--;  // backtrack: choice[n] keeps last tried index
        }
    }
done:
    printf("{");
    for (int i = 0; i < m; i++) printf("%lld%s", T[i], i + 1 < m ? "," : "");
    printf("} g=%s%d nodes=%lld witness=", bestn >= cap ? ">=" : "", bestn, nodes);
    for (int i = 0; i < bestn && i < 400; i++) printf("%lld%s", T[best[i]], i + 1 < bestn ? "." : "");
    printf("\n");
    return 0;
}
