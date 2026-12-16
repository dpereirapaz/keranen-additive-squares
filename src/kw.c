// Keränen word K = fixed point phi^inf(0), phi(c) = rho_c(p), p = 85-letter base word.
// Mode "abel N": check that K[0..N) has no abelian square (verification of p).
// Mode "add N w0 w1 w2 w3": length of the longest additive-square-free prefix of K
//   under weights letter c -> w_c (prints N if none found up to N).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *P = "0120232123203231301020103101213121021232021013010203212320231210212320232132303132120";
static unsigned char *K;

static void gen(long N) {
    K = malloc(N + 85);
    K[0] = 0;
    long len = 1, src = 0;
    // build fixed point by expanding letters in place: K = phi(K)
    // phi(0) starts with 0, so the prefix is stable.
    unsigned char *tmp = malloc(N + 85);
    long have = 1;
    while (have < N) {
        long out = 0;
        for (long i = 0; i < have && out < N; i++) {
            int c = K[i];
            for (int j = 0; j < 85 && out < N + 84; j++) tmp[out++] = (unsigned char)(((P[j] - '0') + c) & 3);
        }
        if (out > N) out = N;
        memcpy(K, tmp, out);
        have = out;
    }
    (void)len; (void)src;
    free(tmp);
}

int main(int argc, char **argv) {
    long N = atol(argv[2]);
    if (strlen(P) != 85) { printf("bad p length %zu\n", strlen(P)); return 1; }
    gen(N);
    if (!strcmp(argv[1], "abel")) {
        // prefix counts per letter
        int *C = calloc((size_t)(N + 1) * 4, sizeof(int));
        for (long i = 0; i < N; i++) {
            for (int c = 0; c < 4; c++) C[(i + 1) * 4 + c] = C[i * 4 + c];
            C[(i + 1) * 4 + K[i]]++;
        }
        for (long n = 2; n <= N; n++)
            for (long k = 1; 2 * k <= n; k++) {
                int ok = 0;
                for (int c = 0; c < 4; c++)
                    if (2 * C[(n - k) * 4 + c] != C[n * 4 + c] + C[(n - 2 * k) * 4 + c]) { ok = 1; break; }
                if (!ok) { printf("abelian square ending at %ld, half %ld\n", n, k); return 0; }
            }
        printf("no abelian square in prefix of length %ld\n", N);
        return 0;
    }
    long long w[4];
    for (int c = 0; c < 4; c++) w[c] = atoll(argv[3 + c]);
    long long *S = malloc(sizeof(long long) * (N + 1));
    S[0] = 0;
    for (long i = 0; i < N; i++) S[i + 1] = S[i] + w[K[i]];
    long kmin = argc > 7 ? atol(argv[7]) : 1;
    for (long n = 2; n <= N; n++)
        for (long k = kmin; 2 * k <= n; k++)
            if (2 * S[n - k] == S[n] + S[n - 2 * k]) {
                printf("w=(%lld,%lld,%lld,%lld) first additive square ends at %ld half=%ld -> free prefix %ld\n",
                       w[0], w[1], w[2], w[3], n, k, n - 1);
                return 0;
            }
    printf("w=(%lld,%lld,%lld,%lld) no additive square up to %ld\n", w[0], w[1], w[2], w[3], N);
    return 0;
}
