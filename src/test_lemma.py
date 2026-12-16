# Randomised test of the lifting lemma against an explicitly generated prefix of K (no recursion shared
# with the lemma): K is built by iterating the substitution on strings, Parikh prefix counts by cumsum.
import numpy as np
p = '0120232123203231301020103101213121021232021013010203212320231210212320232132303132120'
P = np.array([int(c) for c in p], dtype=np.uint8)
L0 = 300000; L = 85 * L0
K = P.copy()
while len(K) < L:
    K = ((P[None, :] + K[:, None]) % 4).reshape(-1)[:L]   # phi applied letter by letter
assert len(K) == L and (K[:L0 * 0 + 85] == P).all()
Cs = [np.concatenate([[0], np.cumsum(K == c, dtype=np.int64)]) for c in range(4)]
def Cv(x): return np.stack([Cs[c][x] for c in range(4)], 1)
cnt = [int((P == c).sum()) for c in range(4)]
M = np.array([[cnt[(a - c) % 4] for c in range(4)] for a in range(4)], dtype=np.int64)
phi = (P[None, :] + np.arange(4)[:, None]) % 4
Q = np.zeros((4, 86, 4), dtype=np.int64)
for x in range(4):
    for r in range(1, 86): Q[x, r] = Q[x, r - 1]; Q[x, r, phi[x, r - 1]] += 1
rng = np.random.default_rng(1)
N = 2_000_000
g1 = rng.integers(1, 2000, N); g2 = g1 + rng.integers(-1, 2, N); g2 = np.maximum(g2, 1)
i = rng.integers(0, L0 - 4002, N); j = i + g1; k = j + g2
S = rng.integers(0, 85, (N, 3))
ext = rng.random(N) < 0.2                         # force extreme shifts for 20% of samples
S[ext] = rng.choice([0, 84], (ext.sum(), 3))
a, b, c = K[i], K[j], K[k]
d = 2 * Cv(j) - Cv(i) - Cv(k)
e = 2 * Q[b, S[:, 1]] - Q[a, S[:, 0]] - Q[c, S[:, 2]]
ii, jj, kk = 85 * i + S[:, 0], 85 * j + S[:, 1], 85 * k + S[:, 2]
lhs = 2 * Cv(jj) - Cv(ii) - Cv(kk)
rhs = d @ M.T + e
ok_d = (lhs == rhs).all(1)
ok_ctx = (K[ii] == phi[a, S[:, 0]]) & (K[jj] == phi[b, S[:, 1]]) & (K[kk] == phi[c, S[:, 2]])
ok_sum = (lhs.sum(1) == (jj - ii) - (kk - jj))
print(f"{N} random lifts (20% with extreme shifts): difference formula {ok_d.sum()}/{N}, "
      f"cut letters {ok_ctx.sum()}/{N}, sum = gap difference {ok_sum.sum()}/{N}")
