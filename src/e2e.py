# End-to-end audit, independent of the class-level fixed point.
# For a target difference v, build an explicit derivation down to small seeds found by direct scan of K,
# reconstruct the actual positions (i, j, k) by the lifting rule, and verify directly that
# 2C(j) - C(i) - C(k) == v and j - i == k - j, using an exact Parikh-prefix function for K
# (C(85x + r) = M C(x) + Q_r(K[x]), K[n] = (p[n mod 85] + K[n div 85]) mod 4), and that the weighted
# blocks give an additive square for the requested weights.
import numpy as np, sys, itertools, functools, math, json
sys.setrecursionlimit(10000)
p = '0120232123203231301020103101213121021232021013010203212320231210212320232132303132120'
P = [int(ch) for ch in p]
phi = [[(x + c) % 4 for x in P] for c in range(4)]
cnt = [P.count(c) for c in range(4)]
M = [[cnt[(a - c) % 4] for c in range(4)] for a in range(4)]
Q = [[[phi[x][:r].count(c) for c in range(4)] for r in range(86)] for x in range(4)]
@functools.lru_cache(None)
def letter(n): return 0 if n == 0 else (P[n % 85] + letter(n // 85)) % 4
@functools.lru_cache(None)
def C(n):
    if n == 0: return (0, 0, 0, 0)
    x, r = divmod(n, 85); cx = C(x); a = letter(x)
    return tuple(sum(M[i][c] * cx[c] for c in range(4)) + Q[a][r][i] for i in range(4))
def diff(i, j, k): return tuple(2 * C(j)[c] - C(i)[c] - C(k)[c] for c in range(4))
# Cross-check C and letter against a directly generated prefix
w = list(P)
while len(w) < 200000: w = [(x + c) % 4 for c in w for x in P][:200000]
pref = [0, 0, 0, 0]
for n in range(0, 200000, 9973):
    assert letter(n) == w[n]
    assert C(n) == tuple(w[:n].count(c) for c in range(4))
print("prefix function cross-checked")
# seeds: small generalised differences found by direct scan
Kn = np.array(w[:120000]); Cn = np.zeros((len(Kn) + 1, 4), dtype=np.int64)
for c in range(4): Cn[1:, c] = np.cumsum(Kn == c)
seeds = {}
for m in range(1, 300):
    for g2 in (m - 1, m, m + 1):
        if g2 < 1: continue
        nn = len(Kn) - m - g2
        d = 2 * Cn[m:m + nn] - Cn[0:nn] - Cn[m + g2:m + g2 + nn]
        ok = np.nonzero((d ** 2).sum(1) <= 36)[0]
        for i in ok[:20000]:
            key = (tuple(int(x) for x in d[i]), int(Kn[i]) * 16 + int(Kn[i + m]) * 4 + int(Kn[i + m + g2]))
            if key not in seeds: seeds[key] = (int(i), int(i + m), int(i + m + g2))
print("seed entries:", len(seeds))
Minv = np.linalg.inv(np.array(M, dtype=float))
def lift_options(tctx, v):
    """yield (src ctx, d, s1, s2, s3) with d integral, lifting to v with target context tctx"""
    sv = sum(v)
    ta, tb, tc = tctx >> 4, (tctx >> 2) & 3, tctx & 3
    out = []
    for a, b, c in itertools.product(range(4), repeat=3):
        S1 = [s for s in range(85) if phi[a][s] == ta]; S2 = [s for s in range(85) if phi[b][s] == tb]; S3 = [s for s in range(85) if phi[c][s] == tc]
        for s1 in S1:
            for s3 in S3:
                for s2 in S2:
                    D2 = 2 * s2 - s1 - s3
                    if (sv - D2) % 85: continue
                    dl = (sv - D2) // 85
                    if dl not in (-1, 0, 1): continue
                    e = [2 * Q[b][s2][q] - Q[a][s1][q] - Q[c][s3][q] for q in range(4)]
                    u = np.array([v[q] - e[q] for q in range(4)], dtype=float)
                    dd = Minv @ u
                    di = np.round(dd).astype(int)
                    if np.abs(dd - di).max() > 1e-6: continue
                    if dl == 0 and not di.any(): continue
                    out.append((a * 16 + b * 4 + c, tuple(int(x) for x in di), s1, s2, s3))
    out.sort(key=lambda o: sum(x * x for x in o[1]))
    return out
failed = set()
def realise(v, ctx, depth=0):
    if (v, ctx) in seeds: return seeds[(v, ctx)]
    if (v, ctx) in failed or depth > 12: return None
    for src, d, s1, s2, s3 in lift_options(ctx, v):
        if sum(x * x for x in d) >= sum(x * x for x in v): break
        r = realise(d, src, depth + 1)
        if r:
            i, j, k = r
            return (85 * i + s1, 85 * j + s2, 85 * k + s3)
    failed.add((v, ctx)); return None
results = []
targets = []
for B in [10, 100, 1000, 10**4, 10**6]:
    targets.append(((0, 1, B, B * B), (B - 1, -B, 1, 0)))        # weights 0,1,B,B^2 on letters 0..3
targets.append(((3, 7, 11, 19), None))
targets.append(((0, 2, 5, 7), None))
targets.append(((0, 1, 4, 9), None))
for wts, v in targets:
    if v is None:  # pick a short nonzero zero-sum vector orthogonal to the weights
        best = None
        for t in itertools.product(range(-6, 7), repeat=3):
            d = t + (-sum(t),)
            if any(d) and sum(d[q] * wts[q] for q in range(4)) == 0:
                if best is None or sum(x * x for x in d) < sum(x * x for x in best): best = d
        v = best
    assert sum(v) == 0 and sum(v[q] * wts[q] for q in range(4)) == 0
    found = None
    for ctx in range(64):
        r = realise(tuple(v), ctx)
        if r: found = r; break
    if not found:
        print("weights", wts, "difference", v, "NOT FOUND"); continue
    i, j, k = found
    ok_len = (j - i) == (k - j) and j > i
    ok_diff = diff(i, j, k) == tuple(v)
    s1 = sum(wts[c] * (C(j)[c] - C(i)[c]) for c in range(4)); s2 = sum(wts[c] * (C(k)[c] - C(j)[c]) for c in range(4))
    print(f"weights {wts}: additive square at positions [{i},{j}) [{j},{k}) half-length {j - i}: "
          f"equal lengths {ok_len}, difference matches {ok_diff}, block sums {s1} == {s2}: {s1 == s2}")
    results.append(dict(weights=wts, i=i, j=j, k=k, sum=s1, ok=ok_len and ok_diff and s1 == s2))
json.dump(results, open("explicit_squares.json", "w"), indent=1)
print("ALL VERIFIED" if all(r["ok"] for r in results) and len(results) == len(targets) else "SOME FAILED")
