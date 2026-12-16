# Independent checker for the base-case certificate (does not import or share code with lift/liftc).
# Every record claims: "generalised difference v (|v| <= 50, sum(v) in {-1,0,1}) is realised in K by a
# position triple with gaps >= 1, gap difference = sum(v), and cut letters ctx". Two record types:
#   seed  (type 0): explicit positions i, i+m, i+m+g2, re-checked on an explicitly generated prefix of K;
#   lift  (type 1): parent record (earlier in the file) + shifts s1,s2,s3; the claim follows from the
#                   lifting lemma, whose arithmetic (v = M pv + e, letters, gap difference) is re-checked.
# Output: the 64-bit context mask per vector, rebuilt only from records that pass.
import numpy as np, sys
p = '0120232123203231301020103101213121021232021013010203212320231210212320232132303132120'
P = np.array([int(c) for c in p], dtype=np.int64)
PHI = (P[None, :] + np.arange(4)[:, None]) % 4
CNT = np.bincount(P, minlength=4)
M = np.array([[CNT[(a - c) % 4] for c in range(4)] for a in range(4)], dtype=np.int64)
QQ = np.zeros((4, 86, 4), dtype=np.int64)
for x in range(4):
    for r in range(85): QQ[x, r + 1] = QQ[x, r]; QQ[x, r + 1, PHI[x, r]] += 1
RM, W = 50, 101
dt = np.dtype([('cell', '<u4'), ('x', '<u4'), ('m', '<u2'), ('ctx', 'u1'), ('type', 'u1'),
               ('pctx', 'u1'), ('s1', 'u1'), ('s2', 'u1'), ('s3', 'u1')])
R = np.fromfile(sys.argv[1], dtype=dt)
n = len(R); print("records:", n)
def decode(cell):
    cell = cell.astype(np.int64)
    v2 = cell % W - RM; t = cell // W
    v1 = t % W - RM; t //= W
    v0 = t % W - RM; s = t // W - 1
    return np.stack([v0, v1, v2, s - v0 - v1 - v2], 1), s
key = R['cell'].astype(np.int64) * 64 + R['ctx']
order = np.argsort(key, kind='stable'); sk = key[order]
assert (np.diff(sk) > 0).all(), "duplicate (vector, context) records"
print("no duplicate records")
# explicit prefix of K for seeds
L = 300000
K = P.copy()
while len(K) < L: K = ((P[None, :] + K[:, None]) % 4).reshape(-1)[:L]
Cp = np.zeros((L + 1, 4), dtype=np.int64)
for c in range(4): Cp[1:, c] = np.cumsum(K == c)
bad = 0
CH = 4_000_000
masks = {}
cellmask = np.zeros(3 * W ** 3, dtype=np.uint64)
for st in range(0, n, CH):
    r = R[st:st + CH]; idx = np.arange(st, st + len(r))
    v, s = decode(r['cell'])
    ok = (np.abs(s) <= 1) & ((v ** 2).sum(1) <= RM * RM) & ~((v == 0).all(1))
    ok &= v.sum(1) == s
    seed = r['type'] == 0; lift = r['type'] == 1
    ok &= seed | lift
    # seeds
    i = r['x'].astype(np.int64); m = r['m'].astype(np.int64); g2 = m + r['s3'].astype(np.int64) - 1
    sv = seed & (m >= 1) & (g2 >= 1) & (i + m + g2 < L)
    ii = np.where(sv, i, 0); jj = np.where(sv, i + m, 0); kk = np.where(sv, i + m + g2, 0)
    dd = 2 * Cp[jj] - Cp[ii] - Cp[kk]
    cx = K[ii] * 16 + K[jj] * 4 + K[kk]
    seed_ok = sv & (dd == v).all(1) & (cx == r['ctx']) & (v.sum(1) == m - g2)
    # lifts
    pkey = r['x'].astype(np.int64) * 64 + r['pctx']
    pos = np.searchsorted(sk, pkey); pos = np.minimum(pos, n - 1)
    found = sk[pos] == pkey
    pidx = order[pos]
    pv, ps = decode(r['x'])
    s1 = r['s1'].astype(np.int64); s2 = r['s2'].astype(np.int64); s3 = r['s3'].astype(np.int64)
    rng_ok = (s1 <= 84) & (s2 <= 84) & (s3 <= 84)
    a = r['pctx'] >> 4; b = (r['pctx'] >> 2) & 3; c = r['pctx'] & 3
    s1c, s2c, s3c = np.minimum(s1, 84), np.minimum(s2, 84), np.minimum(s3, 84)
    e = 2 * QQ[b, s2c] - QQ[a, s1c] - QQ[c, s3c]
    lv = pv @ M.T + e
    lctx = PHI[a, s1c] * 16 + PHI[b, s2c] * 4 + PHI[c, s3c]
    lift_ok = lift & found & (pidx < idx) & rng_ok & (lv == v).all(1) & (lctx == r['ctx']) & \
              (v.sum(1) == 85 * ps + 2 * s2 - s1 - s3)
    good = ok & (seed_ok | lift_ok)
    bad += int((~good).sum())
    gc = r['cell'][good].astype(np.int64); gx = r['ctx'][good].astype(np.uint64)
    np.bitwise_or.at(cellmask, gc, np.left_shift(np.uint64(1), gx))
    print(f"  records {st}..{st + len(r)}: failing {int((~good).sum())}")
print("TOTAL FAILING RECORDS:", bad)
# a lift record is only valid if its parent is valid; propagate failures (none expected)
if bad == 0:
    print("all records valid (parents always earlier and valid by induction on file order)")
cellmask.tofile("base50_checked.bin")
ref = np.fromfile("base50c.bin", dtype=np.uint64)
print("rebuilt mask table identical to lift output:", bool((ref == cellmask).all()))
