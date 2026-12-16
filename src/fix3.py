# Extended induction: track "near-squares" too.
# Objects: position triples i<j<k of K with gaps g1=j-i>=1, g2=k-j>=1, delta = g1-g2 in {-1,0,1}.
# Generalised difference d = 2C(j) - C(i) - C(k)  (sum(d) = delta). delta = 0, d != 0 never happens
# (K is abelian-square-free); delta = 0 and d = v is exactly an adjacent equal-length pair with P-difference v.
# Lifting lemma (exact, uses K = phi(K)): for 0 <= s1,s2,s3 <= 84, positions (85i+s1, 85j+s2, 85k+s3)
#   have gaps 85g + (s2-s1), 85g2 + (s3-s2) >= 1, delta' = 85 delta + 2 s2 - s1 - s3,
#   d' = M d + e,  e = 2 Q_{s2}(b) - Q_{s1}(a) - Q_{s3}(c),  context (phi(a)[s1], phi(b)[s2], phi(c)[s3]).
# Claim H(F): for each class r of Z^4/M Z^4 with sum(r) = delta' mod 85, delta' in {-1,0,1}, every v in class r
#   with sum(v) = delta' (v != 0) is realised with every context in F[r].
# Step: given v (|v| > T), target c' in F[r]: option with class(e) = r, delta' - 85 delta = 2s2-s1-s3,
#   d = M^-1(v-e) integral, sum delta, nonzero (v != e), |d| < |v|; class(d) = z + h(e) with z ranging
#   over the 511 sum-zero classes as v ranges over lifts of r. Need src in F[class(d)] for every z.
# Base: |v| <= T, contexts read off a prefix of K (explicit certificates).
import numpy as np, itertools, sys, collections, math
p = '0120232123203231301020103101213121021232021013010203212320231210212320232132303132120'
phi = np.array([[(int(ch) + c) % 4 for ch in p] for c in range(4)])
n = [p.count(str(c)) for c in range(4)]
M = np.array([[n[(a - c) % 4] for c in range(4)] for a in range(4)], dtype=np.int64)
det = int(round(np.linalg.det(M)))
adj = np.round(np.linalg.inv(M) * det).astype(np.int64)
assert (M @ adj == det * np.eye(4, dtype=np.int64)).all()
Q = np.array([[np.bincount(phi[x][:r], minlength=4) for r in range(86)] for x in range(4)], dtype=np.int64)  # Q[x][r]

E0 = float(sys.argv[1]); USEBASE = sys.argv[2] == 'base'
pass

def keys(X):  # rows -> class keys (tuple)
    return [tuple(r) for r in ((np.asarray(X, dtype=np.int64) @ adj.T) % det).tolist()]
# relevant classes: sums -1,0,1 ; sum-zero subgroup Z (511)
idx, reps, csum = {}, [], []
box = np.array(list(itertools.product(range(-12, 13), repeat=4)), dtype=np.int64)
box = box[np.abs(box.sum(1)) <= 1]
box = box[np.argsort((box ** 2).sum(1), kind='stable')]
for x, k in zip(box, keys(box)):
    if k not in idx: idx[k] = len(reps); reps.append(x); csum.append(int(x.sum()))
reps = np.array(reps); NC = len(reps)
zero_classes = [i for i in range(NC) if csum[i] == 0]
print("classes with sum in {-1,0,1}:", NC, " sum-zero classes:", len(zero_classes))
assert NC == 3 * 511 and len(zero_classes) == 511
def cls_of(X): return np.array([idx[k] for k in keys(X)])
# addition: Z (511) + any class -> class
Zrep = reps[zero_classes]
addZ = np.zeros((511, NC), dtype=np.int32)
for h in range(NC): addZ[:, h] = cls_of(Zrep + reps[h])

# options: for each context (a,b,c) and shifts with 2s2-s1-s3 = delta' - 85 delta
S = np.array(list(itertools.product(range(85), repeat=3)), dtype=np.int64)
D2 = 2 * S[:, 1] - S[:, 0] - S[:, 2]
opts = collections.defaultdict(list)   # (target ctx, class r) -> list of (src ctx, h)
seen = set()
for dl in (-1, 0, 1):
    for dlp in (-1, 0, 1):
        sel = S[D2 == dlp - 85 * dl]
        for a, b, c in itertools.product(range(4), repeat=3):
            E = 2 * Q[b][sel[:, 1]] - Q[a][sel[:, 0]] - Q[c][sel[:, 2]]
            ok = (E ** 2).sum(1) <= E0 * E0
            if not ok.any(): continue
            Es, Ss = E[ok], sel[ok]
            tg = phi[a][Ss[:, 0]] * 16 + phi[b][Ss[:, 1]] * 4 + phi[c][Ss[:, 2]]
            r = cls_of(Es)
            # h = class(M^-1 (v_r - e))
            U = reps[r] - Es
            Y = U @ adj.T
            assert (Y % det == 0).all()
            h = cls_of(Y // det)
            assert all(csum[hh] == dl for hh in h)
            src = a * 16 + b * 4 + c
            for t_, r_, h_ in zip(tg.tolist(), r.tolist(), h.tolist()):
                kk = (t_, r_, src, h_)
                if kk not in seen: seen.add(kk); opts[(t_, r_)].append((src, h_))
print("distinct options:", len(seen))

F = np.ones((NC, 64), dtype=bool)
if USEBASE:
    RM = int(sys.argv[3]); Wd = 2 * RM + 1
    T = np.fromfile(sys.argv[4], dtype=np.uint64).reshape(3, Wd, Wd, Wd)
    g = np.arange(-RM, RM + 1)
    V0, V1, V2 = np.meshgrid(g, g, g, indexing='ij')
    rows, masks = [], []
    for si, sm in enumerate((-1, 0, 1)):
        V3 = sm - V0 - V1 - V2
        X = np.stack([V0, V1, V2, V3], -1).reshape(-1, 4)
        mk = T[si].reshape(-1)
        sel = ((X ** 2).sum(1) <= E0 * E0) & (np.abs(X).sum(1) > 0)
        rows.append(X[sel]); masks.append(mk[sel])
    base = np.concatenate(rows); bm = np.concatenate(masks)
    print("base vectors:", len(base), " missing:", int((bm == 0).sum()))
    assert RM >= E0
    bc = cls_of(base)
    allowed = np.full(NC, np.uint64(2**64 - 1), dtype=np.uint64)
    np.bitwise_and.at(allowed, bc, bm)
    for r in range(NC):
        F[r] &= np.array([(int(allowed[r]) >> c) & 1 for c in range(64)], dtype=bool)
    print("after base: empty classes", int((~F.any(1)).sum()), "mean |F|", round(F.sum(1).mean(), 1))
it = 0
while True:
    it += 1; changed = 0
    for r in range(NC):
        for tg in np.nonzero(F[r])[0]:
            ok = np.zeros(511, dtype=bool)
            for (src, h) in opts.get((int(tg), r), ()):
                ok |= F[addZ[:, h], src]
                if ok.all(): break
            if not ok.all(): F[r, tg] = False; changed += 1
    print(f"iter {it}: removed {changed}; empty classes {int((~F.any(1)).sum())}; mean |F| {F.sum(1).mean():.1f}")
    if changed == 0: break
zero_ok = all(F[z].any() for z in zero_classes)
print("sum-zero classes all nonempty:", zero_ok, "| all classes nonempty:", bool(F.any(1).all()))
np.save(f"F2_{E0}_{"base" if USEBASE else "nobase"}.npy", F); np.save("F_reps.npy", reps)
