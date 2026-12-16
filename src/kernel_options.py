# Precomputes the lifting options per (target context, class of e) for kernel_cert.py.
# Kernel certificate generator, step 1: closure records with options of pairwise distinct e.
import numpy as np, itertools, pickle, collections, time, sys
exec(open('verify_fix.py').read().split("# (B) base")[0])
Fm = np.load("F2_50.0_base.npy")
fv = np.array([-531, 4059, -2316, -701], dtype=np.int64)
PHI = np.array([[(x + c) % 4 for x in P] for c in range(4)])
QQ = np.zeros((4, 86, 4), dtype=np.int64)
for x in range(4):
    for r in range(85): QQ[x, r + 1] = QQ[x, r]; QQ[x, r + 1, PHI[x, r]] += 1
S1, S2, S3 = [a.ravel() for a in np.meshgrid(np.arange(85), np.arange(85), np.arange(85), indexing='ij')]
D2 = 2 * S2 - S1 - S3
adm = np.isin(D2, [-86, -85, -84, -1, 0, 1, 84, 85, 86])
S1, S2, S3, D2 = S1[adm], S2[adm], S3[adm], D2[adm]
FULL = (1 << 511) - 1
def inF(c, s):
    row = IDX[c % D]; return row >= 0 and bool(Fm[row, s])
B = {}
for rho in (0, 64, 21):
    for src in range(64):
        x = 0
        for j in range(511):
            if inF(rho + 85 * j, src): x |= 1 << j
        B[(rho, src)] = x
def rot(x, j0): return ((x >> j0) | (x << (511 - j0))) & FULL
# all options grouped by (tgt, class of e)
opts = collections.defaultdict(list)
for a, b, c in itertools.product(range(4), repeat=3):
    E = 2 * QQ[b][S2] - QQ[a][S1] - QQ[c][S3]
    TG = PHI[a][S1] * 16 + PHI[b][S2] * 4 + PHI[c][S3]
    CE = (E @ fv) % D
    for i in range(len(S1)):
        opts[(int(TG[i]), int(CE[i]))].append((a, b, c, int(S1[i]), int(S2[i]), int(S3[i]), tuple(int(t) for t in E[i]), int(D2[i])))
print("option buckets", len(opts)); sys.stdout.flush()
pickle.dump((B,), open("kB.pkl", "wb"))
pickle.dump(dict(opts), open("kopts.pkl", "wb"))
