# Computes the kernel-sized closure certificate (see lean/README.md, "Kernel cost"). Run from a directory
# holding verify_fix.py, F_reps.npy and F2_50.0_base.npy.
# Kernel-sized closure certificate: for each class r and context k in F(r), a few lifting options whose
# coverage of the 511 sum-zero class shifts is complete, twice, with distinct corrections e.
import numpy as np, itertools, pickle, collections, time
exec(open('verify_fix.py').read().split("# (B) base")[0])
Fm = np.load("F2_50.0_base.npy")            # (1533, 64) bool, rows <-> reps
fv = np.array([-531, 4059, -2316, -701], dtype=np.int64)
assert ((fv - f) % D == 0).all()
PHI = np.array([[(x + c) % 4 for x in P] for c in range(4)])
QQ = np.zeros((4, 86, 4), dtype=np.int64)
for x in range(4):
    for r in range(85): QQ[x, r + 1] = QQ[x, r]; QQ[x, r + 1, PHI[x, r]] += 1
S1, S2, S3 = [a.ravel() for a in np.meshgrid(np.arange(85), np.arange(85), np.arange(85), indexing='ij')]
D2 = 2 * S2 - S1 - S3
adm = np.isin(D2, [-86, -85, -84, -1, 0, 1, 84, 85, 86])
S1, S2, S3, D2 = S1[adm], S2[adm], S3[adm], D2[adm]
print("admissible shift triples", len(S1))
# B[rho][src]: bit j = src in F(rho + 85 j)
FULL = (1 << 511) - 1
B = {}
for rho in (0, 64, 21):
    for src in range(64):
        x = 0
        for j in range(511):
            row = IDX[(rho + 85 * j) % D]
            if row >= 0 and Fm[row, src]: x |= 1 << j
        B[(rho, src)] = x
def rot(x, j0): return ((x >> j0) | (x << (511 - j0))) & FULL
t0 = time.time()
cert = {}; stats = collections.Counter(); nopt = []
for a, b, c in itertools.product(range(4), repeat=3):
    src = a * 16 + b * 4 + c
    E = 2 * QQ[b][S2] - QQ[a][S1] - QQ[c][S3]
    TG = PHI[a][S1] * 16 + PHI[b][S2] * 4 + PHI[c][S3]
    CE = (E @ fv) % D
    rows = IDX[CE]
    keep = rows >= 0
    for i in np.nonzero(keep)[0]:
        r = int(rows[i]); k = int(TG[i])
        if not Fm[r, k]: continue
        vr = reps[r]; e = E[i]
        if (int(vr.sum()) - int(D2[i])) not in (-85, 0, 85): continue
        u = (vr - e) @ ADJ.T
        assert (u % D == 0).all()
        d0 = u // D; h0 = int((d0 @ fv) % D); rho = h0 % 85; j0 = h0 // 85
        m = rot(B[(rho, src)], j0)
        if m == 0: continue
        cert.setdefault((r, k), {}).setdefault(tuple(e.tolist()), []).append((m, (a, b, c, int(S1[i]), int(S2[i]), int(S3[i]))))
print("collected", time.time() - t0, "s; targets with options", len(cert))
# greedy double cover with distinct e
out = {}; fails = 0
for r in range(len(reps)):
    for k in np.nonzero(Fm[r])[0]:
        groups = cert.get((r, int(k)), {})
        # best option per distinct e (largest mask)
        cands = []
        for e, lst in groups.items():
            m, o = max(lst, key=lambda t: bin(t[0]).count("1"))
            # union of all options with this e (any of them works for that e)
            cands.append((e, lst))
        U1 = 0; U2 = 0; chosen = []
        # simple greedy: pick (e, option) maximising new coverage of U2-deficit
        avail = [(e, m, o) for e, lst in groups.items() for m, o in lst]
        used_e = set()
        while U2 != FULL:
            best = None; bg = 0
            for e, m, o in avail:
                if e in used_e:
                    gain = bin(m & ~U1).count("1")   # same e only helps first cover
                else:
                    gain = bin(m & ~U2).count("1") + bin(m & ~U1).count("1")
                if gain > bg: bg = gain; best = (e, m, o)
            if best is None: break
            e, m, o = best
            if e in used_e:
                U1 |= m
            else:
                U2 |= (U1 & m); U1 |= m; used_e.add(e)
            chosen.append(o)
            # recompute U2 properly: count distinct-e coverage
            pe = collections.defaultdict(int)
            for (ee, mm, oo) in [(x[0], x[1], x[2]) for x in avail if x[2] in chosen]: pe[ee] |= mm
            U1 = 0; U2 = 0
            for mm in pe.values(): U2 |= U1 & mm; U1 |= mm
        if U2 != FULL: fails += 1; stats["fail_single" if U1 == FULL else "fail_none"] += 1
        ch = [(e, m, o) for (e, m, o) in avail if o in chosen]
        out[(r, int(k))] = ch; nopt.append(len(chosen))
print("targets", len(out), "fails", fails, dict(stats))
print("options per target: mean %.2f max %d total %d" % (np.mean(nopt), max(nopt), sum(nopt)))
pickle.dump(out, open("kcert.pkl", "wb"))
# exceptions: options whose coverage is not all double-covered
pe_bad = 0; exc = set()
for (r, k), ch in out.items():
    pe = collections.defaultdict(int)
    for e, m, o in ch: pe[e] |= m
    U1 = 0; U2 = 0
    for mm in pe.values(): U2 |= U1 & mm; U1 |= mm
    for e, m, o in ch:
        if m & ~U2 & FULL:
            n = sum(x * x for x in e)
            if n >= 100: exc.add((e, k))
print("exception pairs (e, context) with |e|^2 >= 100:", len(exc))
pickle.dump(exc, open("kexc.pkl", "wb"))
print("time", time.time() - t0)
