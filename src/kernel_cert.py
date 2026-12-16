# Builds the demand-driven kernel certificate (lean/KeranenAdditive/Kernel). Run from a directory holding
# verify_fix.py, F_reps.npy, F2_50.0_base.npy and the option table written by kernel_options.py; then run
# kernel_emit.py. Usage: python3 kernel_cert.py 65
# Demand-driven certificate: smallest closed set R of (class, context) pairs reachable from one context per
# sum-zero class, using options available in F. Base threshold n < NB.
import numpy as np, pickle, collections, itertools, time, sys
exec(open('verify_fix.py').read().split("# (B) base")[0])
NB = int(sys.argv[1]) if len(sys.argv) > 1 else 65
Fm = np.load("F2_50.0_base.npy")
fv = np.array([-531, 4059, -2316, -701], dtype=np.int64)
opts = pickle.load(open("kopts.pkl", "rb"))
FULL = (1 << 511) - 1
inF = lambda c, s: IDX[c % D] >= 0 and bool(Fm[IDX[c % D], s])
def info(v, o):
    a, b, c, s1, s2, s3, e, d2 = o
    if (int(sum(v)) - d2) not in (-85, 0, 85): return None
    w = (np.array(v) - np.array(e)) @ ADJ.T
    d = w // D
    return d, int((d @ fv) % D), a * 16 + b * 4 + c
# small vectors per class
small = collections.defaultdict(list)
for v in itertools.product(range(-8, 9), repeat=3):
    for s in (-1, 0, 1):
        vv = (v[0], v[1], v[2], s - sum(v)); n = sum(t * t for t in vv)
        if 0 < n < NB: small[int(np.dot(vv, fv) % D)].append(vv)
R = set(); queue = []; DONE = set(); EXC = set()
def need(c, s):
    c %= D
    if (c, s) not in R:
        assert inF(c, s)
        R.add((c, s)); queue.append((c, s))
# seeds: for each sum-zero class, the context of F with the most... just the first
for j in range(511):
    r = 85 * j
    ks = [k for k in range(64) if inF(r, k)]
    need(r, ks[0])
ALTC = {}
def base_pair(v, k, r):
    global nbase, nseed
    n = sum(t * t for t in v); best = None
    for o in opts.get((k, r), []):
        res = info(v, o)
        if res is None: continue
        d, h, src = res
        if not d.any() or int(d @ d) >= n or not inF(h, src): continue
        sc = (h, src) in R
        if best is None or sc > best[0]: best = (sc, h, src, o)
    if best: need(best[1], best[2]); nbase += 1; BASE[(v, k)] = best[3]
    else: nseed += 1; BASE[(v, k)] = None
def add_exc(e, r):
    if e in EXC or sum(x * x for x in e) < NB: return
    EXC.add(e); small[r].append(e)
    for (rr, kk) in list(DONE):
        if rr == r: base_pair(e, kk, r)
def alt_of(e, k, r):
    key = (e, k)
    if key not in ALTC:
        ev = np.array(e); ne = int(ev @ ev); cands = []
        for o2 in opts.get((k, r), []):
            res = info(ev, o2)
            if res is None: continue
            d, h, src = res
            if not d.any() or int(d @ d) >= ne or not inF(h, src): continue
            cands.append((h, src, o2))
        ALTC[key] = cands
    return ALTC[key]
def needs_alt(o):
    e = o[6]; return sum(x * x for x in e) >= NB and o[7] in (-1, 0, 1)
nt = nalt = nbase = nseed = 0; t0 = time.time()
TGT = {}; BASE = {}
while queue:
    r, k = queue.pop()
    vr = reps[IDX[r]]
    cand = []
    for o in opts.get((k, r), []):
        res = info(vr, o)
        if res is None: continue
        if needs_alt(o) and not alt_of(o[6], k, r) and sum(x * x for x in o[6]) >= 100: continue
        d, h, src = res
        bits = 0
        for kk in range(511):
            if inF(h + 85 * kk, src): bits |= 1 << kk
        if bits: cand.append((o, h, src, bits))
    # greedy single cover preferring already-required bits
    U = 0; chosen = []
    while U != FULL:
        best = None; bs = -1e9
        for o, h, src, bits in cand:
            newb = bits & ~U
            if not newb: continue
            nb = bin(newb).count("1")
            cost = sum(1 for kk in range(511) if newb >> kk & 1 and ((h + 85 * kk) % D, src) not in R)
            sc = nb - 2.0 * cost
            if sc > bs: bs, best = sc, (o, h, src, newb)
        o, h, src, newb = best
        U |= newb; chosen.append(o)
        for kk in range(511):
            if newb >> kk & 1: need(h + 85 * kk, src)
    nt += 1
    # risky options: alternative lift for v = e
    rec = []
    for o in chosen:
        e = np.array(o[6]); ne = int(e @ e); alt = None
        if needs_alt(o):
            best = None
            for h, src, o2 in alt_of(o[6], k, r):
                sc = (h, src) in R
                if best is None or sc > best[0]: best = (sc, h, src, o2)
            if best:
                need(best[1], best[2]); nalt += 1; alt = best[3]
            else:
                assert ne < 100; alt = "BASE"; add_exc(tuple(o[6]), r)
        rec.append((o, alt))
    TGT[(r, k)] = rec
    DONE.add((r, k))
    for v in small[r]:
        base_pair(v, k, r)
    if nt % 5000 == 0: print(nt, len(R), len(queue), len(EXC), round(time.time() - t0)); sys.stdout.flush()
print(f"NB={NB}: targets {nt}, base lifts {nbase}, seeds {nseed}, alternatives {nalt}, exceptional vectors {len(EXC)}, time {round(time.time()-t0)}s")
pickle.dump((R, TGT, BASE, EXC), open(f"kdemand_{NB}.pkl", "wb"))
print("max options per target", max(len(x) for x in TGT.values()))
raise SystemExit
def _unused():
    for v in small[r]:
        n = sum(t * t for t in v); best = None
        for o in opts.get((k, r), []):
            res = info(v, o)
            if res is None: continue
            d, h, src = res
            if not d.any() or int(d @ d) >= n or not inF(h, src): continue
            sc = (h, src) in R
            if best is None or sc > best[0]: best = (sc, h, src, o)
        if best: need(best[1], best[2]); nbase += 1; BASE[(v, k)] = best[3]
        else: nseed += 1; BASE[(v, k)] = None
    if nt % 5000 == 0: print(nt, len(R), len(queue), round(time.time() - t0)); sys.stdout.flush()
print(f"NB={NB}: targets {nt} (full F: 93072), base lifts {nbase}, seeds {nseed}, alternatives {nalt}, time {round(time.time()-t0)}s")
pickle.dump((R, TGT, BASE), open(f"kdemand_{NB}.pkl", "wb"))
print("max options per target", max(len(x) for x in TGT.values()))
