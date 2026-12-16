#!/bin/sh
# Reruns the whole verification from scratch in ./work (about 7 minutes on 2 cores).
set -e
mkdir -p work && cp src/* work/ && cd work
echo "== 1. lifting lemma vs explicit prefix";        python3 test_lemma.py
echo "== 2. base table + certificate";                 gcc -O3 -march=native -o liftc liftc.c -lm
./liftc 300000 600 50 50 base50c.bin cert50.bin
echo "== 3. independent certificate check";           python3 check_cert.py cert50.bin | grep -v "^  records"
echo "== 4. fixed point";                              python3 fix3.py 50 base 50 base50_checked.bin | tail -3
echo "== 5. independent closure verification";        python3 verify_fix.py
echo "== 6. explicit additive squares";                python3 e2e.py | tail -9
cmp F2_50.0_base.npy ../data/F2_50.0_base.npy && echo "fixed point identical to data/F2_50.0_base.npy"
cmp base50_checked.bin ../data/base50_checked.bin && echo "base table identical to data/base50_checked.bin"
