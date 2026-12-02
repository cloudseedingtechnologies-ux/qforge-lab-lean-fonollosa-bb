#!/usr/bin/env python3
"""Independent consistency check of data/fon10_per_modulus.csv against data/engine_logs/*.log.
Checks: N=569..640 contiguous, no duplicates, all EMPTY/found=0/verify_fail=0/no overflow, each log's sha256 and
re-parsed (N, found, nodes, lvl) equal the ledger. Exit 0 only if everything holds. Run from the repo root."""
import csv, hashlib, re, sys
rows = list(csv.DictReader(open('data/fon10_per_modulus.csv')))
Ns = [int(r['N']) for r in rows]
ok = (Ns == list(range(569, 641)))
pat = re.compile(r'n=(\d+)\s+N=(\d+)\s+mode=(\w+)\s+found=(\d+)\s+orbits=(\d+)\s+verified=(\d+)\s+verify_fail=(\d+)\s+nodes=(\d+)\s+orbsum=(\w+)\s+secs=([0-9.]+)\s+lvl=([0-9,]+)')
total = 0
for r in rows:
    N = int(r['N']); p = 'data/engine_logs/fon10_N%04d.log' % N
    raw = open(p, 'rb').read(); m = pat.search(raw.decode())
    good = (hashlib.sha256(raw).hexdigest() == r['log_sha256'] and m is not None and int(m.group(2)) == N and int(m.group(1)) == 10
            and int(m.group(4)) == 0 and int(m.group(7)) == 0 and int(m.group(8)) == int(r['nodes']) and m.group(11) == r['lvl']
            and r['status'] == 'EMPTY' and r['found'] == '0' and r['verify_fail'] == '0' and r['overflow_flag'] == 'False')
    if not good: print('BAD', N); ok = False
    total += int(r['nodes'])
print('rows', len(rows), 'total_nodes', total, 'OK' if ok else 'FAIL')
sys.exit(0 if ok else 1)
