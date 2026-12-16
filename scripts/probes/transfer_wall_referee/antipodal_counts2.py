"""Referee: (32,6,p) census files at p = 257, 353, 449 read as data, every class re-verified as an
F_p pencil; counts of accidental classes with no antipodal fibre (and none in one parity class)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: antipodal_counts2.py")
    for _p in (257, 353, 449):
        _path = f'../raw_32_6_{_p}.txt'
        try:
            with open(_path, encoding="utf-8") as _source:
                _rows = [_line for _line in _source if _line.strip() and not _line.startswith('#')]
        except OSError as _error:
            _sys.exit(f"usage: antipodal_counts2.py (run from the directory whose parent contains raw_32_6_257.txt, raw_32_6_353.txt and raw_32_6_449.txt: {_error})")
        if not _rows:
            _sys.exit(f"usage: antipodal_counts2.py ({_path} contains no class rows)")

from rt_lib import Cyc, is_pencil_exps, char0_dependent, order_mod
N = 32
cy = Cyc(N)
for p in (257, 353, 449):
    path = f'../raw_32_6_{p}.txt'
    rows, g = [], None
    for line in open(path):
        if line.startswith('#'):
            g = int(line.split('g=')[1].split()[0])
            continue
        if line.strip():
            rows.append([[i for i in range(N) if int(h, 16) >> i & 1] for h in line.split()[:3]])
    assert order_mod(g, N, p) == N
    acc = noanti = strict = 0
    for A, B, C in rows:
        assert is_pencil_exps(A, B, C, g, p) is not None
        if char0_dependent(cy, A, B, C):
            continue
        acc += 1
        anti = [set((x + 16) % 32 for x in S) == set(S) for S in (A, B, C)]
        par = [len({x % 2 for x in S}) == 1 for S in (A, B, C)]
        if not any(anti):
            noanti += 1
            if not any(par):
                strict += 1
    print(f'p={p}: classes {len(rows)}, accidental {acc}, no antipodal fibre {noanti}, strict {strict}')
