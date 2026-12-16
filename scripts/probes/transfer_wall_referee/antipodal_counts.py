"""Referee count for transfer-identities 3.2: among accidental (32,6,p) classes, how many have no
antipodal fibre, and how many have neither an antipodal fibre nor a fibre inside one parity class."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: antipodal_counts.py")
    for _path in ('../raw_32_6_97.txt', '../raw_32_6_193.txt'):
        try:
            with open(_path, encoding="utf-8") as _source:
                _rows = [_line for _line in _source if _line.strip() and not _line.startswith('#')]
        except OSError as _error:
            _sys.exit(f"usage: antipodal_counts.py (run from the directory whose parent contains raw_32_6_97.txt and raw_32_6_193.txt: {_error})")
        if not _rows:
            _sys.exit(f"usage: antipodal_counts.py ({_path} contains no class rows)")

import sys
from rt_lib import Cyc, is_pencil_exps, char0_dependent
N = 32
cy = Cyc(N)
for path, p, g in (('../raw_32_6_97.txt', 97, 28), ('../raw_32_6_193.txt', 193, None)):
    rows = []
    for line in open(path):
        if line.startswith('#'):
            if 'g=' in line:
                g = int(line.split('g=')[1].split()[0])
            continue
        if line.strip():
            rows.append([[i for i in range(N) if int(h, 16) >> i & 1] for h in line.split()[:3]])
    acc = noanti = noanti_nopar = 0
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
                noanti_nopar += 1
    print(f'p={p} g={g}: classes {len(rows)}, accidental {acc}, no antipodal fibre {noanti},'
          f' no antipodal and no one-parity fibre {noanti_nopar}')
