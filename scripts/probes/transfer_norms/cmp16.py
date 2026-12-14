# cross-check C enumerator against Python enumerator at n=16

import argparse as _argparse

if __name__ == "__main__":
    _argparse.ArgumentParser(
        allow_abbrev=False,
        description="Cross-check C enumerator against Python enumerator at n=16.",
        epilog="Run without arguments from the directory containing the ./penc executable.",
    ).parse_args()

from common import *
import sys
n=16
for p in [97, 113, 337]:
  for d in [2,3,4,5]:
    import subprocess
    out = subprocess.run(["./penc", str(n), str(d), str(p)], capture_output=True, text=True).stdout.split("\n")
    cl_c = set()
    for line in out:
        if not line.strip(): continue
        ms = [int(x,16) for x in line.split()]
        tr = tuple(tuple(e for e in range(n) if m>>e&1) for m in ms)
        cl_c.add(dihedral_canon(tr, n))
    g, F = enumerate_split_pencils(p, n, d)
    cl_py = set(dihedral_canon(tr, n) for tr in F)
    print(p, d, len(cl_c), len(cl_py), cl_c == cl_py)
