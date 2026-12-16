"""Dihedral stabiliser of a pencil (as a set of three fibres) and of each fibre.
usage: python3 symmetry.py N maskA maskB maskC   (hex masks)  or  python3 symmetry.py N --file raw
"""

import sys as _sys

if __name__ == "__main__" and not ((len(_sys.argv) == 5 and _sys.argv[2] != "--file") or (len(_sys.argv) == 4 and _sys.argv[2] == "--file")):
    _sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")

import sys
from pencil_lib import mask_to_set

def stab(N, masks):
    S = [frozenset(mask_to_set(m, N)) for m in masks]
    out = []
    for s in (1, -1):
        for r in range(N):
            img = [frozenset((s * x + r) % N for x in F) for F in S]
            if set(img) == set(S) and not (s == 1 and r == 0):
                perm = tuple(S.index(F) for F in img)
                out.append(("rot" if s == 1 else "refl", r, perm))
    return out

if __name__ == "__main__":
    try:
        N = int(sys.argv[1])
        masks = None if sys.argv[2] == "--file" else [int(x, 16) for x in sys.argv[2:5]]
    except ValueError:
        sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")
    if N < 1 or (masks is not None and any(m < 0 or m.bit_length() > N for m in masks)):
        sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")
    if sys.argv[2] == "--file":
        entries = []
        try:
            with open(sys.argv[3]) as fh:
                lines = fh.readlines()
        except (OSError, UnicodeError):
            sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")
        for ln in lines:
            if ln.startswith("#") or not ln.strip():
                continue
            parts = ln.split()
            if parts[0] == "SOL":
                parts = parts[1:4]
            try:
                masks = [int(x, 16) for x in parts[:3]]
            except ValueError:
                sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")
            if len(masks) != 3 or any(m < 0 or m.bit_length() > N for m in masks):
                sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")
            entries.append((parts[:3], masks))
        if not entries:
            sys.exit("usage: symmetry.py N MASKA MASKB MASKC | N --file RAW")
        for parts, masks in entries:
            print(" ".join(parts), stab(N, masks))
    else:
        print(stab(N, masks))
