
import sys as _sys

if len(_sys.argv) < 2 or (__name__ == "__main__" and len(_sys.argv) > 2):
    _sys.exit("usage: small_board64.py PROBE_DIR")

# Driver: validate the repository's C++ pair counter at the production quotient order 64, 4 anchors,
# with small subset sizes where explicit enumeration is feasible.
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
if not Path(sys.argv[1]).is_dir():
    _sys.exit("usage: small_board64.py PROBE_DIR")
sys.path.insert(0, sys.argv[1])
import probe_rotated_locator_union as m
with TemporaryDirectory() as t:
    exe = Path(t) / "rlu"
    run(["c++", "-O3", "-std=c++20", str(m.SOURCE), "-o", str(exe)], check=True)
    for size in (3, 4, 5):
        m.check_small_board(exe, 64, 4, size)
print("order-64 boards OK")
