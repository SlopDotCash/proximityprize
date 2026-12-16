
import sys as _sys

if len(_sys.argv) < 2 or (__name__ == "__main__" and len(_sys.argv) > 2):
    _sys.exit("usage: small_board.py PROBE_DIR")
import os as _os
if __name__ == "__main__" and not _os.path.isfile(_os.path.join(_sys.argv[1], "probe_rotated_locator_union.py")):
    _sys.exit("usage: small_board.py PROBE_DIR (directory must contain probe_rotated_locator_union.py)")

# Driver: run only the repository's own small-board validation of the C++ pair counter.
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
sys.path.insert(0, sys.argv[1])
import probe_rotated_locator_union as m
with TemporaryDirectory() as t:
    exe = Path(t) / "rlu"
    run(["c++", "-O3", "-std=c++20", str(m.SOURCE), "-o", str(exe)], check=True)
    m.check_small_board(exe, 8, 2, 3)
    m.check_small_board(exe, 16, 4, 5, expand=True)
    m.check_small_board(exe, 32, 8, 5)
    # extra: order 32 with 4 anchors (closer to the production 4-anchor geometry)
    m.check_small_board(exe, 32, 4, 5)
print("small boards OK")
