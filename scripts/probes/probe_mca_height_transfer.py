"""Height adjustments using exact third-order MCA ranks. Requires C++17."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from probe_mca_third_quotient import BLS, BUDGET, N, controls, verify
from probe_mca_two_stage import rank_moments

CASES = (
    (8, 324497023, 6, (49, 46, 118, 2148), (600, 570, 1450, 27924)),
    (16, 215946738, 13, (56, 64, 179, 3302), (1200, 1308, 3861, 99060)),
)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for this certificate.")
    assert N == 2**30 and BUDGET == BLS//2**128
    controls()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "flags"
        source = Path(__file__).with_name("probe_mca_third_flags.cpp")
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(exe)], check=True)
        for case in CASES:
            den, agreement, _, primary, auxiliary = case
            assert N % den == 0 and N//den < agreement <= N
            print(f"1/{den} A={agreement}")
            scores = rank_moments(exe, ((primary,), (auxiliary,)), agreement, N//den-1)
            verify(scores[auxiliary], case)


if __name__ == "__main__":
    main()
