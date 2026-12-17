"""Check the arithmetic after the common-phase and norm bounds."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

N = 23125839625857636375866681264198123520
E = 23224916803846013329711220740532994048
M = (3 * N - E + 511) // 512
ROWS = [
    (128, 3775, 1111, 520092586, 126),
    (128, 3777, 1110, 520092587, 120),
    (128, 3779, 1109, 520092588, 119),
    (127, 1888, 2221, 520091476, 121),
    (127, 1889, 2220, 520091477, 120),
]


def verify():
    """Replay the listed shift counts and bounds on exceptional primes."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert M == 90141800925247843355251607523557376
    for bits, shifts, gain, limit, cap in ROWS:
        loss = M - (1 << bits) // shifts
        assert loss > 0 and (2 * shifts - 1) * M**2 < 2**254
        count = M * (M - 1) // (128 * loss)
        assert count < 2**cap
        assert (1 << 22) // shifts == gain
        assert 124 * 2**22 + 1 - gain == limit
        print(bits, shifts, gain, limit, count)


if __name__ == "__main__":
    verify()
