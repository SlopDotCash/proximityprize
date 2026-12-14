"""Order-512 exclusion for named-cubic-stabilizer.md.

Run with assertions, python-flint, fpylll, cysignals and a C++17 compiler.
All logarithms are verified by powering and both lattices rebuilt from the rows.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: named_cubic_stabilizer.py")


import os
import subprocess
import tempfile
from math import gcd, isqrt, prod
from pathlib import Path

from flint import fmpz_mat

if __package__:
    from . import named_cubic_inverse as inverse
else:
    import named_cubic_inverse as inverse

DIM = 127
RADIUS = 72


def projected_logs(field, generator, order, factors, values):
    """Lift discrete logs one prime-power digit at a time, then check by powering."""
    mul, power = field.mul, field.power
    modulus = prod(q**e for q, e in factors.items())
    assert order % modulus == 0 and power(generator, order) == field.one
    logs = [0] * len(values)
    for q, e in factors.items():
        inverse.anchor.certify_prime(q)
        base = power(generator, order // q)
        assert base != field.one
        size = isqrt(q) + 1
        table = {}
        y = field.one
        for j in range(size):
            table[y] = j
            y = mul(y, base)
        step = power(base, -size)
        other = modulus // q**e
        lift = other * pow(other, -1, q**e)
        for i, value in enumerate(values):
            residue = 0
            for k in range(e):
                target = power(
                    mul(value, power(generator, -residue)), order // q ** (k + 1)
                )
                for j in range(size):
                    if target in table:
                        break
                    target = mul(target, step)
                else:
                    raise ValueError("missing projected logarithm")
                residue += (j * size + table[target]) * q**k
            logs[i] += lift * residue
    logs = [r % modulus for r in logs]
    scale = order // modulus
    for value, r in zip(values, logs, strict=True):
        assert power(value, scale) == power(generator, r * scale)
    return modulus, logs


# Logarithms of C₁(zʲ) at the second prime, projected to order Q.
# Every supplied and derived entry is checked against the field values below.
Q = 202172094073993
# fmt: off
UNIT_LOGS = (
    24890907383582, 116518638055643, 144407040966008, 92842337583780,
    96350868497279, 184447302213174, 145067384958780, 24632361186949,
    29744647647680, 51549618373333, 37785171386329, 35074838678358,
    158505247717752, 87544232464857, 104488675472403, 137221359616647,
    178212622388485, 113049198541018, 193960302152734, 97858532107246,
    158995508585089, 49521128169337, 103444782832476, 43890460010966,
    160330684694967, 77898947904077, 171571895681275, 23283563294347,
    98198505266214, 132500128887072, 159435395725841, 162575719988838,
    116413703870214, 59715594689372, 198324989845581, 67334364469516,
    168842791846802, 33337885365054, 166785043647393, 34888613267524,
    48403692019011, 111326670499726, 17516809029675, 108504624637032,
    194510973204192, 163700391585735, 78436502313389, 43288667658173,
    185052203019988, 145201976914443, 27067742972379, 104406494151127,
    164320905699796, 43045350126991, 148779079425799, 148223290970125,
    42903390286550, 189863753416066, 42738261206596, 175072611558855,
    189453186795703, 37934506332794, 174963710956721, 38282278534921,
    11837365175925, 61419411265531, 161889185001482, 174078388950339,
    168893284153854, 58497094016778, 384022631282, 92310675482440,
    49841722272239, 99408025371441, 74387301235902, 37354433068391,
    179559795384080, 88827253252359, 50159277276361, 146063033364742,
    59235329720008, 145203729177568, 180015635147868, 1964692954692,
    176504677922152, 31347587707445, 173568319369284, 45407569227059,
    157653152239015, 94755570084157, 70212539312529, 20451029948550,
    158073073108203, 117147187273144, 5674042390799, 47796303982063,
    106911954463667, 156913407672004, 29200787926357, 155737883403976,
    50438385107694, 57738410195229, 31820439713405, 120674734492409,
    15891061789414, 42576584449137, 71861435611419, 18203975335918,
    128189576014978, 17707518987538, 151221407367254, 167997806752447,
    174884023215074, 58182272774865, 174238771224238, 84770329510136,
    123481792428631, 186480070605482, 66977158082621, 161832793184585,
    71641774156112, 128029760614868, 68308971944663, 165582123545481,
    42294436690142, 147510465686733, 71747209783564,
)
# fmt: on


def large_rows(p, g, xs):
    """Recover two extra comparisons from a single logarithm certificate."""
    inverse.anchor.certify_prime(Q)
    scale, rem = divmod(p - 1, Q)
    assert not rem and pow(g, scale, p) != 1 and len(UNIT_LOGS) == DIM

    def log(j):
        j %= 512
        if j >= 256:
            return -log(j - 256)
        if j > 128:
            return -log(256 - j)
        assert 1 <= j <= DIM
        return UNIT_LOGS[j - 1]

    first, second = [], []
    for j, x in enumerate(xs, 1):
        a = 4 * log(j) % Q
        b = 4 * (log(3 * j) - log(j)) % Q
        f0 = (1 - x) * pow(1 + x, -1, p) % p
        f1 = (1 + x + x * x) * pow(1 - x + x * x, -1, p) % p
        assert pow(g, a * scale, p) == pow(f0, 4 * scale, p)
        assert pow(g, b * scale, p) == pow(f1, 4 * scale, p)
        first.append(a)
        second.append(b)
    yield Q, first
    yield Q, second


def rows(data):
    p, g = data["prime"], data["generator"]
    field = inverse.Cubic(data)
    power, mul = field.power, field.mul
    z = pow(g, (p - 1) // 512, p)
    assert pow(z, 2, p) == data["root"] and pow(z, 256, p) == p - 1
    xs = [pow(z, j, p) for j in range(1, DIM + 1)]
    for r in (1, 3):
        yield p, [(pow(x, r, p) + pow(x, -r, p)) % p for x in xs]

    def ratio(t, x):
        num = ((t[0] - x) % p, t[1])
        den = ((t[0] + x) % p, t[1])
        return mul(num, power(den, -1))

    factors = {q: e for q, e in inverse.anchor.FACTOR_TABLE[p].items() if q < 10**7}
    omega = field.omega
    for t in (field.one, omega, mul((pow(z, 128, p), 0), omega)):
        values = []
        for x in xs:
            value = ratio(t, x)
            if t != field.one:
                value = mul(value, ratio(power(t, -1), x))
            values.append(power(value, 4))
        if t not in (field.one, omega) and p % 3 == 2:
            # Frobenius inverts the third ratio product in the inert case.
            small = {2: 1, 3: 5, 29: 1, 543539: 1, 1302163: 1}
            yield projected_logs(field, field.generator, p + 1, small, values)
        else:
            yield projected_logs(field, (g, 0), p - 1, factors, values)

    if p % 3 == 1:
        yield from large_rows(p, g, xs)


def lattice(relations):
    """Verify each intersection by membership and its exact relative index."""
    basis = fmpz_mat([[int(i == j) for j in range(DIM)] for i in range(DIM)])
    index = 1
    checked = []
    for modulus, row in relations:
        column = fmpz_mat([[x] for x in row])
        coords = [int(x) % modulus for (x,) in (basis * column).tolist()]
        index *= modulus // gcd(modulus, *coords)
        basis = (inverse.anchor.kernel_basis(coords, modulus) * basis).lll()
        checked.append((modulus, column))
        assert abs(int(basis.det())) == index
        for m, col in checked:
            assert all(x % m == 0 for (x,) in (basis * col).tolist())
    return basis, index.bit_length()


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    h = 1 << 23
    assert 128 * h - (37 * h - 1) == 763_363_329
    assert 64 * (h - 1) * (5 * h - 2) >= 287 * h**2
    assert 64 * (h - h // 8) * (5 * h + h // 8) == 287 * h**2
    fields = inverse.joint.verify_fields(inverse.PROBES / "mu256_unit_logs.json")
    source = Path(inverse.joint.__file__).with_suffix(".cpp")
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "enumerate"
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", source, "-o", binary],
            check=True,
        )
        for data in fields:
            relations = list(rows(data))
            basis, bits = lattice(relations)
            print(
                data["prime"],
                "orders",
                [m for m, _ in relations[2:]],
                "index bits",
                bits,
                flush=True,
            )
            gram = inverse.joint.short_basis(basis * basis.transpose(), 26)
            args = inverse.joint.outer_bound(gram, 1, RADIUS)
            result = subprocess.check_output(
                [binary], input=" ".join(map(str, args)), text=True
            )
            nodes, hit = map(int, result.split())
            print("radius squared", RADIUS, "nodes", nodes, "hit", hit, flush=True)
            assert nodes > 0 and hit == 0


if __name__ == "__main__":
    main()
