"""Referee analysis of the (n, d, p) = (32, 6, 97) census produced by transfer-identities.md
(raw_32_6_97.txt, bitmasks read as data and re-verified here).

For every class: F_p pencil test, char-0 test, Case I/II, characteristic-zero vanishing pattern
Z = {i : E_i = 0 in Z[zeta_32]} (Case I), Galois stabiliser T, reflection symmetry
(a map x -> c/x exchanging two fibres and fixing the third), antipodality.
Checks two claims of transfer-norms.md:
  * the Galois pair E, 3E with T = {+-1, +-3}, {+-1, +-11}, E_2 = E_3 = E_4 = 0, N(E_1) = 2^4 97^4;
  * the frequency of the pattern Z = {3} (stated OPEN there), against the referee lemma:
    for a reflection-symmetric configuration (B = c/A, C = c/C) of even degree whose fixed
    points lie in C, the middle level E_{d/2} vanishes identically in Z[zeta_n].
"""
import sys
from collections import Counter
from rt_lib import Cyc, from_roots, pencil_alpha, is_pencil_exps, char0_dependent, factor_small

N, d, p, g = 32, 6, 97, 28
# Refuse extra arguments (silently dropped), a missing census file
# (tracebacked in open()), and malformed or empty census data (a
# short/non-hex line tracebacked; an empty file printed empty
# counts and exited 0 as if the referee check had run).
if len(sys.argv) > 2:
    sys.exit("usage: census_32_6_97.py [RAWFILE]")
path = sys.argv[1] if len(sys.argv) > 1 else '../raw_32_6_97.txt'


def bits(h):
    v = int(h, 16)
    return [i for i in range(N) if v >> i & 1]


classes = []
try:
    with open(path, encoding="utf-8") as f:
        _lines = f.readlines()
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read {path}: {error}")
for line in _lines:
    if line.startswith('#') or not line.strip():
        continue
    _parts = line.split()
    try:
        if any(not x or any(ch not in "0123456789abcdefABCDEF" for ch in x) for x in _parts[:3]):
            raise ValueError
        _masks = tuple(int(x, 16) for x in _parts[:3])
    except ValueError:
        sys.exit(f"{path}: malformed census line: {line.strip()!r}")
    if (len(_parts) < 3
            or any(m < 0 or m.bit_length() > N or m.bit_count() != d
                   for m in _masks)
            or _masks[0] & _masks[1] or _masks[0] & _masks[2]
            or _masks[1] & _masks[2]):
        sys.exit(f"{path}: masks must be three disjoint d-subsets of mu_{N}: {line.strip()!r}")
    classes.append(tuple(bits(x) for x in _parts[:3]))
if not classes:
    sys.exit(f"{path}: no census classes to referee")
print('classes read:', len(classes))

cy = Cyc(N)


def E_levels(A, B, C):
    sA, sB, sC = sum(A) % N, sum(B) % N, sum(C) % N
    eA, eB, eC = cy.elem_sym(A), cy.elem_sym(B), cy.elem_sym(C)
    zA, zB, zC = cy.root(sA), cy.root(sB), cy.root(sC)
    out = []
    for i in range(1, d):
        t1 = cy.mul(cy.sub(zA, zB), cy.sub(eC[i], eB[i]))
        t2 = cy.mul(cy.sub(zC, zB), cy.sub(eA[i], eB[i]))
        out.append(cy.sub(t1, t2))
    return out


def reflection_symmetric(A, B, C):
    """exists c with x -> c - x (exponents) mapping {A,B,C} to itself, swapping two and fixing one."""
    sets = [frozenset(A), frozenset(B), frozenset(C)]
    found = []
    for c in range(N):
        img = [frozenset((c - x) % N for x in S) for S in sets]
        perm = [sets.index(I) if I in sets else None for I in img]
        if None in perm:
            continue
        fixed = [i for i in range(3) if perm[i] == i]
        if len(fixed) == 1:
            fixpts = [x for x in range(N) if (2 * x - c) % N == 0]
            infix = all(x in sets[fixed[0]] for x in fixpts) and len(fixpts) > 0
            found.append((c, fixed[0], len(fixpts), infix))
    return found


stats = Counter()
zpat = Counter()
zpat_sym = Counter()
pairs = []
bad = 0
for (A, B, C) in classes:
    if is_pencil_exps(A, B, C, g, p) is None:
        bad += 1
        continue
    ch0 = char0_dependent(cy, A, B, C)
    T = [k for k in range(1, N, 2)
         if is_pencil_exps([k * x % N for x in A], [k * x % N for x in B], [k * x % N for x in C], g, p) is not None]
    anti = all(set((x + N // 2) % N for x in S) == set(S) for S in (A, B, C))
    PA, PB, PC = (pow(g, sum(S) % N, p) for S in (A, B, C))
    case = 'I' if len({PA, PB, PC}) == 3 else ('II' if PA == PB == PC else 'X')
    sym = reflection_symmetric(A, B, C)
    symfix = any(t[3] for t in sym)
    stats[(ch0, case)] += 1
    if case == 'I' and not ch0:
        E = E_levels(A, B, C)
        Z = tuple(i + 1 for i, e in enumerate(E) if cy.is_zero(e))
        zpat[Z] += 1
        zpat_sym[(Z, bool(sym), symfix)] += 1
        if len(T) > 2 and not anti:
            NE = [cy.norm(e) if not cy.is_zero(e) else 0 for e in E]
            pairs.append((A, B, C, T, Z, [factor_small(x) if x else 0 for x in NE]))
print('non-pencils in file:', bad)
print('(char0, case) counts:', dict(stats))
print('Case-I accidental vanishing patterns Z:', dict(zpat))
print('pattern vs (reflection-symmetric, fixed points inside the fixed fibre):')
for k, v in sorted(zpat_sym.items()):
    print('   ', k, v)
print('accidental non-antipodal classes with |T| > 2:')
for row in pairs:
    print('   ', row)
