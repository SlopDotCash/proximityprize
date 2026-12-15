#!/usr/bin/env python3
"""Field check of the flat depth-2 family at level 256 (rate 1/2) in F_p, p = 12289.

Blocks c in {1,3,...,31} (lower) and {8, 24} (upper); 14 exponents per block:
  P: 4c, 256-4c   C1: 2c, 256-2c   C2: 128-2c, 128+2c
  G11: c, 256-c   G12: 128-c, 128+c   G21: 64-c, 192+c   G22: 64+c, 192-c
A block state chooses multiplicities with x_P + x_C + x_G = 3 on every path and an orientation
for every node of multiplicity 1.  The member also contains 192.  Checks, on random members:
  (1) L_T(1) * omega^(-sum j) is the same for all members  (anchor 1, every label r);
  (2) L_T(-1) * omega^(-sum j) depends only on (d-vector, parity sigma), where sigma counts the
      chosen exponents j >= 128 and the d-vector lists, for each sibling block pair (c, 32-c),
      the two internal differences x_C1 - x_C2 and the root difference x_P - x_P'.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import random
p = 12289
# primitive 512th root of unity
g = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) != 1 and pow(a, (p - 1) // 3, p) != 1)
omega = pow(g, (p - 1) // 512, p)
assert pow(omega, 256, p) == p - 1
zeta = omega * omega % p

def blockexps(c):
    return {'P': (4*c, 256-4*c), 'C1': (2*c, 256-2*c), 'C2': (128-2*c, 128+2*c),
            'G11': (c, 256-c), 'G12': (128-c, 128+c), 'G21': (64-c, 192+c), 'G22': (64+c, 192-c)}

lower = list(range(1, 32, 2))
upper = [8, 24]
blocks = lower + upper
allexp = set()
for c in blocks:
    for v in blockexps(c).values():
        for e in v:
            assert e not in allexp and e not in (0, 64, 128, 192)
            allexp.add(e)
assert len(allexp) == 252

def random_state(c):
    while True:
        xP = random.randrange(3)
        xC1 = random.randrange(3); xC2 = random.randrange(3)
        g1 = 3 - xP - xC1; g2 = 3 - xP - xC2
        if 0 <= g1 <= 2 and 0 <= g2 <= 2:
            break
    mult = {'P': xP, 'C1': xC1, 'C2': xC2, 'G11': g1, 'G12': g1, 'G21': g2, 'G22': g2}
    chosen = []
    for node, x in mult.items():
        a, b = blockexps(c)[node]
        if x == 2:
            chosen += [a, b]
        elif x == 1:
            chosen.append(random.choice((a, b)))
    return chosen, xP, xC1 - xC2

def member():
    T = [192]
    info = {}
    for c in blocks:
        ch, xP, d = random_state(c)
        T += ch
        info[c] = (xP, d)
    return T, info

def dvec(info):
    out = []
    for c in sorted(blocks):
        if c > 32 - c:
            continue
        c2 = 32 - c
        out.append((info[c][1], info[c2][1], info[c][0] - info[c2][0]))
    return tuple(out)

def L(T, y):
    v = 1
    for j in T:
        v = v * (y - pow(zeta, j, p)) % p
    return v

random.seed(1)
base1 = None
seen = {}
for trial in range(4000):
    T, info = member()
    s = sum(T)
    inv = pow(omega, (-s) % 512, p)
    v1 = L(T, 1) * inv % p * pow(1, 1, p) % p
    # normalise the size: (-iota)^|T| depends on |T| (not fixed in this random sampler)
    t = len(T)
    iota = pow(omega, 128, p)
    v1 = v1 * pow((-iota) % p, (-t) % 4, p) % p
    if base1 is None:
        base1 = v1
    assert v1 == base1, "anchor 1 value not constant"
    sigma = sum(1 for j in T if j >= 128) % 2
    v2 = L(T, p - 1) * inv % p
    v2 = v2 * pow(p - 1, t % 2, p) % p  # (-1)^|T|
    key = (dvec(info), sigma)
    if key in seen:
        assert seen[key] == v2, "anchor -1 value not determined by (d, sigma)"
    seen[key] = v2
print("checked 4000 random members; distinct (d,sigma) keys seen:", len(seen))

# Second check: members sharing the d-vector.  Choose per block pair a triple (d1, d2, delta)
# from a small set and sample block states consistent with it.
def states_with(d, xP):
    out = []
    for xC1 in range(3):
        xC2 = xC1 - d
        if not 0 <= xC2 <= 2:
            continue
        g1 = 3 - xP - xC1; g2 = 3 - xP - xC2
        if 0 <= g1 <= 2 and 0 <= g2 <= 2:
            out.append((xC1, xC2))
    return out

def build(c, xP, xC1, xC2):
    g1 = 3 - xP - xC1; g2 = 3 - xP - xC2
    mult = {'P': xP, 'C1': xC1, 'C2': xC2, 'G11': g1, 'G12': g1, 'G21': g2, 'G22': g2}
    chosen = []
    for node, x in mult.items():
        a, b = blockexps(c)[node]
        if x == 2:
            chosen += [a, b]
        elif x == 1:
            chosen.append(random.choice((a, b)))
    return chosen

pairs = [(c, 32 - c) for c in sorted(blocks) if c < 32 - c]
random.seed(7)
checks = 0
for target in range(60):
    # random target d-vector realisable
    spec = []
    for (c, c2) in pairs:
        while True:
            xP = random.randrange(3); xP2 = random.randrange(3)
            d1 = random.choice((-1, 0, 1)); d2 = random.choice((-1, 0, 1))
            if states_with(d1, xP) and states_with(d2, xP2):
                break
        spec.append((xP - xP2, d1, d2))
    key_vals = {}
    for rep in range(40):
        T = [192]
        for (c, c2), (delta, d1, d2) in zip(pairs, spec):
            # choose xP, xP2 with the required difference
            opts = [(a, a - delta) for a in range(3) if 0 <= a - delta <= 2
                    and states_with(d1, a) and states_with(d2, a - delta)]
            xP, xP2 = random.choice(opts)
            xC1, xC2 = random.choice(states_with(d1, xP))
            y1, y2 = random.choice(states_with(d2, xP2))
            T += build(c, xP, xC1, xC2) + build(c2, xP2, y1, y2)
        s = sum(T); t = len(T)
        inv = pow(omega, (-s) % 512, p)
        sigma = sum(1 for j in T if j >= 128) % 2
        v2 = L(T, p - 1) * inv % p * pow(p - 1, t % 2, p) % p
        if sigma in key_vals:
            assert key_vals[sigma] == v2, "anchor -1 depends on more than (d, sigma)"
            checks += 1
        key_vals[sigma] = v2
print("same-(d,sigma) comparisons passed:", checks)
