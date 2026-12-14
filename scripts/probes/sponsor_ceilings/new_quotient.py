#!/usr/bin/env python3
"""Count subsets on the negative-doubling tree and test the cubic congruence.

See docs/research/proximity-gap/new-quotient.md. Standard library only.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: new_quotient.py")

from collections import Counter, defaultdict
from functools import cache
from itertools import product

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def check(condition):
    if not condition:
        raise ArithmeticError("cubic quotient check failed")


@cache
def count(depth, target, size):
    """Ordered binary tree, depth levels including the root, constant path count."""
    if target < 0 or target > depth or size < 0 or size >= (1 << depth):
        return 0
    if not depth:
        return 1
    return sum(count(depth - 1, target - bit, left)
               * count(depth - 1, target - bit, size - bit - left)
               for bit in (0, 1) for left in range(size + 1 - bit))


def children(node, order):
    first = (-node // 2) % (order // 2)
    return first, first + order // 2


def signature(subset, order):
    """Follow parents from each odd leaf. Compute S by counting replacements."""
    paths = set()
    for leaf in range(1, order, 2):
        j, hits = leaf, 0
        while j:
            hits += j in subset
            j = -2 * j % order
        paths.add(hits)
    if len(paths) != 1:
        return None
    copies = Counter(subset)
    exponent = 0
    for level in reversed(range(1, order.bit_length() - 1)):
        for node in range(1 << level, order, 2 << level):
            exponent += node * copies[node]
            for child in children(node, order):
                copies[child] += copies[node]
    target = paths.pop()
    check(all(copies[j] == target for j in range(1, order, 2)))
    return target, exponent % order


def root(p, order):
    check((p - 1) % order == 0)
    for x in range(2, p):
        z = pow(x, (p - 1) // order, p)
        if pow(z, order // 2, p) == p - 1:
            return z
    raise ArithmeticError("missing root")


def locator(nodes, z, p):
    out = [1]
    for j in nodes:
        r = pow(z, j, p)
        out = [(a - r * b) % p for a, b in zip([0] + out, out + [0])]
    return out


def reduce_cubic(poly, p):
    return tuple(sum(poly[i::3]) % p for i in range(3))


def test_identities(order, p, z):
    for j in range(2, order, 2):
        pair = locator(children(j, order), z, p)
        rhs = [0] + [-pow(z, j, p) * c for c in pair]
        check(reduce_cubic(rhs, p) == reduce_cubic(locator([j], z, p), p))


def test_label(nodes, order, z, p, target, exponent):
    poly = locator(nodes, z, p)
    steps = (order // 2) * target - len(nodes)
    rhs = [(-1) ** steps * pow(z, exponent, p)]
    for _ in range(target):
        # Multiply by Y^(order/2) + 1.
        pad = [0] * (order // 2)
        rhs = [a + b for a, b in zip(pad + rhs, rhs + pad)]
    check(reduce_cubic(poly, p) == reduce_cubic([0] * steps + rhs, p))
    check(poly[0] == pow(z, 2 * exponent, p))
    return poly


def evaluate(poly, x, p):
    result = 0
    for c in reversed(poly):
        result = (result * x + c) % p
    return result


def test_list(polys, p, generator):
    """N=16, n=32, k=8, h=2. Use H=X-1 and the largest computed class."""
    check(len(polys) >= 2)
    ref = polys[0]
    words = set()
    for poly in polys:
        rem = [(a - b) % p for a, b in zip(ref, poly)]
        check(rem.pop() == 0)
        quotient = [0] * 4
        for i in reversed(range(4)):
            quotient[i] = rem.pop()
            rem[i + 1] = (rem[i + 1] + quotient[i]) % p
        check(not any(rem))
        hits = 0
        for j in range(32):
            x = pow(generator, j, p)
            y = x * x % p
            denom = (y**4 - y) % p
            center = ((x - 1) * evaluate(ref, y, p) * pow(denom, -1, p)
                      if denom else 0)
            hits += (center - (x - 1) * evaluate(quotient, y, p)) % p == 0
        check(hits >= 17)
        words.add(tuple(quotient))
    check(len(words) == len(polys))


def exhaustive(p):
    order = 16
    generator = root(p, 32)
    z = generator**2 % p
    test_identities(order, p, z)
    counts = Counter()
    classes = defaultdict(list)
    for bits in product((0, 1), repeat=order - 1):
        nodes = {i for i, b in enumerate(bits, 1) if b}
        sig = signature(nodes, order)
        if sig is None:
            continue
        target, exponent = sig
        counts[target, len(nodes)] += 1
        poly = test_label(nodes, order, z, p, target, exponent)
        if len(nodes) == 8:
            classes[sig].append(poly)
    for u in range(5):
        for t in range(order):
            check(counts[u, t] == count(4, u, t))
    largest = max(classes.values(), key=len)
    test_list(largest, p, generator)
    print(f"F_{p}, N=16: all subsets checked, sample closed list size {len(largest)}")


def witness(order, depth, target, size, node):
    if depth == 0:
        return set()
    for bit in (0, 1):
        for left in range(size + 1 - bit):
            a, b = children(node, order)
            u, right = target - bit, size - bit - left
            if count(depth - 1, u, left) and count(depth - 1, u, right):
                return (({node} if bit else set())
                        | witness(order, depth - 1, u, left, a)
                        | witness(order, depth - 1, u, right, b))
    raise ArithmeticError("no witness")


def production():
    n, k, order = 1 << 30, 1 << 28, 512
    h, t, u = n // order, 132, 3
    check(k // h + 4 == t)
    z = root(BLS, order)
    test_identities(order, BLS, z)
    nodes = witness(order, 9, u, t, order // 2)
    sig = signature(nodes, order)
    check(len(nodes) == t and sig[0] == u)
    test_label(nodes, order, z, BLS, *sig)
    population = count(9, u, t)
    check(population == 780065740149614783437684101026995903093214576)
    guaranteed = (population + order - 1) // order
    check(guaranteed > (1 << 140))
    failure = n - (t * h + h - 1)
    check(failure == 794820609)
    print(f"N={order} size={t} path={u} population={population}")
    print(f"guaranteed list >= {guaranteed}, first failure <= {failure}")


if __name__ == "__main__":
    exhaustive(97)   # three cubic roots of unity
    exhaustive(257)  # only one cubic root of unity
    production()
