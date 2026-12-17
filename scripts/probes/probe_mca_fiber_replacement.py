"""Replay two repairs on the 64-site BLS grid and test genuineness directly."""
from math import prod

from probe_mca_fiber_defects import rank
from probe_padded_deep_mca import BLS as P, check

ROOT = pow(7, (P-1)//64, P)
G = [pow(ROOT, j, P) for j in range(64)]


def interpolate(values, x):
    if x in values:
        return values[x]
    return sum(v * prod((x-z) * pow(y-z, -1, P) % P for z in values if z != y)
               for y, v in values.items()) % P


def multiplier(source, fresh, protected, target):
    values = {x: 0 for x in set(source) - set(fresh) | set(protected)}
    values.update(target)
    check(len(values) == len(source), "number of prescribed values")
    return {x: interpolate(values, x) for x in G}


def line(f, pair):
    i, j = pair
    slope = (f[j]-f[i])*pow(j-i, -1, P) % P
    return (f[i]-i*slope) % P, slope


def test(f, rows, d, discard):
    labels = range(len(f(G[0])))
    result = []
    for i in labels:
        mask = {x for x in G if (rows[x][0]+i*rows[x][1]-f(x)[i]) % P == 0}
        check(rank([[pow(x, j, P) for j in range(d)] + [rows[x][1]]
                    for x in mask-discard]) == d+1, "not genuine after excluding fresh sites")
        check(rank([[pow(x, j, P) for j in range(d)] + [f(x)[i]]
                    for x in G]) == d, "message degree")
        result.append(mask)
    return result


def one_source():
    d = 8
    blocks = [G[i::8] for i in range(8)]
    source = blocks[0]
    a = source[0]
    u = blocks[-1][:2]
    fresh = source[1:3]
    m = (0, 0, 0, 1, 4, 9)
    pairs = [(0, 1), (0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3), (3, 4)]
    lines = {x: line(m, pair) for block, pair in zip(blocks, pairs) for x in block}
    h = {x: prod(x-t for t in source if t != a) % P for x in G}
    r = multiplier(source, fresh, set(), {x: -h[x] % P for x in u})

    def run(kernel, discard):
        rows = {x: [v*kernel[x] % P for v in lines[x]] for x in G}
        return test(lambda x: [t*kernel[x] % P for t in m], rows, d, discard)

    old = run(h, set())
    new = run({x: (h[x]+r[x]) % P for x in G}, set(fresh))
    gains = sum(len(n-o) for o, n in zip(old, new))
    losses = sum(len(o-n) for o, n in zip(old, new))
    check(gains == 8 and losses <= 6, "strict gain")
    print(f"One source gained {gains} hits and lost {losses}, with all six labels genuine.")


def protected():
    d = 16
    blocks = [G[i::4] for i in range(4)]
    a, b, c, z = [block[0] for block in blocks]
    u = blocks[3][1:3]
    fresh = [block[1:4] for block in blocks[:3]]
    kernels = []
    repairs = []
    for block, sites in zip(blocks[:3], fresh):
        h = {x: prod(x-t for t in block[1:]) % P for x in G}
        h = {x: h[x]*pow(h[z], -1, P) % P for x in G}
        kernels.append(h)
        repairs.append(multiplier(block, sites, {z}, {x: -h[x] % P for x in u}))

    def run(terms, discard):
        def f(x):
            ha, hb, hc = (h[x] for h in terms)
            return (0, 0, hc, 3*(hc-ha)*pow(2, -1, P) % P, 3*(hc-hb) % P)

        # Use the two permanent beneficiaries to specify each received pair.
        pairs = [(2, 3), (2, 4), (0, 1), (3, 4)]
        rows = {x: line(f(x), pair) for block, pair in zip(blocks, pairs) for x in block}
        return test(f, rows, d, discard)

    old = run(kernels, set())
    removed = set().union(*fresh)
    new = run([{x: (h[x]+r[x]) % P for x in G} for h, r in zip(kernels, repairs)], removed)
    check([i for i, s in enumerate(old) if z in s] == [0, 1, 3, 4], "protected point")
    for o, n in zip(old, new):
        check((o-removed) | set(u) <= n, "retained hits and requested gains")
        check(o & {z} == n & {z}, "extra incidence pattern")
    print("Three sources made two sites common, preserving the extra hits and all five labels.")


def main():
    check(len(set(G)) == 64, "grid")
    one_source()
    protected()
    d = 2**22
    check(133*d - 120051 - 49*(80000+2450) == 132*d + 34203, "score")
    check(80000*123*100000 > 82450*256*49*951, "concentration")


if __name__ == "__main__":
    main()
