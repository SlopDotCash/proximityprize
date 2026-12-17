#!/usr/bin/env python3
"""Two-step lifted path counts. All acceptance inequalities use integers or rationals."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, isqrt

from probe_list_exchange_cycles import shadow_tables
from probe_list_product_samples import B, U33, johnson, require
from probe_list_ratio_samples import grid_moment, upper_root
from probe_list_uniform_anchor import SCALE, cosine, log_interval

M = 1 << 30
W = 10**6
DEBTS = [Q(0), Q(44, 100), Q(44, 100), Q(18, 100), Q(13, 1000)] + [Q(0)]*12
C = Q(14000*comb(254, 2)*comb(254, 34), B)
SAMPLES = [(32, 18, 31), (31, 24, 10), (30, 28, 8)]


def separate():
    # Tangent in the squared argument at x = 4.55.
    t = Q(455, 100)
    e = sum(t**j/factorial(j) for j in range(31))
    hi = e + t**31/factorial(31)/(1-t/32)
    low_k = (e-1)/(e+1)/(4*t)
    high_k = (hi-1)/(hi+1)/(4*t)
    k, h, a = Q(539, 10000), Q(19, 20), Q(1172, 1000)
    require(high_k <= k and t/2+1/e-low_k*t*t < a)
    require(1/(4*h) <= Q(49, 10)*k and a+h/4+25*k < Q(276, 100))


def gram():
    # Error < 1 per logarithm in units of 2^-30.
    vals = [0]
    for i in range(1, 129):
        lo, hi = cosine(2*i)
        low = M*log_interval(Q(2*SCALE-hi, SCALE))[0]/2
        high = M*log_interval(Q(2*SCALE-lo, SCALE))[1]/2
        x = (low+high+1)//2
        require(x-1 <= low <= high <= x+1 and abs(x) < 4*M)
        vals.append(x)
    vals += vals[-2:0:-1]
    logged = [[vals[i*j % 256] for j in range(1, 128, 2)] for i in range(129)]
    matrix = [[sum(a*b for a, b in zip(x, y)) for y in logged] for x in logged]
    return matrix, list(map(sum, logged))


def weights(mirrors=False):
    g, s = gram()
    den = 10*64**2*M**2

    def low(i, j, k, l):
        # Four logs, each divided by M. Each sum has absolute value <= 16.
        # Each squared quantity has error <= 128/M.
        u = g[i][i]+g[j][j]+g[k][k]+g[l][l]+2*(g[i][j]+g[k][l]-g[i][k]-g[i][l]
                                                  -g[j][k]-g[j][l])
        v = (s[i]+s[j]-s[k]-s[l])**2
        cost = 10*64*u + 49*v + 760*(den//M)
        return isqrt(max(0, W*W*(25*den-4*cost)//(25*den)))

    def idx(i):
        return min(i % 256, -i % 256)

    for d in (1, 2, 4, 8, 16, 32, 64, 128):
        pairs = []
        eligible = []
        c = Q(11, 25)
        beta0 = Q(373, 1000)
        for r, t in combinations([x for x in range(1, 256) if x != d], 2):
            if (r+t-d) % 256 == 0:
                continue
            i, j, k, l = idx(r), idx(r-d), idx(t), idx(t-d)
            u, v = low(i, j, k, l), low(i, k, j, l)
            w = u+v
            if mirrors and 128 not in (i, j, k, l):
                # Far more than the maximum two fees, hence never a deficit.
                if Q(2*u+4*v, 4*W) >= 1:
                    require(2*c*(1-Q(1, 26)) >= 2*beta0)
                else:
                    eligible.append((Q(u, W), Q(v, W), r, t))
            if w < W:  # Ignore average weights already at least 1/2.
                pairs.append(((2*c if mirrors else 1)*Q(w, 2*W), r, t))
        pairs.sort()
        costs = []
        for u in (2, 3, 4, 5):
            beta = min(beta0 if mirrors else Q(43, 100), Q(1, u))
            correction = c/24 if mirrors else Q(1, 48)
            # Pay a nonnegative price per site of an extension matching.
            # The search order has no bearing on the final test below.
            cap = [Q(0)]*256
            for w, r, t in pairs:
                gap = beta+correction-w-cap[r]-cap[t]
                if gap <= 0:
                    continue
                if r in (128, (d+128) % 256):
                    cap[r] += gap
                elif t in (128, (d+128) % 256):
                    cap[t] += gap
                else:
                    cap[r] += gap/2
                    cap[t] += gap/2
            require(all(w+cap[r]+cap[t] >= beta+correction for w, r, t in pairs))
            require(sum(cap) <= (MDEBTS if mirrors else DEBTS)[u] and min(cap) >= 0)
            costs.append(1+(sum(cap)*10**6)//1)
        print("spacing", d, "debts below millionths", costs)
        if mirrors:
            mirror_loss(eligible, c, beta0, d)


MDEBTS = [Q(0), Q(322, 1000), Q(322, 1000), Q(238, 1000), Q(71, 1000)] + [Q(0)]*12


def paired_shadow():
    # Four deletions per pair of fully present antipodal orbits.
    rows = []
    for i in range(17):
        for j in range(i+1):
            n = comb(64, j)*comb(64, i-j)*comb(128-i, 32-2*i)*2**(32-2*i)
            w = 4*(Q(33, 10)*comb(i, 2)-2*j*(i-j))
            rows.append((w, n))
    require(sum(n for w, n in rows) == comb(256, 32))
    needed = 33*B
    total = 0
    for w, n in sorted(rows, reverse=True):
        total += w*min(n, needed)
        needed -= min(n, needed)
    require(needed == 0 and total < 81*29*B)
    print("paired shadow cost < 81")
    anti = 4 + Q(comb(127, 4)*comb(246, 24), 5*25*B)
    require(anti*Q(57, 10) < 27)


def mirror_loss(eligible, c, beta0, d):
    # At the special end of the exchange, charge the difference between
    # the original combined weight allowance and the cost after removing a copy.
    worst = 0
    offset = {1: 98, 2: 138, 4: 139, 8: 165, 16: 146, 32: 126, 64: 118, 128: 340}
    for t in range(1, 17):
        beta = min(beta0, Q(1, t))
        slope = max(0, Q(offset[d], 1000)+beta-beta0)
        gaps = []
        for x, y, r, s in eligible:
            old = c*(x+y-Q(1, 24))
            new = 2*c*(x/2+y-Q(1, 26))
            g = min(beta, old)+min(beta0, old)-new
            if g > slope:
                gaps.append((g-slope, r, s))
        cap = [Q(0)]*256
        for g, r, s in sorted(gaps, reverse=True):
            extra = max(Q(0), g-cap[r]-cap[s])/2
            cap[r] += extra
            cap[s] += extra
        require(all(cap[r]+cap[s] >= g for g, r, s in gaps))

        def charge(v):
            return min(Q(49, m)+(m-1)*v for m in range(1, 112))

        worst = max(worst, charge(beta)-charge(beta-slope)+sum(cap))
    print("mirror loss below millionths", 1+worst*10**6//1)
    require(worst <= (Q(13, 10) if d == 1 else Q(57, 10) if d == 128 else Q(33, 10)))


def shadow(mirrors=False):
    n, freq, pairs = shadow_tables()
    c2 = Q(49) if mirrors else Q(36, 5)**2
    g = [Q(0)]
    for t in range(1, 17):
        beta = min(Q(373, 1000) if mirrors else Q(43, 100), Q(1, t))
        h = min(c2/j+(j-1)*beta for j in range(1, 112))-(MDEBTS if mirrors else DEBTS)[t]
        g.append((33*t*h-2*t*g[-1])/(33-2*t))
    mu = sum(g[i]*x for i, x in enumerate(freq))/n
    var = sum(g[t]*g[s]*x for (t, s), x in pairs.items())/n-mu*mu
    loss = upper_root(var*(Q(n, 33*B)-1))
    require(Q(comb(254, 31), B) < Q(41504, 1000))
    target = 1779 if mirrors else 1888
    require(mu-loss-c2*Q(41504, 1000) > target)
    print("shadow lower bound >", target)


def tails():
    first = second = 0
    for m in range(59, 92):
        f = min(Q(johnson(254-j, m-j, 33-j)*comb(254, j)*comb(m, 34),
                  comb(m, j)*comb(254, 34))
                for j in range(34) if (m-j)**2 > (254-j)*(33-j))
        b = Q((comb(m-33, 2)-(300 if m <= 66 else 0))*34, m-33)
        first += f*b
        second += f*b*b
    main = Q(comb(254, 34), 256*B)*(first+upper_root(second*grid_moment()))
    rest = Q(181*comb(143, 32)*comb(110, 2), 33*B)
    large = Q(U33*2**22*comb(221, 2), B)
    require(main+rest+large < 66)
    print("omitted pairs < 66")
    # Charge all support sizes at once by conditioning on j-subsets.
    dual = [(30, 29, 263), (29, 33, 126), (28, 35, 30),
            (27, 39, 4), (26, 41, 19), (21, 51, 1)]

    def term(m, j, r):
        a, n, u = m-j, 254-j, 33-j
        q = Q(max(0, 2*r*a-r*r-n*u), n*(a-u))
        return q*Q(comb(m, j)*comb(254, 34), comb(254, j)*comb(m, 34))

    for m in range(59, 92):
        b = Q((comb(m-33, 2)-(300 if m <= 66 else 0))*34, m-33)
        require(b <= 986 and b <= sum(w*term(m, j, r) for j, r, w in dual)/1000)
    first = Q(sum(w for _, _, w in dual), 1000)
    require(first == Q(443, 1000))
    joint = Q(comb(254, 34), 256*B)*(first+upper_root(first*986*grid_moment()))
    require(joint+rest+large < 28)
    print("joint bound for omitted pairs < 28")


def level(t, j, r):
    n, a, u, m = 254-j, 33+t-j, 33-j, 33+t
    charge = Q(max(0, 2*r*a-r*r-n*u), n*(a-u))
    relative = Q(comb(m, j)*comb(254, 34), comb(254, j)*comb(m, 34))
    return charge*relative*Q(331, 500)**(34-j)*Q(t*comb(34, min(t, 17)), 34)


def envelope(mirrors=False):
    samples = [(32, 18, 47), (31, 24, 12), (30, 28, 13)] if mirrors else SAMPLES
    require((Q(331, 500)*2)**34 <= 14000)
    for j, r, _ in samples:
        require(all(level(t, j, r) >= level(25, j, r) for t in range(26, 34)))
    coef = {t: sum(b*level(t, j, r) for j, r, b in samples)/(C*t) for t in range(1, 26)}

    def test(i, j, x):
        y = 221-x
        v = x/i+y/j
        n = x*(i-1)/2+y*(j-1)/2
        cost = sum(z*coef[t]*max(0, n-110-comb(t, 2)) for t, z in ((i, x), (j, y)))
        return n+(Q(22, 25) if mirrors else 1)*(Q(13, 4)*v+v*(v-1)/52)-cost

    top = 0
    for i, j in combinations_with_replacement(range(1, 26), 2):
        cuts = {Q(0), Q(221)}
        if i < j:
            for k in (i, j):
                x = Q(221*(j-1)-220-2*comb(k, 2), j-i)
                if 0 < x < 221:
                    cuts.add(x)
        cuts = sorted(cuts)
        for a, b in zip(cuts, cuts[1:]):
            f, g, h = (test(i, j, x) for x in (a, (a+b)/2, b))
            # f + l*t + q*t^2 along the segment, 0 <= t <= 1.
            q = 2*(h+f-2*g)
            l = h-f-q
            top = max(top, f, h)
            if q < 0 and 0 < -l/(2*q) < 1:
                top = max(top, f-l*l/(4*q))
    print("two-size maximum <", top//1+1)
    require(top+sum(b for _, _, b in samples) < (1623 if mirrors else 1755))
    require(1888-1755-66 == 67)


if __name__ == "__main__":
    separate()
    envelope()
    tails()
    weights()
    shadow()
    envelope(True)
    paired_shadow()
    weights(True)
    shadow(True)
    require(1779-1623-28-81-27 > 22*Q(22, 25))
