# Three-derivative list bounds from the triangular chart

The Lean theorem at length $n=2^{30}$ covers every prime
$p\ge P_{\rm BLS}$, every injection of the evaluation sites into the
prime field, and every interleaving width. The list limit is
$\lfloor p/2^{128}\rfloor$, simultaneously for all centres, at the
closed error radius $1-A/n$.

The theorem [certified_production](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThreeList.lean)
bounds the global interleaved list size. It combines the [rank theorem](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThreeRank.lean)
with the [four arithmetic certificates](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThreeBls.lean).
The table quotes integer counts. The lower bound on the first failure is
one larger than the number of safe errors.

| Rate | Agreements $A$ | Safe errors | First failure at least | Gain over LastJetBls |
|---|---:|---:|---:|---:|
| 1/2 | 728,889,044 | 344,852,780 | 344,852,781 | 360,210 |
| 1/4 | 482,487,959 | 591,253,865 | 591,253,866 | 588,452 |
| 1/8 | 319,778,258 | 753,963,566 | 753,963,567 | 522,075 |
| 1/16 | 213,015,647 | 860,726,177 | 860,726,178 | 717,817 |

## Why order three suffices for this improvement

Use the [triangular contact bound](triangular-rank.md) with fourth
exponent capped at zero. In the normalized coordinates of the
order-three interpolation map, put
$$
 Z_3=-E,\qquad Z_2=Y_3-TZ_3,\quad Z_1=Y_2-TZ_2,\quad Z_0=Y_1-TZ_1.
$$
Then $T Z_0=TY_1-T^2Y_2+T^3Y_3+T^4E$ and the three other slots give
exactly $Y_1,Y_2,Y_3$. The unused $Z_4$ may be set to zero. The
underlying differential equation therefore has order at most three.
The established tiered list bound applies at this order.

Write $i,j,a$ for the positive jet exponents, $b$ for the slot-zero
exponent and $z=W-i-2j-3a$. Set
$$
 D_*=\min(3z,z+i+j,\lfloor(6z+3i)/4\rfloor).
$$
The gain $d=\min(3b,D_*)$ is feasible. With zero last cap, the slot
requirements simplify to $u=\lceil d/3\rceil$ and
$v=\max(0,\lceil(d-i-u)/2\rceil)$. Now $u\le b$, $u\le z$,
$d\le z+i+j$, and $d+u\le2z+i$ imply all the allocation inequalities.
The multiplicity-$m$ cost of the column is at most
$(m-b-\min(3b,D_*))_+$.

For $N=(V+1-i-j-a)_+$ take $p=\min(N,\lceil D_*/3\rceil)$.
The sum over $0\le b<N$ is the sum of two decreasing arithmetic
progressions truncated at zero. The first has length $p$, initial
value $m$ and decrement four. The second has length $N-p$, initial
value $(m-D_*-p)_+$ and decrement one. Computing only the three
positive jet loops makes this count small enough for [kernel evaluation](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThree.lean).

## Parameters and independent arithmetic

| Rate | $(m,W,V,c_3)$ | Local rank bound | Source count | Surplus over $n$ times rank |
|---|---|---:|---:|---:|
| 1/2 | (104,59,140,19) | 22,397,581 | 24,049,219,478,530,420 | 2,402,676 |
| 1/4 | (99,79,176,26) | 39,706,784 | 42,634,834,881,060,429 | 203,726,413 |
| 1/8 | (96,94,226,31) | 56,060,180 | 60,194,160,270,769,308 | 343,800,988 |
| 1/16 | (92,107,290,35) | 69,723,212 | 74,864,729,503,612,089 | 675,593,401 |

Here $c_3=\lfloor W/3\rfloor$ throughout. The [independent Python replay](../../../scripts/probes/probe_triangular_three.py)
checks these counts and the tiered charges using integer arithmetic and
rational numbers. This calculation provides no upper bound on the
first failure. The stronger written order-four estimates and the exact
thresholds remain separate questions.

## Larger-prime profiles

For $p\ge 2^{255}$ use the larger integer list allowance $2^{127}$.
The theorem [upper_production](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThreeUpper.lean)
uses the [upper-range arithmetic certificates](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThreeLarge.lean). Gains are measured against LastJetUpper.

| Rate | $(m,W,V,c_3)$ | Agreements $A$ | Safe errors | First failure at least | Gain |
|---|---|---:|---:|---:|---:|
| 1/2 | (106,61,143,20) | 728,822,731 | 344,919,093 | 344,919,094 | 375,241 |
| 1/4 | (101,80,180,26) | 482,395,868 | 591,345,956 | 591,345,957 | 591,759 |
| 1/8 | (98,95,231,31) | 319,710,131 | 754,031,693 | 754,031,694 | 525,565 |
| 1/16 | (94,110,295,36) | 212,956,960 | 860,784,864 | 860,784,865 | 722,355 |

## The operational interval

[TriangularListBracket.bracket](../../../ArkLib/Research/ProximityGap/Frontier/TriangularListBracket.lean)
places the first failure returned by `RankReview.listAnswer` in a closed
integer interval. For a prime $P_{\rm BLS}\le p<2^{256}$, a smooth grid of
length $2^{30}$, a positive width and tolerance $2^{-128}$, take the
applicable lower bound above. In rate order the upper bounds are
**524,288,000**, **794,820,609**, **931,135,489** and **1,002,438,657**.
The first improves to **524,287,991** when $p<2^{255}$.
The upper bounds use existing failure constructions on that same grid.
The result leaves open the location of the first failure within the interval.
