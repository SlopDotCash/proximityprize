# Repeated four-site lines and the five-agreement bound on 32 sites

Let the evaluation domain be any smooth 32-site multiplicative coset in a
finite field of size `q > 1,271,288`, and take dimension two and any positive
finite interleaving width. For

    672 <= B = floor(q / 2^128) <= 1127,

the **last safe MCA integer error count is 27 and the first failure is
28**. The good real radii are exactly `[0,7/8)`. On these same codes,
**list decoding is safe through 30 errors and first fails at 31**, with
good real radii `[0,31/32)`.

The new budgets are **672 through 806**, 135 integers. The current
[shared-circuit table](shared-circuit-price.md) began this interval at
807. Together with the [three-core result](affine-plane-defect.md), this gives 356 new budgets with both operational thresholds explicit.

| Budget interval | Last good MCA count | First bad MCA count | First bad list count |
|---|---:|---:|---:|
| 672 through 1127 | 27 | 28 | 31 |
| 1413 through 4959 | 28 | 29 | 31 |

The five-agreement upper bound is **705** on every injective 32-site
domain and **672** in characteristic different from three. The latter
condition is automatic for smooth domains in this budget range.
Smoothness is used for the four-agreement lower witness. The field-size condition is automatic at the displayed positive
budgets. Lean checks the global summation from the local prices.
The geometry and construction are written proofs with an exact verifier. The seven-agreement cutoff remains open.

## Five-rich planes and full four-site cores

As in the companion proof, represent a scalar received pair by
`P_x=(x,u(x),v(x))`. Each bad scalar gives a noncollinear plane whose full
hit set contains at least five sites. Distinct planes share no noncollinear
triple. Let `M` count selected planes, and `T` count all noncollinear triples.

Let `L` count **full four-site lines**. They use disjoint sets of six pairs,
so `0<=L<=82`. Each accounts for four collinear triples, whence

    T <= 4960 - 4L.                                      (1)

Call a selected plane exceptional when its full hit set has exactly five
sites, four on one line. It contains six noncollinear triples and its full
four-site line is unique. Let `R` count these planes. Every other selected
plane contains at least eight noncollinear triples. On five sites with no
four-site line, there are at most two collinear triples: three different
three-site lines would have union at least six. Thus at least `10-2=8`
triples remain. At six or more sites, the general noncollinear-triple density
bound gives at least `binomial(5,2)=10`.

Fix a full four-site line `K`. Its 28 outside points partition by the planes
they span with `K`. An exceptional plane consumes just one outside point.
Each other full four-site line meeting `K` at a received site uses three
outside points in one such plane. At a fixed one of the four core points,
these triples are disjoint. A plane with `s` outside points therefore
contains at most `4s/3` such neighboring lines. If `r_K` counts selected
exceptional planes and `d_K` counts neighboring four-site lines, then

    4 r_K + 3 d_K <= 112.

Let `E` be the edge count of the intersection graph on the `L` full
four-site lines, using intersections at received sites. Summation yields

    2 R + 3 E <= 56 L.                                   (2)

This is again a count of directions modulo the chosen core. Full planes
with several outside points consume these directions even if no bad scalar
selected that plane. Actual intersections at different core anchors are
all included, and intersections outside the received set can be ignored.

## A sharp local surplus charge

For each geometric plane let `E_P` count intersecting pairs of full four-site
lines in it, and `T_P` its noncollinear triples. If `E_P>0`, the plane has
at least seven hits. Every plane with at least seven hits satisfies

    39 (T_P - 8) >= 113 E_P.                             (3)

Here is the complete proof, with only a small integer calculation.
Two four-site lines intersecting at an anchor give nine noncollinear triples
using that anchor, one other point from each line. Each noncollinear triple
is counted at most once at each of its three vertices. Thus `T_P>=3E_P`,
which proves (3) when `E_P>=78`. When `E_P<=77` and there are `x>=24`
hits, the density bound `T_P>=binomial(x-1,2)` proves (3).

It remains to check `7<=x<=23`. If the maximum full line size is four,
put `m=floor((x-1)/3)` and let `l` count the four-site lines. Then

    l <= floor(x*m/4),
    E_P <= min(binomial(l,2), 2*l*(m-1)),
    T_P >= binomial(x,3) - floor(binomial(x,2)/3) - 2*l.

The first two inequalities count point degrees. For the last one, the
four-site lines consume `6l` pairs and `4l` triples. The remaining full
three-site lines use disjoint triples of the unused pairs, so their number
is at most `floor((binomial(x,2)-6l)/3)`. At `x=7,8` also use `l<=2`:
three distinct four-site lines have union at least `12-3=9`.
The right sides are weakest at the largest permitted `l`. The checker
verifies (3) for all **17** resulting states. If the maximum line size is
at most three, then `E_P=0` and the density bound suffices.

For a largest full line of size `D>=5`, put `r=x-D` and
`D'=min(D,r+1)`. Every other line uses at most one point on it. As in
the companion proof, disjointness of the outside pairs gives

    T_P >= binomial(x,3) - binomial(D,3)
           - floor(D' * binomial(r,2)/3).

At an on-line point a full four-site line uses three outside points,
so its degree is at most `floor(r/3)`. At an outside point such a line
uses at least two other outside points, so its degree is at most
`min(floor((x-1)/3),floor((r-1)/2))`. Therefore

    E_P <= D binomial(floor(r/3),2)
           + r binomial(min(floor((x-1)/3),floor((r-1)/2)),2).

The certificate checks (3) for all **170** pairs
`7<=x<=23, 5<=D<x`. These bounds deliberately retain unrealizable degree
patterns, and cover every large and mixed core. The proof uses no
characteristic assumption.

The coefficient `113/39` is sharp for this local statement. The projective
plane over `F_3` has thirteen points and thirteen four-site lines, giving
`T_P=234`, `E_P=78`, and equality in (3). The checker reconstructs it directly.
This local equality does not assert equality for the 32-site bound below.

## The five-agreement upper endpoint

Every edge belongs to a unique geometric plane with at least seven hits.
Combining its surplus charge with the exceptional-plane count yields

    8 M <= T + 2R - 113E/39.                             (4)

Unselected planes are also legitimate: their triples dominate `113E_P/39`
by the stronger `T_P>=3E_P` inequality. Five- and six-hit nonexceptional
planes have at least eight triples and no intersecting pair of four-cores.

Let `a_x` count four-site lines through site `x`. Then `sum a_x=4L` and
`E=sum binomial(a_x,2)`. For `4L=32a+b`, `0<=b<32`, balanced degrees give

    E >= E_min(L) = (32-b) binomial(a,2) + b binomial(a+1,2).

Equations (1), (2), and (4) give the exact integer certificate

    M <= floor((39*(4960-4L+2*floor((56L-3E_min(L))/2))
                -113E_min(L))/312).

Over all **83** possibilities `0<=L<=82`, its maximum is **705**, attained
in this permissive arithmetic optimization only at `L=24`, `E_min=96`.
Thus every scalar pair has at most 705 bad labels at five agreements.
The projection argument in the companion note transfers this to every
positive width when `q>4960`, which is automatic in the claimed interval.

## Charging the lines past the first at a site

There is a stronger count in characteristic different from three.
It prices a plane by the number of repeated incidences of four-site
lines, taking into account the actual number of exterior points they use.
Count **all** noncollinear planes with at least five hits for this argument.

For a plane with $x$ sites, let $l$ be its number of full four-site lines
and $w$ the size of their union. Let $d_{P,i}$ be the number through site $i$
in this plane, and $d_i$ the corresponding global count. Put

$$
H_P=4l-w=\sum_i(d_{P,i}-1)_+.
$$

For each site with $d_i>0$, fix one line through it. Each of the other
$d_i-1$ lines through that site lies with the fixed line in one plane.
That plane has at least seven hits. In each such plane there are
$d_{P,i}-1$ alternatives to the fixed line. Hence

$$
\sum_P H_P \ \ge\ \sum_i(d_i-1)_+ \ \ge\ 4L-32.                 \tag{5}
$$

Let $c_P=l(x-4)$ for $x\ge6$ and zero otherwise. Let $r_P$ indicate
an exceptional plane. Partitioning the 28 exterior sites of each
four-site line by the plane through the line and the site gives

$$
\sum_P (c_P+r_P)=28L.
$$

The local inequality we need is

$$
8 + 13 H_P \le T_P + 2r_P + 2 c_P.                         \tag{6}
$$

When $H_P=0$, this is immediate from the five- and six-site counts
above and the general density bound. Otherwise $x\ge7$, $l\ge2$,
$7\le w\le\min(x,4l)$, and the largest full line has size $D\ge4$.
Use exactly the lower bounds on $T_P$ from (3). For $D=4$ take
$l\le\lfloor x\lfloor(x-1)/3\rfloor/4\rfloor$. For $D>4$ the
same on-line and off-line degree bounds as above give

$$
4l\le D\lfloor r/3\rfloor+r\min(\lfloor(x-1)/3\rfloor,\lfloor(r-1)/2\rfloor),
\qquad r=x-D.
$$

On the $w$ covered sites, $4l\le w\lfloor(w-1)/3\rfloor$. Also
$\sum_i\binom{d_{P,i}}2\le\binom l2$, since two lines share at most
one point. The left side is minimized at the balanced degrees with sum
$4l$ on $w$ sites. The exact verifier keeps every tuple $(x,D,l,w)$
satisfying just these inequalities. Of **82,041** tuples with $x\le32$,
only $(13,4,12,13)$ and $(13,4,13,13)$ fail the numerical test for (6).

### Why the two exceptional tuples require characteristic three

Choose any twelve of the four-site lines on the thirteen points.
They have 48 incidences. The balanced sum of incident line pairs is
$9\binom42+4\binom32=66=\binom{12}2$. Therefore every pair meets at a
site, nine sites have degree four, and four have degree three. Each
line meets eleven others, so exactly one of its four points has degree
three. This holds even if we discarded a thirteenth line.

The twelve lines split into four triples through the four degree-three
points. Choose two of these points, $A$ and $B$, and take $AB$ as the
line at infinity in the projective completion of the plane. None of
the nine degree-four points lies on $AB$. Each is the intersection of
one line through $A$ with one through $B$, and none of the twelve lines
is $AB$. Thus the nine points form an affine grid $U\times V$ of size
$3\times3$, with the first two triples vertical and horizontal.

The other six lines each meet the grid in three points and have neither
of those two directions. They give **six distinct affine bijections**
from $U$ to $V$. Composing with the inverse of one gives all six
permutations of $U$ as affine automorphisms. In characteristic different
from three, these all fix the centroid $\sum_{u\in U}u/3$. The affine
maps fixing a point commute, whereas the six permutations of a triple
do not. This excludes both tuples. The projective plane of order three
explains why the exception is real for general point sets.

### Global count and field range

Sum (6), insert (5), and use $T\le4960-4L$. This yields

$$
8M+13(4L-32)\le4960-4L+56L, \qquad M\le672.
$$

[AffineFourCoreRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineFourCoreRank.lean)
proves the anchored covering inequality and this sum from the incidence
data and local geometric charges. The local tuple bound and the grid
argument are written mathematics with an exact integer check.

In characteristic three a smooth domain of length 32 requires
$8\mid [F:\mathbb F_3]$ because $3$ has order eight modulo 32. But

$$
3^{80}<672\cdot 2^{128}<1128\cdot2^{128}<3^{88}.
$$

Consequently every field in the claimed smooth budget interval
automatically satisfies the characteristic condition. The weaker 705
bound remains available in characteristic three on arbitrary domains.

## The adjacent four-agreement witness

This is the existing product-class construction, reverified independently
here so both endpoints are reproducible. Normalize the coset to `mu_32`,
with generator `z`. Among its four-element subsets, exactly **1128** have
exponent sum `2 mod 32`. The checker counts all `binomial(32,4)=35960`
subsets directly; equivalently the count is

    (binomial(32,4) + binomial(16,2) + 2*binomial(8,1))/32 = 1128.

Their monic locators `Z_S` all have constant term `a=z^2`. Put

    f_S(X) = (X^4+a-Z_S(X))/X,      y(x)=(x^4+a)/x.

The 1128 polynomials `f_S` are distinct of degree at most two and agree
with `y` on their respective four-site supports. Choose an off-domain
anchor `b` where all `f_S(b)` differ. A pair difference has at most two
roots, so this is possible whenever

    q > 32 + 2*binomial(1128,2) = 1,271,288.

Use rows `u(x)=y(x)/(x-b)` and `v(x)=1/(x-b)`. At scalar `-f_S(b)`,
the affine decoder `(f_S(X)-f_S(b))/(X-b)` agrees on `S`. The row `v`
cannot have an affine fit there: multiplying such a fit by `X-b` and
subtracting one gives a polynomial of degree at most two with four roots,
but its value at `b` is minus one. Thus all **1128 distinct finite labels
are literally nonjoint MCA-bad**, for one received pair.

Scaling the variable transports the proof to every coset, and repeating
the rows gives every positive width. At budgets 672 through 1127, the
672-label upper bound proves safety at 27 errors and this construction
proves failure at 28. Hamming-step constancy gives the strict real interval.
The list endpoints follow independently from the two-site cap 496 and
at least `q` affine words through one prescribed site.

## Three explicit fields in the new intervals

The first and last of these primes realize the new lower endpoints.

    p_672  = (672 * 2^48 + 63) * 2^80 + 1
           = 228669750570870723609714371915786244587521,
    p_705  = (705 * 2^48 + 3) * 2^80 + 1
           = 239899068679261620368456557083284113195009,
    p_1413 = (1413 * 2^48 + 25) * 2^80 + 1
           = 480818984459286079096893810666817850441729.

Their 128-bit budgets are exactly 672, 705 and 1413. All are below `2^256`.
On their 32-site subgroups (and every coset), the first MCA failures are
respectively **28, 28 and 29**, and all three first list failures are **31**.

Primality needs only exact modular exponentiation. For `(p,a)` equal to
`(p_672,17)`, `(p_705,7)` and `(p_1413,3)`, the checker verifies

    a^(p-1) = 1 mod p,
    gcd(a^((p-1)/2)-1,p) = 1,
    2^160 > p,          2^80 divides p-1.

For any prime divisor `ell` of `p`, the first two conditions force the
order of `a mod ell` to contain the entire two-part of `p-1`. Hence
`ell>=2^80+1>sqrt(p)`, which forces `p` itself to be prime. The element
`a^((p-1)/32)` has order exactly 32. This supplies a self-contained prime
and subgroup certificate; no primality service or probabilistic verdict
is used. In addition to the smaller-field controls, the checker constructs
all 1128 nonjoint four-hit witnesses over `p_672` and `p_705` and all 4960 nonjoint
three-hit witnesses over `p_1413`.

## Reproduction and limits

```sh
python3 -B scripts/probes/probe_affine_plane_defect.py
python3 -O -B scripts/probes/probe_affine_plane_defect.py
```

The shared self-contained checker verifies every local and global integer
state, the projective-plane equality control, and the strengthened charges
on the seven mixed-support configurations from the companion note, a
three-dimensional grid with five extra sites in three fields, and a
four-by-four-by-two grid. It also
constructs all 1128 four-hit witnesses on `mu_32` over `F_998244353` with
anchor `b=2`, checking each folded affine polynomial and a nonzero direction
obstruction on three of its four sites. Explicit exceptions remain active
under optimized Python. No old verifier is imported or executed.

The exact five-agreement numerator may be below 672. Budgets
136 onward at seven agreements, the gap between the two displayed intervals,
and the production-length benchmarks remain separate open questions.
