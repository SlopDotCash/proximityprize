# A cap of 642 from intersections of three- and four-site lines

For 32 distinct points in affine three-space over a field of characteristic
neither two nor three, there are at most **642 noncollinear full planes
containing five or more points**. Consequently a scalar received pair for a
dimension-two code on any injective 32-site grid has at most **642 finite
nonjoint MCA-bad labels at five agreements**.

On every smooth 32-site coset, at every positive finite width, budgets

    642 <= floor(q / 2^128) <= 1127

therefore have **first MCA failure 28 errors**, with good radii `[0,7/8)`.
Their first list failure is **31 errors**, with good radii `[0,31/32)`.
This adds the twenty budgets **642 through 661** to the previous
[662 result](affine-flat-pair-prices.md). It does not determine the exact
five-agreement maximum. The four-agreement gap 1128..1412 remains open.

The new ingredient is charging intersections of three-site lines with
four-site lines, together with intersections of two three-site lines.
Previously these resources were discarded. An exact, standard-library-only
certificate verifies 4,186,495 necessary local incidence profiles and 96
point degree profiles. The geometric argument below is a written proof.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/MixedLinePairPrices.lean) checks the final summation, integer rounding, and component arithmetic.

## The exact partition identities

Put `P_x=(x,u(x),v(x))`. A bad label z has a noncollinear full hit plane
`u+z v=a+b x`. Collinearity would give a joint affine explanation because
the x coordinates are distinct. Distinct labels select different planes.
We upper-bound **all** noncollinear full planes, including directions that
cannot occur as finite labels.

If all 32 points are collinear, there are no such planes. Otherwise each
full line K has size d<32. Its exterior sites partition among the planes
containing K. Define

    Q_P = sum_(K in P) binom(d_K,2) (x_P-d_K)/(32-d_K).

Each pair is on exactly one full line, so summing over all spanned planes
(including those of size three and four) gives `sum Q_P=496`. Also

    Q_P = T_P/10
          + sum_(K in P) binom(d_K,3)(x_P-d_K)/(10(32-d_K)),       (1)

where T_P counts noncollinear triples. Both identities follow by expanding
`sum binom(d_K,2)=binom(x_P,2)`.

Let L3,L4 count full lines of sizes three and four. In a plane let a,b count
these lines, w count the sites on its four-lines, and put H_P=4b-w. Let
E33_P,E34_P,E44_P count intersecting pairs of the respective line sizes,
where an intersection is counted only at a received site. Write d3_i,d4_i
for the global numbers of these lines at site i. Then

    sum_P a(x_P-3) = 29 L3,       sum_P b(x_P-4) = 28 L4,
    sum_P E33_P = sum_i binom(d3_i,2),
    sum_P E34_P = sum_i d3_i*d4_i,
    sum_P E44_P = sum_i binom(d4_i,2),
    sum_P H_P >= sum_i max(d4_i-1,0).                           (2)

For the last inequality, anchor one four-line at each covered site. Every
other incident four-line determines a plane with the anchor. In each such
plane H_P counts every incident line beyond the first. Any planes missing
the anchor give extra nonnegative contributions. The incidence resources
also satisfy `sum_i d3_i=3L3`, `sum_i d4_i=4L4`, and

    2 d3_i + 3 d4_i <= 31.                                    (3)

## A single integer price

The table gives integer numerators over the common denominator `s=474890080`.

| coefficient | A3 | A4 | BH | B44 | B34 | B33 | Z |
|---|---:|---:|---:|---:|---:|---:|---:|
| numerator | 28525812 | 183171888 | 605030335 | 182420875 | 68937379 | 25675440 | 2219196609 |

Every plane with x>=5 satisfies

    s Q_P + A3*a*(x-3) + A4*b*(x-4)
       >= s + BH*H_P + B44*E44_P + B34*E34_P + B33*E33_P.        (4)

For x<5, omit the term s on the right. All the intersection and H terms vanish, and the left side is nonnegative.
The exact verification of (4) is specified below. At each site the second
finite certificate, covering every nonnegative (d3,d4) satisfying (3), is

    (29/3)*A3*d3 + 7*A4*d4 - BH*max(d4-1,0)
      - B44*binom(d4,2) - B34*d3*d4 - B33*binom(d3,2) <= Z.      (5)

Multiply by three to check this with integers. Summing (4), applying (2),
and then summing (5) gives

    s M <= 496s + 32Z,
    M <= 47192083/73105 = 645 + 39358/73105 < 646.

Thus M<=645. All coefficients subtracted from intersection and coverage
resources are positive, which fixes the direction of every relaxation.

## Exhaustive local certificate and why it covers actual planes

A profile is `(x,D,a,b,w)`, with `5<=x<=32` and largest full line size
`2<=D<x`. Put r=x-D, m3=floor((x-1)/2), m4=floor((x-1)/3).
For D<=4 the obvious incidence bounds are `3a<=x*m3`, `4b<=x*m4`,
with a=0 for D=2, b=0 for D<4, a>0 for D=3, and b>0 for D=4.
For D>4 use

    3a <= D*floor(r/2) + r*min(m3,r-1),
    4b <= D*floor(r/3) + r*min(m4,floor((r-1)/2)).               (6)

These count on-core and off-core degrees. A line other than the largest
meets it in at most one point. Always retain only profiles with

    3a+6b+[D>4]*binom(D,2) <= binom(x,2).

In addition, when D>=4, disjointness of off-core pairs gives

    a + 3*(b-[D=4]) <= binom(r,2).

Every full three-line uses at least one off-core pair, and every four-line
other than a chosen largest four-line uses at least three. In particular,
a six-site plane with a four-line has at most one three-line, and a
seven-site plane containing two four-lines has no three-line.

For b=0 put w=0. For b=1 put w=4. Otherwise `7<=w<=min(x,4b)`.
Every covered site is on at most floor((w-1)/3) four-lines, so
`4b<=w*floor((w-1)/3)`. Also the minimum of `sum binom(d_i,2)` at
positive degrees of total 4b on w sites is at most binom(b,2). The minimum
is given exactly by balanced integer degrees.

There are two small geometric exclusions in characteristic different from
three, proved in the [earlier note](affine-flat-pair-prices.md). Twelve or
thirteen four-lines cannot cover thirteen sites, and nine four-lines on
twelve sites leave at most one full three-line. Briefly, the first case
forces a 3-by-3 projective grid and all six affine bijections between its
three-element coordinate sets. For the second, two full three-lines must
be disjoint, and the six remaining points give all six affine bijections
by projecting the nine connectors. In both cases, composing with one
bijection gives all permutations of a triple as affine automorphisms.
When three is invertible these automorphisms fix the centroid and commute,
contradicting the noncommutativity of S3. Both exclusions use only this characteristic hypothesis.

At x=5 there are at most two full three-lines, and a four-line leaves no
three-line. At x=7,D=3, seven three-lines would form the Fano plane and
force characteristic two. One coordinate proof labels a triangle A,B,C,
normalizes its side points to D=(1,1,0), E=(1,0,1), F=(0,1,c).
The seventh point lies on AF, BE and CD, hence has all coordinates equal
and c=1. The last line through D, E and F would require their determinant
$-2$ to vanish. Thus a<=6 in our characteristic range.

Here is the mixed restriction missing from the older price. At each of
the w sites covered by four-lines let d be its positive four-line degree.
Its three-line degree is at most g(d)=floor((x-1-3d)/2). A short dynamic
program, for every number of covered sites and total four-line incidence,
computes independently the maxima

    C(w,t) = max sum g(d_i),
    J(w,t) = max sum d_i*g(d_i),

over positive d_i<=m4 with sum d_i=t. Starting from C(0,0)=J(0,0)=0,
append each permitted positive degree and take a maximum for every new total.
Uncovered sites have three-line degree at most m3. Consequently

    3a <= C(w,4b)+(x-w)*m3,
    E34_P <= min(ab, 3a*m4, 4b*m3, J(w,4b)),
    E33_P <= min(binom(a,2), floor(3a*(m3-1)/2)).                (7)

The caps in (7) can have incompatible equality cases. Retaining them all
only weakens the certificate. To bound E44, put m=floor((w-1)/3), and
write 4b-w=A(m-1)+B with 0<=B<m-1. Convexity gives

    E44_P <= min(binom(b,2), A*binom(m,2)+binom(B+1,2)).          (8)

When b<2, E44_P=0 and this division is not used.

For D<=4 the pair charge is exactly

    Q_P = 3a(x-3)/29 + 6b(x-4)/28
             +(binom(x,2)-3a-6b)(x-2)/30.                     (9)

For D>4 use (1) and the lower bounds

    T_P >= max(binom(x-1,2),
               binom(x,3)-binom(D,3)
                  -floor(min(D,r+1)*binom(r,2)/3)),
    Q_P >= T_P/10 + a(x-3)/290 + b(x-4)/70
                   + binom(D,3)(x-D)/(10(32-D)).              (10)

For the second triple bound, a line other than the largest uses at most
one point on it. Its size is at most min(D,r+1), and its off-line pairs are
disjoint from those of the other lines. For the first bound, induct on the
number of noncollinear points. Delete a point preserving noncollinearity.
The remaining points partition among at least two lines through the deleted
point, giving at least x-2 new noncollinear triples. Start with one triple.

Substitution of (7)--(10) into (4), with all the stated necessary conditions,
leaves exactly **4,186,495** profiles. Every inequality passes after clearing
all denominators with an explicit common multiple. The five equality
profiles are `(5,2,0,0,0)`, `(5,3,2,0,0)`, `(5,4,0,1,4)`,
`(13,4,2,11,13)`, and `(16,4,0,20,16)`. They are equality cases of the
relaxed calculation. Whether they are realizable is a separate question. The 96 point profiles in
(5) have equality exactly at `(d3,d4)=(9,1),(0,4),(1,4)`.

## Near equality improves the integer cap to 642

The first summation leaves geometric information unused. Normalize all
integer coefficients by s, and put

    Delta = (496s+32Z)/s - 643 = 185568/73105.

Assume M>=643. Let S be the sum of the actual local surpluses in (4), using
no constant term for planes with fewer than five sites. Let delta_i be the
nonnegative point deficit in (5), and set

    R = sum_P H_P - sum_i max(d4_i-1,0).

The partition identities give the **exact** equation

    M + S + (BH/s)*R + sum_i delta_i = (496s+32Z)/s.             (11)

Thus `S+(BH/s)*R+sum delta_i <= Delta`. Every term is nonnegative.
The extra off-core pair restriction in the local certificate is useful
here. Among planes with x>=6 and b>0, the table lists every profile whose certified
surplus is at most Delta.

| x | D | a | b | w | role |
|---:|---:|---:|---:|---:|---|
| 6 | 4 | 0 or 1 | 1 | 4 | one four-line |
| 7 | 4 | 0 | 2 | 7 | two intersecting four-lines |
| 12 | 4 | 0 or 1 | 9 | 12 | component plane |
| 13 | 4 | 0 through 4 | 11 | 13 | component plane |
| 14 | 4 | 0 | 14 | 14 | component plane |
| 16 | 4 | 0 | 20 | 16 | component plane |

All four-line sites in a component plane are incident to at least two of
its four-lines. At sizes 12,14,16 the incidence totals force degrees exactly
3,4,5, respectively. At size 13 each degree is at most four. A degree-one
point would leave 43 incidences on twelve sites, whose balanced line-pair
count is 57, exceeding `binom(11,2)=55`. Hence its minimum degree is two.

The following exact lower bounds come from the same certificate and the
96 point states. They are all normalized by s.

| quantity | bound |
|---|---:|
| beta = BH/s | 596089/467872 |
| sigma, surplus of a seven-site two-four-line plane | 2856153/1169680 |
| tau, surplus of a six-site plane containing a four-line | 3147339/2339360 |
| gamma, point deficit at `(d3,d4)=(0,1)` | `(Z-7A4)/s` |
| delta0, minimum point deficit when d4=0 | 2946311/2339360 |
| delta5, minimum point deficit when d4=5 | 258673/2339360 |

The verifier checks all inequalities used below, including

    beta+sigma > Delta,       4beta > Delta,
    2sigma > Delta,           sigma+gamma > Delta,
    sigma+tau > Delta,        2gamma > Delta,
    3tau > Delta,             3delta0 > Delta.                (12)

**All four-line stars are planar.** At a covered site, anchoring one
incident four-line shows that its contribution to R is zero exactly when
all its incident four-lines are coplanar. Otherwise a plane through two
lines but missing the anchor supplies an extra unit. Suppose R>0. If a
seven-site exceptional plane is present, (11) costs at least beta+sigma,
contrary to (12). Otherwise every positive-H plane is a component plane.
Choose three noncoplanar four-lines through a site. Two planes generated
by their pairs share one full four-line. At each of its four sites, both
component planes have a second incident four-line, so that site's star is
noncoplanar. Thus R>=4, again contradicting (12). Hence R=0.

It follows that component planes are disjoint on the received sites and
closed under incident four-lines. Indeed two local lines already determine
the global star's plane at every site of such a component.

**The exceptional seven-site plane is absent.** There is at most one by
(12). Its two four-lines have union exactly seven sites, and there is no
three-site line in that union. Any line distinct from both meets each in
at most one point. No additional four-line can meet either core. Otherwise
its plane with that core is a component plane. At the intersection of the
two original cores, this component would give a noncoplanar star. It
cannot give a second exceptional plane because of (12).

Pick any of the six nonintersection sites. Its global four-line degree is
one. If its three-line degree is zero, the exceptional plane and this
point already cost sigma+gamma>Delta. Otherwise a three-line through it
and its four-line span another plane with at least six sites. This is
neither the exceptional plane nor a component plane, so the table makes
it a six-site plane. Its surplus together with the exceptional plane
costs at least sigma+tau>Delta. Both alternatives are impossible.

**There are no isolated four-lines.** Any four-line outside the component
planes meets no other four-line, since every positive-H plane is now a
component plane. Its four sites have d4=1. By `2gamma>Delta`, at least
three of these sites have positive three-line degree. Each produces a
six-site plane through the four-line, by the table. Such a plane contains
only one three-line. Its two exterior points determine the only possible
three-line not equal to the four-line. In particular, the three sites
produce distinct planes. Their total surplus is at least 3tau>Delta.

Thus the sites covered by four-lines are exactly the disjoint component
planes of sizes 12,13,14,16. Let U count uncovered sites. The point bound
`3delta0>Delta` gives U<=2. Consequently

    U + 12A + 13B + 14C + 16D = 32,       U<=2.

The two nonnegative integer solutions are listed in the order $(U,A,B,C,D)$.

    (U,A,B,C,D) = (0,0,0,0,2) or (2,0,0,1,1).

Every sixteen-site component has d4=5 at all sixteen sites. Its point
deficits cost at least 16delta5. The two solutions respectively cost
`32delta5` and `2delta0+16delta5`, both strictly greater than Delta.
This final contradiction excludes M>=643 and proves **M<=642**.

This argument does not assume that any of the component configurations
is geometrically realizable. Their numerical possibility is retained
until the global size and price contradiction. The separate Lean theorem
`closed_components_impossible` checks this final integer implication.

## Operational scope and reproduction

Smoothness forces odd characteristic. In characteristic three an order-32
subgroup forces the extension degree to be divisible by eight. But

    3^80 < 642*2^128 < 1128*2^128 < 3^88.

Thus characteristic three cannot occur in the claimed budget interval.
For vector rows choose a detecting triple for each selected label and
project by a linear functional avoiding its nonzero discrepancy vector's
annihilator. Distinct labels use distinct triples, so there are at most
4960 such hyperplanes. Since q>4960 here, a projection exists and preserves
every selected label and its nonjointness. The scalar upper bound therefore
holds at every positive width.

The existing four-agreement construction supplies 1128 distinct finite
bad labels on every smooth 32-site coset when q>1,271,288. Use the 1128
four-subsets with exponent sum 2 modulo 32, their quadratic interpolants
of `(x^4+ζ^2)/x` for a generator ζ of the subgroup, and an off-domain divided-difference anchor separating the
interpolants. Its full proof and exact witness check are in
[the four-core note](affine-four-core-defect.md). Its field-size condition
is automatic here. Repetition supplies every positive width. The list
bound is at most 496 affine words at two hits and at least q at one hit,
so its first failure is 31 on this interval.

```
python3 -B scripts/probes/probe_mixed_line_prices.py
python3 -O -B scripts/probes/probe_mixed_line_prices.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MixedLinePairPrices.lean
```

The independent geometric controls reconstruct all full lines and planes
for a 4-by-4-by-2 grid, a 3-by-3-by-3 grid with five additional points, and
three arrangements of affine cores. They check the pair/triple identity,
both pencil partitions, all three edge partitions, coverage, and every
actual local price directly from coordinates.

The verifier also certifies the explicit endpoint prime

    p = (642*2^48+111)*2^80+1
      = 218461279563242627734252475195033584140289.

With certificate base 7 it checks `7^(p-1)=1 mod p` and
`gcd(7^((p-1)/2)-1,p)=1`, together with `p<2^160`. Each prime divisor
then has multiplicative order divisible by 2^80 and exceeds sqrt(p),
proving primality. Its budget is exactly 642. On its order-32 subgroup,
the checker constructs all 1128 four-hit witnesses with anchor 2, checks
the full exact hit sets, distinct labels, and nonjoint direction minors.
This realizes the lower endpoint of the budget interval.

The [verifier](../../../scripts/probes/probe_mixed_line_prices.py) uses exact integers and explicit checks active under `python -O`.
