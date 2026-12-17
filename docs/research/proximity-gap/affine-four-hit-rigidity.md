# Four-agreement plane rigidity on 32 sites: cap 1410

In odd characteristic, 32 distinct points in affine three-space determine
at most **1410 noncollinear full planes with at least four points**.
For dimension two this bounds finite nonjoint MCA labels at four agreements
on every injective 32-site grid. At every positive interleaving width, every
smooth 32-site coset with 128-bit budget

    1410 <= floor(q/2^128) <= 4959

has first MCA failure **29 errors**, good real radii `[0,29/32)`, and first
list failure **31 errors**, good radii `[0,31/32)`. The new budgets are
**1410, 1411, 1412**. The previous cap was 1413. The [sieve for smooth grids](hesse-budget-sieve.md)
reduces the remaining smooth-grid interval to **1128..1398**.

The numerical maximum need not equal 1410. This is a written geometric
proof with an exact, self-contained verifier, not an end-to-end Lean theorem
or a result at production length `2^30`.

## Pair partitions and three-line stars

Represent a scalar received pair by `(x,u(x),v(x))`. A bad scalar has a
noncollinear full plane `u+z*v=a+b*x`; collinearity would give a joint
affine explanation. Different scalars select different planes. We count
all noncollinear full planes, including unavailable parameter directions.

For a plane with x sites and full lines K of sizes d_K, define

    Q = sum_K binom(d_K,2)*(x-d_K)/(32-d_K).

If the whole configuration is collinear the claim is immediate; otherwise
all full lines have size below 32. The exterior points of each full line
partition among its planes, so `sum Q=496`. If T is the noncollinear triple
count in one plane, then

    Q = T/10 + sum_K binom(d_K,3)*(x-d_K)/(10*(32-d_K)).          (1)

Let a be the number of full three-site lines in a plane, w their union
size, H=3a-w, and E the number of pairs of those lines intersecting at a
received site. Let L count global full three-lines, and d_i their degrees
at the 32 sites. Then

    sum_P a(x-3)=29L,       sum_i d_i=3L,
    sum_P E=sum_i binom(d_i,2),
    sum_P H >= sum_i max(d_i-1,0).                            (2)

The last inequality anchors one incident line at each covered site. Its
local excess is zero exactly when all incident three-lines are coplanar.

Every full plane with at least four sites has the price

    (5/2)Q + (7/29)a(x-3) >= 1 + (7/27)H + (14/27)E.           (3)

On smaller planes the same inequality without 1 holds, since H=E=0.
Every site degree 0<=d<=15 has point deficit

    delta(d) = 49/9 - (7/3)d + (7/27)max(d-1,0)
                              + (14/27)binom(d,2) >= 0.       (4)

Equality occurs only at d=4,5. Useful values are

    delta(0)=49/9,  delta(1)=28/9,  delta(2)=14/9,
    delta(3)=delta(6)=14/27,       delta(7)=14/9,
    delta(d)>=14/9 for every d>=7.

Let S sum all actual local surpluses, with no constant term for planes
smaller than four, and let `R=sum H-sum max(d_i-1,0)`. Summing gives

    M + S + (7/27)R + sum_i delta(d_i) = 12728/9.              (5)

The crude bound is M<=1414. The rest of the proof excludes M>=1411.

## What the exact local certificate retains

The certificate checks all **219,354** necessary profiles `(x,D,a,w)` with
4<=x<=32 and largest line size 2<=D<x. Put r=x-D and m=floor((x-1)/2).
If D=2 then a=0; if D=3 use `a<=floor(x*m/3)` and a>0. For D>3 use

    3a <= D*floor(r/2) + r*min(m,r-1),
    3a+binom(D,2) <= binom(x,2).

For a=0 use w=0; for a=1 use w=3; otherwise 5<=w<=min(x,3a).
Always require `3a<=w*floor((w-1)/2)` and that the balanced minimum of
`sum binom(degree,2)` at incidence total 3a on w positive degrees is at
most binom(a,2). If m_w=floor((w-1)/2) and
`3a-w=A*(m_w-1)+B`, convexity gives

    E <= min(binom(a,2), A*binom(m_w,2)+binom(B+1,2)).

For a<2 set E=0. For D<=3 the charge is exact:

    Q = 3a(x-3)/29 + (binom(x,2)-3a)(x-2)/30.

For D>3, use (1) and

    T >= max(binom(x-1,2),
             binom(x,3)-binom(D,3)-floor(min(D,r+1)*binom(r,2)/3)),
    Q >= T/10 + a(x-3)/290 + binom(D,3)*(x-D)/(10*(32-D)).

The first triple estimate follows by induction on a noncollinear set;
the other counts disjoint pairs outside a largest line. The only small
restrictions are a<=1 at x=4, a<=2 at x=5, and a<=6 at x=7,D=3.
Seven triples on seven points would be the Fano plane. Normalizing a
triangle and its side points forces the remaining line determinant to
be -2, so this requires characteristic two. No characteristic-zero
transfer or sampled maximum is used.

After multiplying by explicit common denominators, all local prices pass.
Equality occurs only at `(4,2,0,0)`, `(4,3,1,3)`, `(9,3,12,9)`.
If M>=1411, (5) leaves allowance `Delta=29/9`. The only positive-H plane
profiles with certified surplus at most Delta are:

| (x,D,a,w) | surplus at least |
|---|---:|
| (5,3,2,5) | 11/9 |
| (6,3,3,6) | 19/6 |
| (6,3,4,6) | 4/3 |
| (7,3,6,7) | 175/108 |
| (9,3,11,9) | 95/36 |
| (9,3,12,9) | 0 |

Call the last profile regular and the other five exceptional. Since
`3*(11/9)>29/9`, at most two exceptional planes occur. A regular plane
has degree exactly four at all nine sites: its 36 three-line incidences
saturate the cap four per site.

## A modular lemma for the pencil of incident lines

At a site O, regard its d incident full three-lines as vertices. For each
plane containing at least two, form the block of incident lines in it.
Every vertex pair is in exactly one block. By the table all blocks have
sizes two, three, or four, and at most two blocks have size two or three.

**Lemma.** Any block of size two or three contains all d vertices.

For a vertex v, the sum of `(block size-1)` over its blocks equals d-1.
The four-blocks contribute zero modulo three. With one small block,
vertices inside and outside it have different residues, so none can be
outside. With two small blocks of sizes r,s, their intersection has at
most one vertex. If they intersect, the two exclusive classes and their
intersection would require `r-1`, `s-1`, and `r+s-2` to have the same
residue; this is impossible for r,s in {2,3}. If they are disjoint, no
vertex can be outside both. Their residues force r=s, and `d=2r` then
forces r=3. But a cross-pair would need a four-block, which can meet each
of the two three-blocks in at most one vertex. This is impossible.

Thus every site of local degree two or three in an exceptional plane has
its entire global star in that plane, with the same degree. The verifier
also independently enumerates the incidence Venn cells for up to two
small blocks and exactly covers the remaining pairs by four-blocks. It
finds only one coplanar block of size two or three, confirming the lemma
without assuming a realizable geometric configuration.

## Excluding the exceptional planes

A six-site plane with three or four full triples has respectively at
least three or six sites of local degree two. All are global degree two
by the lemma; their point deficits alone exceed Delta.

For seven sites and six triples, every covered degree is at most three.
There cannot be a degree-one site: the other seventeen incidences on six
sites would have balanced line-pair count sixteen, greater than
binom(6,2)=15. Thus its degree sequence is four threes and three twos.
The resulting point deficits again exceed Delta.

For nine sites and eleven triples, the degrees sum to 33 and are at most
four. The three possible sequences below four are three threes; one two
and one three; or one one. The last would leave eight degree-four sites.
Each degree-four site is joined by its four triples to all other eight
sites, so the degree-one site would have to be joined to eight sites by
one triple, an impossibility. In each remaining case, the degree-two/three
stars are globally coplanar and their deficits sum to at least 14/9.
Together with the plane surplus 95/36, this exceeds Delta.

Only the five-site two-triple profile remains. Its intersection site has
global degree two. If there are two such planes, their intersection sites
are distinct: a global star of degree two determines just one plane. Their
two plane surpluses and two point deficits cost `2*(11/9)+2*(14/9)>Delta`.
If there is one such plane, none of its four nonintersection sites can
lie on another triple. The plane through that new triple and its original
core would have to be regular, and would give four incident triples at
the original intersection site, contradicting degree two. Hence those four
sites have global degree one. Their deficits, even without the remaining
charges, exceed Delta. All exceptional planes are excluded.

## The final incidence obstruction

Every positive-H plane is now regular. If two regular planes arise from
a noncoplanar star, they share one full three-line. At each of its three
sites there are at least seven incident triples: four from each plane,
with just the shared line counted twice. These three points cost at least
`3*(14/9)>Delta`. Therefore all stars are coplanar.

A site incident to at least two triples consequently has degree exactly
four, by the regular-plane profile. A degree-one site's triple cannot
meet any other triple, since their regular plane would give degree four
at that site as well. Thus such a line would have three degree-one sites,
costing `3*(28/9)>Delta`. Degree-zero sites cost 49/9>Delta.
Every site must therefore have degree four, but then

    3L = sum_i d_i = 32*4 = 128,

which is impossible modulo three. This contradiction proves **M<=1410**.

## Operational endpoint and reproducibility

For vector rows, a generic linear functional preserves one detecting
nonjoint triple for each selected bad scalar; there are at most 4960
such triples. Here q>4960, so the union of their annihilator hyperplanes
does not cover the dual space. The scalar upper bound therefore applies
at every positive width. Smooth order-32 domains have odd characteristic.

On any injective grid, 4960 distinct nonjoint three-hit labels exist when
`q>binom(4960,2)`. For every triple T its interpolation circuit ell_T is
nonzero. Choose v with all ell_T(v) nonzero. Distinct circuits have different
supports, so the linear forms `ell_T/ell_T(v)` are distinct. Choose u outside
the pair-collision hyperplanes. Then `-ell_T(u)/ell_T(v)` gives 4960 distinct
finite labels, and the nonzero direction circuit proves nonjointness.
The field-size condition is automatic at the stated budgets. Repeating
rows supplies every width. The list conclusion uses the two-hit cap 496
and q affine words through a single site.

```
python3 -B scripts/probes/probe_affine_four_hit_rigidity.py
python3 -O -B scripts/probes/probe_affine_four_hit_rigidity.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FourHitHesseExclusion.lean
```

The exact verifier checks all prices, the near-equality table, the modular
star lemma by a separate finite enumeration, and the contradiction arithmetic.
It reconstructs the Fano plane over F2 as a negative control for the odd
characteristic assumption, and the nine-point affine plane over F3 as an
exact equality control. It also reconstructs actual full lines and planes
on three explicit 32-site
configurations, and certifies a prime of budget 1410 with 4960 distinct
nonjoint three-hit witnesses. All assertions use explicit exceptions and
remain active under optimized Python. The Lean module checks the final
modulo-three obstruction. The [five-agreement argument](mixed-line-pair-prices.md)
is separate.

The explicit endpoint field is the prime

    p = (1410*2^48+21)*2^80+1
      = 479798137358523258870800408386005846982657.

The checker uses certificate base 5: it checks `5^(p-1)=1 mod p`,
`gcd(5^((p-1)/2)-1,p)=1`, and `p<2^160`. Each prime divisor must then
exceed sqrt(p), since its multiplicative group contains an element with
order divisible by 2^80. This proves primality without a probable-prime
oracle. On the order-32 subgroup, deterministically seeded received rows
produce all 4960 distinct labels; every affine witness has exactly its
three specified hits and a nonzero direction circuit. The seed proposes
rows only; every required property is checked exactly.
