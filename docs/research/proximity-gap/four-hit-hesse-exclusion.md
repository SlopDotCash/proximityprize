# A smooth-grid Hesse exclusion and the four-hit bound 1399

On a smooth 32-site multiplicative coset, in characteristic zero or

```
p > 192^8 = 1846757322198614016,
```

an arbitrary scalar received pair in dimension two has at most **1399
nonjoint bad labels at four agreements**. This improves the published 1413
bound and the [1410 bound](affine-four-hit-rigidity.md) in this characteristic range.
The 1128 lower construction remains unchanged. **The exact four-hit maximum
is still open.**

For finite fields of this characteristic and budget
`1399 <= floor(q/2^128) <= 4959`, the first MCA failure is **29 errors** and
the first list failure is **31 errors**, at every positive finite width.
In particular this covers **every prime field** in that budget interval:
the budget already makes its characteristic much larger than 192^8.
For extensions this argument bounds the characteristic. The separate
[budget sieve](hesse-budget-sieve.md) extends the operational threshold
to **all** smooth cosets in this interval.

The new arithmetic input excludes a specific planar incidence pattern from
the actual smooth grid. The general theorem works on roots of unity of any
order n at characteristic `p > 192^(phi(n)/2)` (n>2). For dyadic n=32,64,128
the exponents are 8,16,32. Thus the exclusion also applies to the named
158-bit prime grids through order 64 and to BLS-sized prime grids through
order 128. This is an incidence restriction, not a threshold at those
larger lengths.

The norm and geometric arguments are written proofs. The self-contained
exact verifier checks the finite incidence classification, all local prices,
and both positive and negative finite-field controls. The companion Lean
file checks the projection algebra and global accounting from its
explicit geometric inputs.

## Six projected Hesse points force a forbidden multiratio

A nine-point plane with exactly twelve full three-point lines uses all
36 pairs, and hence is a Steiner triple system of order nine. Every such
system is the affine plane of order three. The exact verifier exhausts
all **840 labelled systems** and gives a closure isomorphism to the incidence
list below; no realizability or unstated classification is assumed.

```
012 036 047 058 138 146 157 237 248 256 345 678
```

Here 012 denotes the line through points 0,1,2. Projectively normalize
points 0,1,6 to the coordinate vertices, and rescale so that

```
P0=(1,0,0), P1=(0,1,0), P6=(0,0,1),
P3=(1,0,1), P4=(0,1,1).
```

The lines 047 and 138 give `P7=(s,1,1)` and `P8=(1,t,1)`.
Write `P2=(a,b,0)`, with a,b nonzero. Lines 237 and 248 imply
`a=(s-1)b`, `b=(t-1)a`. Line 678 gives `st=1`. Therefore
`s+t=1` and **s^2-s+1=0**. This is the only coordinate fact needed.

Let a linear projection to the first coordinate take the six points
`P0,P1,P6,P3,P4,P7` to distinct finite values `a,b,c,d,e,f`.
Normalize its denominator to one at P6. At the first two coordinate
vertices its denominator values must then be

```
g0=(d-c)/(a-d),        g1=(e-c)/(b-e).
```

The projected value at P7 says
`s*g0*(a-f) + g1*(b-f) + c-f=0`. Clearing denominators gives

```
A + s B = 0,
A=(a-d)(e-f)(b-c),     B=(d-c)(b-e)(a-f).
```

Both A and B are nonzero. Eliminating s yields

```
A^2 + A B + B^2 = 0.                                      (1)
```

The reduction applies to the x coordinate of any received plane: its
restriction is a quotient of linear forms, and its denominator is nonzero
at every received site. A multiplicative coset can first be rescaled to
roots of unity.

## A real cyclotomic norm, rather than a large determinant norm

Lift the six distinct values to n-th roots of unity in characteristic zero.
Write U=abcdef. Complex conjugation gives

```
conj(A)=-A/U,       conj(B)=-B/U.
```

Consequently

```
V=(A^2+A B+B^2)/U
```

is a real cyclotomic integer. It is nonzero: A/B is a nonzero real number,
and `r^2+r+1>0` for every real r. Every Galois conjugate has absolute value
at most 192, since each product of three chord differences has absolute
value at most eight. Therefore its nonzero integral norm satisfies

```
0 < |Norm_(Q(zeta_n)^+/Q)(V)| <= 192^(phi(n)/2).            (2)
```

If (1) held after reduction in characteristic p, the reduction homomorphism
from the cyclotomic integers would kill V. Multiplying all its conjugates
shows that p divides the nonzero integer in (2). This is impossible above
the displayed bound. The proof works over arbitrary extensions in that
characteristic; it does not infer anything from the size of the extension.
For characteristic zero the real-ratio argument already gives the
contradiction. Thus the twelve-line Hesse plane is excluded on the stated
grids.

This is a much smaller norm than a generic rank determinant: at n=32 its
real field has degree **eight**. The checker computes several norms in the
exact integral basis `1,z^j+z^-j (1<=j<=7)` using fraction-free determinants.
One example has norm 6396675088 divisible by 97, matching an actual Hesse
projection on mu_32 over F_97. An exhaustive control at that prime finds
2808 normalized injective projections. A second exact census at
F_2013265921 finds none. The latter prime is below the uniform norm cutoff;
its successful census is a separate control, not the proof of (2).

## Full pencils and a small missing-pair improvement

Represent the received sites as `(x,u(x),v(x))`. A nonjoint bad label chooses
a noncollinear full plane `u+zv=a+bx`. Distinct labels give distinct planes.
Count all noncollinear full planes, including ordinary three-point planes.
If the configuration is collinear there is nothing to prove.

For a plane with x points, and its full lines K of sizes d_K, set

```
Q = sum_K C(d_K,2)*(x-d_K)/(32-d_K).
```

The complete pencil through each line partitions every point outside it,
so `sum_planes Q=496`. If T is its noncollinear triple count, then

```
Q=T/10 + sum_K C(d_K,3)*(x-d_K)/(10*(32-d_K)).              (3)
```

Let a count full three-site lines in the plane, w their union size,
`H=3a-w`, and E the number of pairs of these lines meeting at a site.
Globally let L count full three-site lines and let d_i be their point degrees.
The exact incidence relations are

```
sum a(x-3)=29L,       sum d_i=3L,
sum E=sum_i C(d_i,2), sum H >= sum_i (d_i-1)_+.
```

For the last inequality, anchor one line at each covered site. Planes
through that line partition the other incident lines and pay exactly d_i-1;
all other contributions to H are nonnegative.

There is a useful additional restriction on the w covered sites. The graph
of pairs not used by their a triples has degrees `w-1-2d_i`. For odd w all
these degrees are even. Its edge count is

```
D=w*(w-1)/2-3a.
```

A nonempty even graph has at least three edges, so D cannot be one or two.
For D=3,4,5 it is a single cycle, giving
`E=w*C((w-1)/2,2)-((w-3)/2)*D`. For D=6 it is either one six-cycle or two
edge-disjoint triangles, which can share at most one vertex, so the same
upper bound holds with one added. These observations retain complete pair
partitions; they do not presume a realizable extremal design.

## The complete local certificate

Every full plane with at least four sites satisfies

```
(5/2)Q + (7/29)a(x-3) >= 1 + (121/312)H + (2491/4680)E.   (4)
```

An ordinary three-point plane has a=H=E=0 and obeys (4) with the 1 omitted.
The following necessary profiles are all checked with exact fractions:

* `4<=x<=32`, largest full line size `2<=D<x`;
* if D=2 then a=0; if D=3 then `1<=a<=floor(x*floor((x-1)/2)/3)`;
* if D>3 then
  `3a<=D*floor((x-D)/2)+(x-D)*min(floor((x-1)/2),x-D-1)` and
  `3a+C(D,2)<=C(x,2)`;
* a<=1 for x=4, a<=2 for x=5; the seven-point Fano case is excluded in
  odd characteristic; and the twelve-line nine-point case is excluded by
  the norm proof above;
* w=0 for a=0, w=3 for a=1, and `5<=w<=min(x,3a)` otherwise;
  `3a<=w*floor((w-1)/2)`; the balanced lower bound on E is at most C(a,2).

To upper-bound E, write `3a-w=A*(m-1)+B` with
`m=floor((w-1)/2)`. Convexity of the positive point degrees gives
`E<=min(C(a,2),A*C(m,2)+C(B+1,2))`. Apply the missing-pair graph
refinements above. For D<=3 use the exact Q formula

```
Q=3a(x-3)/29+(C(x,2)-3a)(x-2)/30.
```

For D>3 use (3), keeping its three-line and largest-line terms, with

```
T >= max(C(x-1,2),
         C(x,3)-C(D,3)-floor(min(D,x-D+1)*C(x-D,2)/3)).
```

The first triple bound follows by induction on a noncollinear set. For the
second, every other full line uses at most one point of the largest line;
its collinear triples cost at most one third of its size times its pairs
outside that line. Those outside pairs cannot be reused.

The replay verifies **218705** permitted profiles. Equality occurs only at

```
(x,D,a,w) = (4,2,0,0), (4,3,1,3), (7,3,6,7), (13,3,26,13).
```

It is harmless that some permitted profiles might be unrealizable. Removing
an impossible profile can only strengthen this upper certificate. Conversely,
the nine-point Hesse profile violates (4), confirming that its arithmetic
exclusion is a substantive input.

## Summation and operational endpoint

For every `0<=d<=15`, exact arithmetic gives

```
(7/3)d -(121/312)(d-1)_+ -(2491/4680)C(d,2) <= 7763/1560.
```

Equality holds only at d=4. Summing (4) over all planes and applying the
incidence identities proves

```
M <= (5/2)*496 + 32*(7763/1560) = 272852/195 < 1400.
```

Hence M<=1399. The Lean module proves the point inequality, sums it over
all 32 sites, and obtains this integer endpoint from the explicit plane
and incidence charges. It does not conceal the geometric proof inside
an asserted residual.

For vector rows, choose one detecting nonjoint triple per bad label.
A generic linear functional preserves all these detections: there are at
most 4960 labels, and q>4960 suffices for hyperplane avoidance. Therefore
the scalar upper bound applies to every positive finite width in the
stated budget interval.

At three agreements, the existing general-grid circuit construction gives
4960 distinct nonjoint labels whenever `q>C(4960,2)=12298320`: choose a
direction avoiding the 4960 circuit kernels, then a row avoiding all
pairwise ratio collisions. This field-size condition is automatic here.
Thus the first MCA failure is 29 errors. The list threshold is independent:
two agreement sites determine an affine word, giving at most 496 list
members, whereas at one agreement there are at least q. Its first failure
is 31 errors. The safe real-radius intervals are respectively `[0,29/32)`
and `[0,31/32)`; the boundary itself fails.

## Reproduction and limits

```
python3 -B scripts/probes/probe_four_hit_hesse_exclusion.py
python3 -O -B scripts/probes/probe_four_hit_hesse_exclusion.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FourHitHesseExclusion.lean
```

The probe uses only the standard library and explicit errors, including
under `python -O`. The characteristic-zero argument and the norm inequality
are written mathematics; the uniform finite-field conclusion is not a
claim inferred from the two census primes. The unrestricted small-characteristic
four-hit problem, the sharp 1128 target, and the billion-site benchmarks
remain open. The separate [elliptic obstruction](four-hit-elliptic-obstruction.md)
shows why a grid-independent geometric bound of 1128 cannot complete them.
