# Nonconstant spare graphs force large locator components

At the half-rate predecessor let

```
n=2^30, e=n/4-1=3l, l=89478485, M=e+2=268435457.
```

Let the evaluation grid be the actual subgroup `mu_n` of a prime field
of characteristic `p>=2^79`. Suppose an MCA family of `M` distinct
projective parameters has **nonconstant** spare graph of degree
`1<=t<=6`, as in [the spare-graph note](apolar-spare-graph.md).
Then **every geometric irreducible locator component has bidegree
`(u,3u)` with `u>=7456542`**. Consequently there are **at most 11
geometric components**. The [previous uniform bound](cubic-apolar-sharpness.md#minimum-degree-of-every-component-on-a-production-subgroup)
required `u>=466034` on the two named subgroups.

This is an unconditional exclusion of smaller components in all six
nonconstant cases, not an exclusion of the six cases themselves. It uses
a self-contained large-characteristic Wronskian argument, including the
linearly dependent unit-square branch. The geometry below is a written proof; the new
self-contained exact verifier checks the arithmetic, ramification
combinatorics, rational-map symmetry controls and a control in which
forgetting the parameter loses multiplicity. The arithmetic conclusions are also kernel-checked in Lean. This is not an
end-to-end Lean theorem and changes no operational threshold.

## 1. A component symmetry must preserve the spare graph

Write `D` for the reduced locator curve, `A` for the active-coordinate
vanisher and `E(T,X)=a(X)T_1-b(X)T_0` for the primitive graph. We use
precisely the established inputs

```
W^3 A=S E on D,
D has bidegree (l,3l),
E has bidegree (1,t),
A is squarefree of degree 9l+9+t,
D intersect E is reduced, supported on the grid, and of size l(t+3).
```

Every geometric component `C` has bidegree `(u,3u)`; every marked fiber
on it has `3u` distinct grid points. The marked fibers of `D` are smooth:
indeed a reduced fiber of a Cartier plane curve makes the curve smooth
and its parameter projection unramified at that point. The existing
local argument also makes `D` smooth at every intersection with `E`.
Thus different components cannot share those intersection points.
Intersection theory gives exactly `u(t+3)` distinct points of `C intersect E`,
with distinct coordinate values. At each such coordinate, the multiset
of parameter roots on `C` consists of `u-1` distinct marked roots and
one spare root, with the spare allowed to repeat one marked root.

Let `gamma(X)=cX` or `c/X`, `c in mu_n`, preserve `C` while fixing the
parameter. At each of these defect coordinates, the parameter-root
multiset on `C` is unchanged by `gamma`. It still contains exactly
`u-1` distinct marked roots. Therefore it is again a component defect,
and its uniquely specified spare root is unchanged:

```
rho(gamma(x))=rho(x),       rho=[a:b].
```

For `u>=2`, the `u-1` marked roots ensure the transformed coordinate is
active; this prevents confusing an inactive coordinate with a defect.
The equality has `u(t+3)>2t` distinct witnesses. Two degree-`t` maps on
the projective line that are unequal have at most `2t` coincidence
points. Hence `rho composed with gamma=rho` identically.

The case `u=1` needs no such argument: a dyadic subgroup of automorphisms
of the degree-three extension `K(C)/K(T)` is trivial.

Let `G_C` be all these symmetries, including the identity, and put
`q=|G_C|`. It is a subgroup of the dihedral group of order `2n`, and
acts faithfully on both `K(C)` and `K(X)`. Fixed-field degree formulas
now give

```
q divides 3u,       q divides t,       q is a power of two.
```

Thus

```
q <= 2^min(v_2(u),v_2(t)) <= 4.                          (1)
```

For odd `t` there are **no nonidentity toric component symmetries**.
For `t=2,6` the group has order at most two; for `t=4` it has order at
most four. This is stronger than the old bound `q<=2^v_2(u)`.
No affine-decoder collinearity or line-cover assumption enters the proof.

## 2. Count triples on the normalization, not just coordinate pairs

Normalize `C`, retaining the functions `T,X`, of degrees
`d=3u` and `u` respectively. Its genus `g` obeys

```
g <= (u-1)(3u-1).
```

Consider the normalization of the off-diagonal parameter fiber product
`C times_(P1_T) C`. A point retains the triple `(T,X,Y)`. This is
essential: distinct parameters can give the same coordinate pair.
All covers used here are tame, since `p>d`. For a connected component
`Z_i`, let `r_i` be the degree of either projection to `C`; these degrees
are equal, by composing with the degree-`d` map to the parameter line.
The two coordinate functions on `Z_i` therefore have the same degree

```
a_i=u r_i.
```

Every marked parameter fiber is completely split and unramified. Hence
`Z_i` contains exactly `M d r_i=3M a_i` distinct points over the marked
parameters, all with `X,Y in mu_n`. They remain distinct on the
normalization, even if their images in the coordinate plane coincide.

A multiplicatively dependent component which contains a subgroup point
has image `Y=cX` or `Y=c/X`: equal coordinate degrees force the two
primitive monomial exponents to have equal absolute value. Its image
contains infinitely many pairs on `C` with common parameter, so
irreducibility of `C` makes the corresponding transformation preserve
`C` and fix `T`. The component is precisely its graph on `C` and has
`r_i=1`. Conversely every such symmetry supplies a graph component.
Every component has marked-fiber points, so `c` is necessarily in the
grid. Removing the diagonal and all other toric graphs leaves exactly

```
sum_non-toric r_i=d-q,   sum_non-toric a_i=u(d-q).          (2)
```

## 3. Ramification accounting before eliminating the parameter

Let `chi_i=2g(Z_i)-2+s_i`, where `s_i` counts the distinct zeros and
poles of `X` or `Y`. For the entire off-diagonal normalization,

```
sum_i chi_i <= 4u(3u-1)(3u-2).                            (3)
```

Here is the calculation, including the genus cost of retaining `T`.
The ramification of `C -> P1_T` is

```
R=2g-2+2d <= 2u(d-1).
```

At a branch value with cycle lengths `b_1,...,b_s`, put `r=d-s`.
The permutation on ordered distinct sheets has ramification defect
at most `(2d-3)r`. To see this, its defect is `(d-1)r+delta`, where

```
delta=sum_(i,j) (b_j-gcd(b_i,b_j)) <= (s-1)r <= (d-2)r.
```

The first inequality follows termwise for `i!=j` from
`b_j-gcd(b_i,b_j)<=b_j-1`; diagonal terms vanish. The last inequality
is needed only when `r>0`, when `s<=d-1`.
Riemann--Hurwitz on all off-diagonal components and the boundary count
`s_total<=4u(d-1)` give

```
sum_i chi_i
 <= -2d(d-1)+(2d-3)R+4u(d-1)
 <= 4u(d-1)(d-2).
```

Each removed toric graph has `chi=2g-2+s_X>=0`, since a nonconstant
coordinate has at least two distinct zeros/poles. Therefore (3)
continues to bound the sum over the non-toric components. Their Euler
characteristics are positive: a genus-zero curve with at most two
boundary points has only multiplicatively dependent units.

## 4. A Wronskian inequality with its dependent branch discharged

The following lemma is useful independently of the apolar setting.
Let `Z` be a smooth projective curve over an algebraically closed field
of characteristic `p`. Let `x,y` be multiplicatively independent modulo
constants, both of degree `a>0`. Let `S_Z` contain exactly their zeros
and poles, and write `chi=2g(Z)-2+|S_Z|`. If `p>2na`, then

```
#{P: x(P)^n=y(P)^n=1} <= (2/3)na + chi.                  (4)
```

Set `U=x^n,V=y^n`. There are two cases.

**Independent unit square.** If `1,U,V,UV` are linearly independent,
apply the three-function Wronskian to
`U-1,V-1,UV-1`. Their common pole divisor has degree at most `2na<p`.
An adapted basis at a point outside the poles has three distinct
vanishing orders smaller than `p`, so the Vandermonde determinant of
those orders makes the ordinary Wronskian nonzero. At a common zero
its order is at least three. At a boundary point, putting
`alpha=ord(U), beta=ord(V)`, its order is at least

```
2alpha+2beta-max(0,alpha)-max(0,beta)-3.
```

This follows by taking the three smallest valuations in the four
monomial spanning vectors, then subtracting `0+1+2` for derivatives.
Summing the orders of the resulting meromorphic cubic differential,
using the product formula and the degrees `deg(U)=deg(V)=na`, gives
`3P<=2na+3chi`. This is the unit-square calculation in
[the existing Wronskian proof](quarter-split-wronskian-suborbits.md#self-contained-wronskian-gcd-bound-in-large-characteristic),
applied directly on `Z`. Its functions need not generate `K(Z)`.

**Dependent unit square.** A relation among `1,U,V,UV` forces
`V` to be a fractional linear function of `U`. The image is a rational
curve, with both `U,V` of degree one on it. Unless `V=cU` or `c/U`,
the union of their zeros and poles has at least three points. The two
exceptions would make `x,y` multiplicatively dependent over the
algebraically closed constant field, and are excluded. The morphism
from `Z` to this image has degree `na<p`, so it is separable and tame.
Logarithmic Riemann--Hurwitz gives

```
chi >= na*(number of image boundary points - 2) >= na.
```

There are at most `na` common zeros, by the zero divisor of `U-1`.
Thus (4) holds in this case as well, in fact with `P<=chi`.

Thus the bound includes the linearly dependent case.
In particular a Fermat relation `x^n+y^n=2` is explicitly covered by
the second case. The map to the unit-square image need not be a Kummer
cover: the nonnegative extra ramification is allowed in logarithmic
Riemann--Hurwitz.

## 5. The production exclusion

Apply (4) to every non-toric normalized triple component from Section 2
and sum. Equations (2)--(3) give

```
3M u(3u-q) <= (2/3)n u(3u-q) + 4u(3u-1)(3u-2),
```

or, after multiplying by three and cancelling `u>0`,

```
(9M-2n)(3u-q) <= 12(3u-1)(3u-2).                         (5)
```

Here `9M-2n=268435465`. If `q<=2`, cancel the positive factor
`3u-2` after replacing `q` by two to obtain

```
268435465 <= 12(3u-1),       hence u>=7456542.
```

If `q=4`, it divides `u`. For `4<=u<=7456540`, the difference
between the right and left sides of (5) is a convex quadratic,
strictly negative at both endpoints. The last potentially excluded
integer `7456541` is odd, so cannot have `q=4`. Again `u>=7456542`.
The characteristic condition needed for every degree being excluded is
certified by

```
2 * 2^30 * [7456542(3*7456542-1)] < 2^79 <= p.            (6)
```

Each `a_i<=u(3u-1)`, so (6) suffices for all the Wronskians and
all tame covers in that exclusion. Finally

```
12*7456542=89478504 > l=89478485,
```

proving that there are at most eleven geometric components.

The characteristic hypothesis is an explicit sufficient bound, not a
small-field extrapolation. The production prime fields in the
predecessor budget window exceed it. The argument uses the original
grid and the original nonjoint MCA inputs through the established
locator theorem. It introduces no replacement code and makes no
list-to-MCA inference.

As an independent, weaker check, the published Corvaja--Zannier
cube-root bound on the same normalized curves gives
`M^3(3u-q)<=8n^2(3u-1)(3u-2)` when its characteristic term is less
than one. At `p>=2^145` it already implies `u>=699052` and at most
127 components. The verifier retains this separate calculation.

The [weighted orbit argument](apolar-orbit-weights.md) also bounds the
symmetries of each non-toric coordinate image, with an additional
characteristic hypothesis valid in the named fields. This is a separate
group from the symmetries fixing the parameter in (1).

## 6. Verification and remaining work

Run

```
python3 -O scripts/probes/probe_apolar_spare_normalization.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ApolarSpareNormalization.lean
```

The verifier is standalone standard-library Python, uses exact integers
and field operations, and raises explicit errors rather than relying on
Python assertions. The finite controls are tests of the proof mechanisms,
not existence evidence for a production exceptional family. In addition
to the counts above, it checks the dependent unit-square branch on
explicit Kummer curves, where treating the three functions as independent
would be wrong.

The Lean file verifies the Euler-characteristic simplification, the
comparison after positive-degree cancellation, both symmetry-order
branches of the production exclusion, the at-most-eleven-component
consequence, and the characteristic certificate. All printed axioms are
among `propext`, `Classical.choice`, and `Quot.sound`. The symmetry
geometry, normalization, tame Riemann--Hurwitz, and Wronskian product
formula remain written arguments. The source contains no admission.

When the spare graph is constant, the [extension argument](apolar-spare-graph.md)
gives $e+3$ marked parameters. The [saturated calculation](apolar-saturated-wronskian.md)
then gives the same degree and component-count bounds on the production fields.
In fact the component-count bound alone holds for every $p\ge 2^{79}$, since
the saturated argument has $q\le2$, even more marked parameters, and only
needs the characteristic inequality (6) in the range of degrees being excluded.
The stronger genus estimates there retain their stated characteristic hypothesis.

The bound permits one irreducible component of degree `l`, and therefore
leaves all six values of `t` open. It is independent of the affine-line
packing theorem: there is no assumption of four collinear decoder points.
The trace/dlog identities obtained by taking the norm of
`W^3 A=S E` reproduce
`product_marked f(tau,X) * f(a,b,X) = constant * A^l`; they supply no
additional exclusion without another input.
