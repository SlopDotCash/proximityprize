# Bounded opposite signatures extend the quarter-rate MCA ceiling

At length `2^30`, dimension `2^28`, and tolerance `2^-128`, the first MCA
failure is at most **792,723,456 errors** on every smooth coset and at every
positive interleaving width over every finite field whose order satisfies

```
2^254 <= q < 68780724271634431287498827087055125251718281701899335370446535927681171587072.
```

The previous [paired-target theorem](quarter-paired-targets.md) ends at

```
68770345248463737470024803523479887446975366909187226323555075791077513363456.
```

Thus the new interval extends by
`10379023170693817474023563575237804742914792712109046891460136603658223616`.
It improves the previously covered one-error ceiling `792723457` to
`792723456` for additional production field orders. In particular it includes

```
P = 68770345248463817565500601983747279229724825202192197455637953623951404957697
  = 42795890914497571 * 2^200 + 1.
```

The exact verifier proves primality using a complete Lucas certificate and
exhibits an element of exact order `2^30`. This is a smooth production
field. The BLS scalar field was already
inside the previous quarter-rate interval. The BLS bounds are unchanged.

## What changes

The four-anchor construction deliberately overlaps four families of locator
supports. Its old opposite-anchor bound only checked a local difference of
path sums. It did not check whether the actual opposite path sums could belong
to the selected signature palette. We track original and opposite prefixes
simultaneously and discard masks with an opposite leaf outside `[2,5]`.
Restricting the source palette to the same range loses little mass, while
removing most of the previous opposite-intersection estimate.

This is not a disjoint-local-choice construction. The gain comes from a
stronger bound on overlaps of globally constrained families. It does not
assume that opposite translation is a tree automorphism.

## Supports and signatures

Put `m=2^22`, scale the smooth coset to the subgroup, and set `Y=X^m`.
Its image is `V=mu_256`. Reserve the four anchors `mu_4`. All supports `T`
have size 66 in the remaining 252 quotient points. Set

$$
 L_T(Y)=\prod_{t\in T}(Y-t),\qquad c=L_T(0).
$$

For an anchor `a` and primitive 256th root `zeta`, pair inverse relative
exponents `{j,-j}`. The reciprocal tree has root `j=64`, children
`j/2,128-j/2`, and 64 odd leaves. The root occupancy is zero because
`a*zeta^(±64)` is reserved. The two other reserved points are outside the
tree. Every other pair has occupancy 0, 1, or 2. A signature is the vector
of sums of occupancies along the 64 root-to-leaf paths.

Writing `U_j=(1-zeta^j)(1-zeta^-j)` gives `U_(2j)=U_j U_(128-j)` and

$$
 L_T(a)^2=a^{66}c\prod_{j\text{ odd leaf}}U_j^{e_j}.
$$

For fixed `c` and a fixed signature, at most two values of `L_T(a)` occur.
We select `s=1572864=3m/8` signatures per anchor. Four-leaf blocks have
canonical targets `(l,l+t,r,r+v)`, with `t,v` in `{0,1}` and `|l-r|<=1`.
All leaf targets lie in `[2,5]`. A full signature has zero or two unequal
sibling pairs. The sum of targets is therefore even. Internal occupancies
contribute even multiples to this sum, so the number of selected odd
exponents is even. Hence the 66-point support product, and therefore `c`,
belongs to the subgroup of 128 squares in `V`. Translating between the
four anchors preserves this property.

## The coupled-prefix opposite count

Opposite-anchor translation maps the occupancy of a pair represented by `j`
to that of its sibling `128-j`. It fixes the excluded root. At a node let
`A` be its original path sum and `B` its opposite path sum, both including
the current node. If its child occupancies are `x,y`, the prefixes at the
two children become

$$
 (A+x,B+y),\qquad (A+y,B+x).
$$

Let `F_e(A,B;Z)` count choices strictly below this node. Each occupancy `d`
has weight `binom(2,d) Z^d`. At an internal split,

$$
 F_e(A,B;Z)=\sum_{x,y=0}^2\binom2x\binom2y Z^{x+y}
 F_{e_L}(A+x,B+y;Z)F_{e_R}(A+y,B+x;Z).
$$

For a four-leaf block `(l,l+t,r,r+v)`, the leaf occupancies must be
`a,a+t,b,b+v`, where `a=l-A-x` and `b=r-A-y`. Reject values outside
`[0,2]`. The four opposite path sums are exactly

$$
 (B+y+a+t,\ B+y+a,\ B+x+b+v,\ B+x+b).
$$

Retain the term only if all four are in `[2,5]` and the difference of the
two pair minima has absolute value at most one. The latter difference is
`l-r-2(x-y)`. The term has weight

$$
 \binom2x\binom2y\binom2a\binom2{a+t}\binom2b\binom2{b+v}
 Z^{x+y+2a+2b+t+v}.
$$

The coefficient of `Z^66` in `F_e(0,0;Z)` is the new bound `O(e)`.
Every actual intersection with the opposite selected family satisfies these
conditions. The count can still include signatures not selected, which is
harmless for an upper bound. Switching arbitrary children in the source
tree preserves sibling relationships, all path-bound tests, and weights.
Therefore `O(e)` is constant on each signature orbit.

Let `U(e)` count all supports with signature `e`. Retain the previous
quarter-turn bound `Q(e)` by changing one multiplicity. For equal sibling occupancies `d`, replace the
orientation multiplicity `binom(2,d)^2` by `binom(2,d)`. Indeed, writing
the four site indicators as `a,b,c,d`, the source difference is
`a+b-c-d` and the quarter-turn difference is `a+d-b-c`, up to sign.
If the first is zero, the total parity is even. Requiring the second to
have absolute value at most one forces it to be zero, whence `a=c,b=d`.
At an unequal sibling pair keep all orientations. Every selected target
has sibling difference of absolute value at most one, making this a
necessary condition for either quarter-turn intersection.

## Exact population

The verifier deterministically generates candidate orbits, retains only
leaf targets in `[2,5]`, ranks by `4U-2O-4Q`, and takes the first `s`
signatures. Search pruning is only a way to select a family. The proof
requires no optimization or completeness assertion. There are 3,288 selected
orbits, with 1,421,632 signatures having no unequal pair and 151,232 having
two. The final orbit may be partial. Take the lexicographically first
required number of distinct leaf vectors in that orbit. All three counts
are orbit invariant, so the partial choice is sufficient.

| Quantity | Exact integer |
|---|---:|
| `sum U` | 6468781595387238970285576619931410834204 |
| `sum O` | 131137984913629198582763202927759962 |
| `sum Q` | 607800253048587564272050349013062236 |
| `C = 4 sum U - 2 sum O - 4 sum Q` | 25872432904566934272488052751923735567948 |
| `M = ceil(C/128)` | 202128382066929174003812912124404184125 |

Families within an anchor are disjoint. There are two opposite and four
adjacent anchor pairs, so two-term inclusion-exclusion gives at least `C`
distinct supports in the union. At least `M` have a common value of `c`.

The standalone verifier recomputes the entire selected census with ordinary
integer coefficient arrays under `--direct`. It separately checks 2,624
four-leaf prefix tables against all 4,096 assignments of their 12 physical
sites, and 762 configurations of an actual order-32 reciprocal tree against
its geometric opposite transform. Without the new prefix bounds, the new
recursion reproduces the previous opposite count on every retained candidate.
The fast packing uses base `2^128` only below the full root because each half-tree
has 126 physical sites, so no coefficient can carry. The top coefficient is
computed with ordinary integers. These are exact enumeration certificates,
not floating-point estimates or sampled checks. A separate structural control
checks 24 locator identities at the four anchors in the newly certified
production field, then constructs six actual degree-below-256 words on a
length-1024 lift, each with at least 268 agreements. That small lift checks
the algebra. The census above supplies the production population.

## Over-budget labels

Write `B=floor(q/2^128)` and `K=B+14`. The strict cutoff `(M-13)2^128`
ensures `K<=M`. Retain any `K` common-product supports and define

$$
 f_T(Y)=\frac{Y^{66}+c-L_T(Y)}Y.
$$

The leading and constant terms cancel, so these are distinct polynomials
of degree at most 64. For each pair, `f_T-f_T'` vanishes at every point
of `T intersect T'`. If the 252 site multiplicities are `d_j`,

$$
 \sum_{T<T'} |T\cap T'|=\sum_j\binom{d_j}2
 \ge \frac12\left(\frac{(66K)^2}{252}-66K\right).
$$

Suppose each `z` outside `V` gave at most `B` distinct evaluations. At least
14 labels would be lost at each trial. Lost labels are bounded by colliding
pairs. Subtracting the compulsory grid roots from `64 binom(K,2)` yields

$$
 7056(q-256)\le11772K^2+504K.
$$

The verifier checks `11772M+504 < 7056*2^128` and the strict inequality
at `q=2^254`, with `K<=q/2^128+14`. Thus throughout the interval

$$
 11772K^2+504K\le(11772M+504)K<7056(q-256),
$$

a contradiction. There exists `z` outside `V` with more than `B` distinct
labels `-f_T(z)`. This argument uses field cardinality and polynomial root
bounds and works equally for prime and prime-power fields admitting the grid.

## One received pair, correct degrees, and nonjointness

Allocate at most two physical sites per signature per anchor to the
possible locator values. At an assigned site `x` over `a` with locator
value `w`, set `u_x=(a^66+c-w)/a`. On ordinary sites set
`u_x=(Y^66+c)/Y`, and on unused reserved sites set `u_x=0`.
At least `4(m-2s)=m` reserved sites are unused. Choose any `m-1`
of them as the simple roots of a monic polynomial `H`.

Receive

$$
 (R_x,S_x)=\left(\frac{H(x)u_x}{x^m-z},\frac{H(x)}{x^m-z}\right).
$$

For label `lambda=-f_T(z)`, the polynomial

$$
 A_T(X)=H(X)\frac{f_T(X^m)-f_T(z)}{X^m-z}
$$

has degree at most `(m-1)+63m=64m-1=k-1`. It agrees with
`R+lambda S` on the `66m` ordinary sites above `T`, the `m-1`
common zero sites, and an assigned site at an anchor admitting `T`.
These are disjoint and give at least `67m` agreements.

There is no degree-below-`k` explanation `b` of `S` on this support
since `(X^m-z)b-H` would have `67m` distinct roots and degree at most
`65m-1`. It cannot be identically zero, because `H` is nonzero and
has degree below `m`. This is the required nonjointness, with the same
received pair for all the more-than-budget labels. The agreement count is
`67m=281018368`, giving `2^30-67m=792723456` errors.
Scaling `X` transports the construction to every smooth coset. Repeating
the row gives every positive interleaving width. Projection of a joint
explanation to one row would contradict the scalar nonjointness just proved.

## Verification and boundary

- [Exact standalone verifier](../../../scripts/probes/probe_bounded_opposite_palette.py).
- [Lean arithmetic and field certificate](../../../ArkLib/Research/ProximityGap/Frontier/BoundedOppositePalette.lean).

```sh
python3 -B scripts/probes/probe_bounded_opposite_palette.py --direct
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReservedCollisionBudget ArkLib.Research.ProximityGap.Support.BinaryPower
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/BoundedOppositePalette.lean
```

The Python certificate is self-contained and uses explicit exceptions for
failed checks. Its prime certificate uses complete factorizations of `P-1`
and recursive Lucas witnesses, not a probable-prime test. An exact root is

```
32494020437481500026347507220901662743653608395321430528203793778904914120209.
```

Lean covers the new prefix identity, numerical population implications,
collision-budget consequence, prime certificate, primitive root, and the
field-uniform nonjointness obstruction from polynomial degrees and roots.
The selection census, its interpretation as actual locator supports, and
the final received-pair construction remain an exact external certificate
and written mathematical proof, not an end-to-end Lean theorem. The exact prize thresholds remain open.
