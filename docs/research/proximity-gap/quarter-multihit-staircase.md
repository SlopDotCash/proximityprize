# Two extra agreements at quarter rate, and a field-size staircase

At length **2^30**, dimension **2^28**, and tolerance **2^-128**, the
first line-MCA failure is at most **792,723,455 errors** on every smooth
coset, at every positive interleaving width, over every finite field admitting
that domain and satisfying

```
2^254 <= q <
34139637968562887330542428132017158847831967947978157083548567206281900720128.
```

This interval contains the certified prime

```
p = 18163 * 2^240 + 1
  = 32091243237569794578221432505993629002974590018951867136362733434077852991489.
```

It improves the documented one-extra-agreement ceiling 792,723,456 on
this production interval. **It does not include BLS** and does not solve
the full prize. The construction uses the existing reciprocal signature
family with a new multiple-hit allocation. The reciprocal restrictions
are unchanged.

## A quantitative family of actual failure witnesses

Put `m=2^22`, `n=256m`, `k=64m`, and normalize the smooth domain to the
subgroup. The map `Y=X^m` has image `V=mu_256`, with exactly `m` sites in
each fibre. Reserve the four quotient anchors `mu_4`. Select supports
`T subset V\mu_4` of size 66. Write

```
L_T(Y) = product_(t in T) (Y-t),       c = L_T(0).
```

The three-block palette of [quarter-padded-anchor.md](quarter-padded-anchor.md)
uses 64 reciprocal leaf targets, with each sibling pair equal and each
entry either 3 or 4. Thus there are exactly `2^32` labelled signatures.
For a signature `e` write `U(e)` for its physical support count, `O(e)`
for the opposite-anchor intersection upper bound, and `Q(e)` for either
quarter-turn intersection upper bound. The independent replay below checks
all 26,796 tree-symmetry orbit representatives, not only the retained ones.

Select `s` signatures at each anchor, in descending order of
`4U(e)-2O(e)-4Q(e)`. Ties use the full integer tuple and canonical signature
as in the verifier. A partial last orbit means its lexicographically first
required number of distinct leaf vectors. The counts are orbit invariant.
Let `C(s)` be the sum of these scores, with each selected labelled signature
counted once. Two-term inclusion-exclusion over the four anchors gives at
least `C(s)` different supports by subtracting two opposite and four
adjacent pair counts. The signature classes within one anchor are disjoint.

Every selected signature has even leaf sum. Internal tree occupancies
contribute even multiples to this sum, so the number of odd exponents in
`T` is even. Consequently `c` takes at most 128 values in the entire union,
including after translating between anchors. One product class contains at
least

```
M(s) = ceil(C(s)/128)
```

distinct supports. At any anchor `a`, fixing `c` and its signature gives
at most two values of `L_T(a)`. Indeed, with `zeta` primitive, put
`U_j=(1-zeta^j)(1-zeta^-j)`. Then `U_(2j)=U_j U_(128-j)` and

```
L_T(a)^2 = a^66 c product_(odd leaves j) U_j^(e_j).
```

No assertion of injectivity of this signature map is needed.

Allocate **g sites** per possible locator value. Each
anchor uses at most `2gs` sites, and the four anchors leave enough common
zeros whenever

```
2gs <= m,             4(m-2gs) >= m-1.                 (1)
```

Thus the largest gain allowed by this sufficient allocation is
`floor((3m+1)/(8s))`. The integer inequalities in (1) ensure enough disjoint physical sites.

## Exact counts and field bounds

For `g=2` take `s=786432=3m/16`. The 1,174 retained orbits, including a
possible partial last orbit, give

```
C(s) = 12841904502772399841556365557730417883436,
M(s) =   100327378927909373762159105919768889715.
```

The strict cutoff in the first paragraph is `(M(s)-127)*2^128`.

There is also a staircase over smaller sponsor fields. In each row assume
`2^200 <= q <= 2^b`, and that the supplied smooth domain exists. The row
selects the smallest `s` in this particular ordered palette with
`C(s) >= 128(2^(b-128)+128)`. This is a sufficient family selection, not
an optimality theorem over signatures, constructions, or received pairs.

| b | Signatures per anchor s | Extra agreements g | First MCA failure at most |
|---:|---:|---:|---:|
| 246 | 1,345 | 1,169 | **792,722,288** |
| 247 | 2,876 | 546 | **792,722,911** |
| 248 | 6,217 | 252 | **792,723,205** |
| 249 | 13,380 | 117 | **792,723,340** |
| 250 | 28,825 | 54 | **792,723,403** |
| 251 | 62,492 | 25 | **792,723,432** |
| 252 | 136,256 | 11 | **792,723,446** |
| 253 | 297,202 | 5 | **792,723,452** |
| 254 | 651,800 | 2 | **792,723,455** |
| 255 | 1,438,525 | 1 | 792,723,456 |

The lower limit `2^200` is only a convenient uniform condition for the
collision argument. The next argument proves the claim throughout each indicated field interval.

## Turning supports into distinct bad scalars

Put `B=floor(q/2^128)` and `K=B+128`. The strict cutoff above, or the
appropriate staircase population inequality, gives `K<=M(s)`. Retain `K`
common-product supports. Their distinct polynomials

```
f_T(Y) = (Y^66+c-L_T(Y))/Y
```

have degree at most 64. Both the leading and constant coefficients cancel.
At a point `z` outside `V`, regard `-f_T(z)` as the proposed scalar.
A collision of two different polynomials has at most 64 roots. The loss
of distinct scalar values at a trial point is no greater than the number
of colliding unordered pairs. If every trial gave at most `B` values, then

```
128(q-256) <= 64 binomial(K,2).                         (2)
```

But `B>=2^72>=128`, `B<2^128`, and `K<=2B`. Also

```
q-B^2 >= B(2^128-B) >= B > 256.
```

Therefore `64 binomial(K,2) < 32K^2 <= 128B^2 < 128(q-256)`,
contradicting (2). Some single `z outside V` gives more than `B` different
scalars. This proof uses only field cardinality and polynomial root bounds.
It does not count supports, formal derivative vectors, or orientations as
though they were already distinct scalars.

## One received pair, the degree bound, and the same-support condition

At an allocated site `x` over anchor `a` belonging to locator value `w`,
set `u_x=(a^66+c-w)/a`. On ordinary sites set `u_x=(Y^66+c)/Y`, and on
unused anchor sites set `u_x=0`. By (1), choose `m-1` unused reserved
sites and let `H` be their monic locator. These roots are disjoint from
every ordinary support and from every allocated slot.

Receive the fixed pair

```
R_x = H(x) u_x/(x^m-z),         S_x = H(x)/(x^m-z).
```

For the scalar `lambda=-f_T(z)`, use

```
A_T(X) = H(X) (f_T(X^m)-f_T(z))/(X^m-z).
```

This is a polynomial of degree at most `(m-1)+63m=k-1`. It agrees
with `R+lambda S` on all `66m` ordinary sites above `T`, the `m-1`
common zero sites, and at least `g` allocated sites at an anchor admitting
`T`. The three sets are disjoint. There are at least

```
67m-1+g
```

agreements, giving `189m+1-g=792723457-g` errors.

On this very agreement support, a degree-below-`k` explanation `b` of `S`
would make `(X^m-z)b-H` vanish at all those sites. This polynomial has
degree at most `65m-1`, strictly below the support size. Hence it would be
zero. This contradicts the fact that `H` is nonzero of degree below `m`, whereas a
nonzero multiple of `X^m-z` has degree at least `m`. Thus even the second
row has no low-degree explanation on the support, which proves nonjointness.
This works for every one of the more-than-budget distinct scalars of the
same received pair. A coset is handled by scaling `X`. Repeating the row
handles every positive width, since a joint explanation would project to
one in the scalar coordinate.

## Reproducible certificate and proof boundary

```
python3 -B scripts/probes/probe_quarter_multihit_staircase.py --direct
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterMultiHitStaircase.lean
```

The new Python verifier uses only the standard library and explicit errors.
It recomputes the entire finite palette, checks canonical orbit weights,
and independently replays **all 26,796 representatives** using ordinary
integer coefficient arrays. The packed pass has no carries because every
strict half-tree uses only 126 physical sites and its coefficients are
bounded by `2^126<2^128`. The full-root convolution is unpacked. It checks
all 16,384 physical assignments in a four-leaf block against the local
intersection formulas. A full Lucas certificate proves the displayed
production prime, with `p-1=2^240*41*443`, and base 3 has full order. The
explicit element

```
17828332525811731281341590916880011158976609918016630039154269454799258757283
```

has exact order `2^30`. Eight actual words over this prime are constructed
on a length-2048 control grid, with degree below 512 and at least 537
agreements. This shorter control checks the formulas. The production
population and threshold come from the census and uniform proof above.

The population interpretation and final assembly remain a written proof
with an exact executable certificate. They are not an end-to-end Lean
threshold theorem. The companion Lean file verifies the finite arithmetic,
prime and primitive-root certificate, and the same-support degree
obstruction.

The [BLS quarter-rate upper bound](bounded-opposite-palette.md) remains 792,723,456. A different common
family, a larger palette at the two-hit budget, or an additional algebraic
relation is still needed there. The eighth-rate endpoint is unchanged.

The [companion Lean file](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMultiHitStaircase.lean)
also proves the over-budget evaluation implication from explicit finite
support hypotheses. All nine printed axiom sets are contained in
`{propext, Classical.choice, Quot.sound}`.
