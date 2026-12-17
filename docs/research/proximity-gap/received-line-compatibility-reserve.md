# Compatibility reserves for repeated cofactors

[Integer occupancy](received-line-integer-occupancy-reserve.md) raises
the quarter-rate endpoint to 531,935,000 safe errors.

The new operational Lean theorem proves P2 quarter-rate MCA safety through
**531,865,250 errors**, at length `2^30`, dimension `2^28`, tolerance `2^-128`,
and every positive interleaving width. The actual smooth-domain first-failure
interval is **[531,865,251, 553,648,129]**. This improves the preceding Lean endpoint
[531,864,000](received-line-nine-head-quarter.md) by **1,250**. It remains **4,164,750** below the stronger written
first-failure floor of 536,030,001 obtained with the quotient method.

The gain uses compatibility of actual sections with a repeated cofactor.
The number of conditioned heads remains nine. It does not assume a squarefree
parent or cofactor, a nonzero cofactor discriminant, or simple specialized roots.

## The missing-contact charge

Use coordinate `X`, scalar `Z`, and value `Y`. Let `H` be a nonzero trivariate
polynomial, `b = deg_Y H`, and `W` its `(1,0,d)` weight. On an injective domain
of `n` sites, write `r_i` for its actual mixed order along the received line
`X=x_i, Y=u_i+Zv_i`. Put

```
R = sum_i r_i
loss(H) = W + e*b - R.
```

Suppose a polynomial section `(z,q)` has `deg q <= d`, at most `e` errors, and
`H(X,z,q(X)) != 0`. Let `E` be its error set. The refined witness inequality is

```
R + sum_{i in E} max(0,b-r_i) <= W + |E|*b <= W + e*b.       (1)
```

Indeed the restriction is divisible by `(X-x_i)^r_i` on agreements and by
`(X-x_i)^max(0,r_i-b)` on errors. The factors for distinct sites are coprime,
so their degrees sum to at most the restriction degree, which is at most `W`.
Add `|E|*b` and use
`max(0,r-b)+b = r+max(0,b-r)`. This proves (1), including coordinate content
and orders larger than `b`. The formal proof also proves that scalar
specialization can only increase the original mixed order.

At zero signed loss, (1) forces every disagreement into `r_i >= b`.
When `b>0`, the older witness inequality applied with the actual error count
also forces `|E|=e`: otherwise `R=W+eb <= W+|E|b` is impossible.
Thus the error budget is exhausted and the error sets lie in the saturated
contact set. These are proved as `error_contact_le_loss` and
`zero_loss_error_count`.

## Three sections force a reserve

For three labels and sections define

```
D(X) = (z1-z0)*(q2-q0) - (z2-z0)*(q1-q0).
```

If `D != 0`, its degree is at most `d`. Every common agreement site is a root
of `D`, so there are at most `d` such sites. Put `a_i=max(0,b-r_i)`. Outside
that common agreement set, at least one of the three sections errs. Therefore

```
sum_i a_i <= b*d + sum_{j=0}^2 sum_{i in E_j} a_i
          <= b*d + 3*loss(H).
```

Since `n*b <= R+sum_i a_i`, substitution of `R=W+eb-loss(H)` gives

```
b*(n-e-d) <= W + 2*loss(H).                                (2)
```

`triple_reserve` proves (2) for arbitrary repeated cofactors. The stronger
zero-loss root-partition statement `zero_loss_low_contact_card` says that
**at most `d` sites have `r_i<b`**: all those sites are common agreements and
hence roots of `D`.

For value-linear `H`, zero loss consequently requires `W>=n-e-d`.
At the new production parameters, a weight-`d` linear cofactor must pay at
least **2,502,832** units of signed loss. More generally, if `deg_Y H=a` and
`weight(H)=a*d`, (2) gives `2*loss(H)>=a*5,005,664`. Repeated copies pay with
their full multiplicity.

## The three sections are constructed

Let `f` be irreducible, of value degree `b_f>=2` and scalar/value total degree
at most `m`. Let its actual selected section family be `G`. If `f` does not
divide `H`, with total degree at most `s_H`, the established resultant theorem
bounds sections lying in both by

```
B_H = b_f*s_H + deg_Y(H)*m - b_f*deg_Y(H).
```

If `|G|>B_H+m`, more than `m` sections avoid `H`. They cannot all lie on one
polynomial affine line: its monic equation has value degree one and total
degree one, and the same resultant theorem would imply `f` divides it.
Choose two distinct labels and a third off their secant. Their determinant
is nonzero. `avoiding_triple` performs this construction;
`large_family_reserve` applies (2). There is no assumed supply of witnesses.

For a parent `Q`, extract **all** copies `Q=f^a H`. The production cutoff
already in use, `|G|>b_f*s_Q+deg_Y(Q)*m`, is sufficient for `B_H+m<|G|`;
there is no increased population cutoff.

Repeated copies of `f` require a separate step because they cannot be avoided
by its sections. The prior full-discriminant theorem gives

```
2*loss(f) >= b_f*(2e+d-n),       weight(f) >= b_f*d.
```

Under `2n<=3(e+d)`, these imply (2) for `f` itself. Weight and signed loss are
additive on nonzero products and scale exactly on powers. Consequently
`factor_charge` proves, for the actual factor of an arbitrary parent,

```
weight(f) + 2*loss(f) + (deg_Y Q-b_f)*(n-e-d)
    <= weight(Q) + 2*loss(Q).                              (3)
```

Only the discriminant step requires characteristic not dividing `b_f`.
The compatibility and witness-selection theorems themselves have no
characteristic restriction.

## Operational allocation

For a parent of value degree `l`, weight cap `Wq`, and contact lower bound
`Rq`, let `T=max(0,Wq+e*l-Rq)`, `t=n-e`, and for a factor of degree `b` set

```
Wbar = Wq-(l-b)*d
S = (l-b)*(t-2d)
k = floor(S/4).
```

The numerical cover checks `(l-b)*d+k<=Wq`. Split by actual factor weight:

* At weight at most `Wbar-k`, use the original cofactor contact estimate with
  that smaller weight cap and loss cap `T`.
* Above `Wbar-k`, (3) gives the smaller natural loss cap
  `max(0,T-floor((S-k)/2))`, retaining weight cap `Wbar`.

Both branches use the existing fixed-Hasse section theorem and share one
companion plane-degree budget. `ReceivedLineCompatibilityPopulation.badCount_le`
constructs the heads, surfaces, actual sections and assignments. Its hypotheses
are numerical tables, rate inequalities, and the characteristic guard.

The final exact certificate has 11,560 nonlinear factor rows and checks both
branches, for **23,120 branch rows**. Its scalar cap is **2,146,935,536**, against
budget `2^31=2,147,483,648`, leaving **548,112**. The peak is the five-head case
with actual parent degree 48. The universal safety theorem assumes field
cardinality at least `2^159` and characteristic greater than
**1,521,589,419,688**. The named
`P2 = 2^30*(2^129+13)+1` satisfies both guards.

An independent exact replay checks 93,142 direct price and interval controls.
Without the compatibility split, 28 rows fail the *same* allocation. In the
active `(p,l,b)=(5,48,33)` row, the old numerator ceiling is 346861776 while
its allocation is 345040146. This comparison concerns that certificate;
it is not an impossibility theorem for all older parameter choices.

## Boundary cases and remaining obstacles

The unrestricted positive-loss assertion for all value-linear factors remains
false. `H=Y-X^(n-e)` with `u_i=x_i^(n-e),v_i=0` has loss zero when `d<=n-e`.
Its powers also have zero loss. This does not contradict (2): its weight is
`n-e`, above the excluded range. It is not an MCA failure family.

The coefficient two in (2) is sharp with only three avoiding noncollinear
sections. Over the rationals take `n=3,d=0,e=1`, labels `0,1,2`, constant
sections `0,0,1`, and received affine functions at the three sites
`0`, `Z/2`, and `Z-1`. Each section errs exactly once. For `H=(Y-2)^a`, all
three restrictions are nonzero, every received-line order is zero, weight is
zero, and loss is `a`. Thus both sides of (2) equal `2a` for every `a>=1`.
These identities also hold in every characteristic other than two. They do
not give a large nonlinear production family; improving the factor-two
constant would require using more than this three-section information.

Noncollinearity is essential: use labels `0,1,3`, sections `q_z=z`, the received
line `Y=Z` at all sites, and `H=Y-2`. All three sections avoid `H` and have no
errors, but weight and loss are zero while `n-e-d=n>0` for `d=0`.

The theory applies to half rate under the displayed range condition, but the
current numerical split does **not** improve half. There `d=2^29-1` and the
relevant `t<2d`, so `S` truncates to zero. For a weight-`d` linear factor,
(2) then follows already from nonnegative loss. Rich-head restrictions or
additional compatibility information are still needed there.

Exact search controls rejected the fixed order-27 recipe at 531865450 and
531866000, and the tested order-28 recipe at 531900000. These are failures of
those choices, not upper bounds or refutations of the general method. The
written P2 quarter result remains stronger than this formal endpoint.

## Sources and reproduction

The original input is the cofactor witness/resultant pipeline in
`ReceivedLineCofactorSelection`, the full-discriminant loss theorem in
`ReceivedLineComponentLoss`, and the existing shared-degree/fixed-Hasse
population machinery. The new content is the missing-contact term, actual
noncollinear witness selection, repeated-factor charge (3), and its operational
weight split. Existing root bounds, resultant bounds, charts and section caps
are reused without changes to their sources.

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCompatibilityReserve.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCompatibilityBudget.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCompatibilityPopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCompatibilityQuarterCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCompatibilityQuarterSafety.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCompatibilityQuarterAnswer.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineCompatibilityQuarterAnswer
python3 scripts/probes/probe_received_line_compatibility.py
python3 scripts/probes/probe_received_line_compatibility_quarter.py
```

The JSON supplies finite choices only. Kernel reduction checks the complete
cover. The Python replay uses integer arithmetic independently. The algebra
probe directly computes 144 rational polynomial/cofactor cases, plus seven
sharp repeated-power examples and the noncollinearity counterexample. Both
probes cap address space at 4 GiB. No small-field pattern is extrapolated to
P2.
