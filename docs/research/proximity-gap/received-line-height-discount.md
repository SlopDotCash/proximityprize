# Multiplicative received-line loss and a discriminant height discount

The new bound on tangent denominators uses the order of the interpolant
along the received line at each coordinate. The [factor estimate](received-line-factor-height.md)
and [production certificate](received-line-quarter-safety.md) apply this
bound at the second benchmark prime.

## Actual local order and aggregate loss

`ReceivedLineNewtonLoss.order` is the total vanishing order of a nonzero
polynomial `P(X,Y)` at `(x,y)`. A diagonal substitution records the powers of
both local variables without allowing terms of equal total degree to cancel.
`order_ge_iff` identifies this order with the existing mixed Hasse condition
`biMultGE`; `order_mul` proves exact additivity under multiplication.

The results hold over any commutative integral domain, including `K[Z]`.
For a finite family of sites whose coordinate differences are units, put

```
L_d(P) = (n-d)*degY(P) + wt_d(P) - sum_i order(P, x_i, y_i).
```

This expression is integer-valued: subtraction is not truncated.
`weightedLoss_nonneg` and `weightedLoss_mul` prove nonnegativity and exact
additivity. Thus every nonzero divisor inherits a loss budget. If `P | Q`,
`Q ≠ 0`, `d ≤ n`, `degY(Q) ≤ v`, `wt_d(Q) ≤ W`, and the total order of `Q`
is at least `R`, `factor_order_budget` proves

```
sum_i order(P, x_i, y_i) ≥ (n-d)*degY(P) + wt_d(P) - ((n-d)*v + W - R).
```

The theorem permits repeated factors and factors of value degree zero.
`order_le_value_degree` separately proves that a nonzero coordinate fiber
forces the local order to be at most `degY(P)`; it does not assume this for
arbitrary factors with vanishing fibers.

## From local orders to actual heights

`ReceivedLineDiscriminantDiscount` combines these actual orders with the
existing `PrimeHDQuadraticDiscriminant` Newton/discriminant divisibility
theorem. For value degree `b ≥ 2` and local order `r`, the forced vertical
discriminant exponent is

```
D_b(r) = r*(r-1)                         if r ≤ b,
         (2*b-2)*r - b*(b-1)             otherwise.
```

Every squarefree divisor of a nonzero discriminant can retain at most one
copy of each vertical factor. `squarefree_divisor_degree` proves the degree
saving `sum_i (D_b(r_i)-1)`, with each subtraction in natural numbers.
The separate mass inequality supplies an integer quadratic lower bound
when all local orders are at most `b`; its hypotheses are explicit.

`ReceivedLineHeightDiscount.total_denominator_height_le_of_received_lines`
applies this saving to actual reduced tangent denominators. Its quantified
objects and hypotheses are:

* an infinite field `K` and an irreducible `F(X,Z,Y)` of value degree `b ≥ 2`;
* support bounds `i+j ≤ m` and `k+j*d ≤ W` for every nonzero `X^k Z^i Y^j`
  coefficient;
* the original characteristic guard: every positive integer at most
  `max(A,b)` remains nonzero in `K`;
* any finite set `T` of coordinate points and any received rows `u,v : K → K`;
* any finite set `S` of distinct scalar sections `q_z(X)` satisfying
  `F(X,z,q_z(X)) = 0` and nonvanishing specialized leading coefficient times
  discriminant. The height lemma does not require a bound on `deg(q_z)`.

Define

```
A = (2*b-2)*W - b*(b-1)*d,
G = (2*b-2)*m - b*(b-1),
r_x = order of F at X=x, Y=u(x)+Z*v(x), over the coefficient domain K[Z],
E = sum_(x in T) (D_b(r_x)-1).
```

Then the formal theorem proves

```
sum_(z in S) degree(reduced tangent denominator at q_z)
    ≤ 2*(A-E)*G + 2*W*m.
```

All these displayed height subtractions are natural-number subtraction, as
in the original bound. No height saving, local multiplicity, or vertical
divisibility is assumed in this final received-line theorem: each is derived
from the actual polynomial. Its proof adapts
`CoordinateChartAndHeightSum.total_denominator_height_le`, retaining the two
regular logarithmic derivations, coprime anchors, and section specialization.
It reduces the coordinate-degree allowance for the squarefree discriminant
factor in both second-resultant estimates from `A` to `A-E`.

## Verification and limits

`probe_received_line_newton.py` uses exact arithmetic. It checks 49
product/aggregate cases (including coordinate content and repeated factors),
300 local-order cases in characteristics 2, 3, 5, and 7, ten quadratic
discriminant families, and controls showing why nonzero discriminants and
squarefreeness are required. Its actual section example

```
F = (Y-Z)^2 - X^2*((X-1)^2-Z),    q_0 = X*(X-1)
```

has local order two at the received line `X=0,Y=Z`, discount `E=1`, and a
genuine tangent pole. The old bound is 32, the new bound 28, and the actual
reduced denominator has degree one. These computations support the general
Lean proofs; they are not promoted to proof certificates.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineNewtonLoss.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineDiscriminantDiscount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineHeightDiscount.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineNewtonLoss ArkLib.Research.ProximityGap.Frontier.ReceivedLineDiscriminantDiscount ArkLib.Research.ProximityGap.Frontier.ReceivedLineHeightDiscount
python3 scripts/probes/probe_received_line_newton.py
```

The printed theorem axioms are confined to `propext`, `Classical.choice`, and
`Quot.sound`.

The [production proof](received-line-quarter-safety.md) extends the base
field, transports the local orders through the common Möbius chart and
checks the weighted degree allocation including exceptional cases.
