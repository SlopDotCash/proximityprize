# Charging the actual power of the received value in second-order interpolation

[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/ColumnBudgetMca.lean)

For every injective grid of length $n=2^{30}$ over a prime field of order at
least the BLS12-381 scalar prime, the following **closed safe error counts**
hold at tolerance $2^{-128}$. Smoothness enters only when adding a failure
witness. The first possible failing integer is one larger.

| Rate | Previous safe count | New safe count | Increase |
|---|---:|---:|---:|
| 1/4 | 572,154,166 | 574,553,030 | 2,398,864 |
| 1/8 | 735,539,095 | 737,616,470 | 2,077,375 |
| 1/16 | 844,696,437 | 846,304,254 | 1,607,817 |

## Counting the scalar coefficients

A received line has the form $u+z w$. At total jet degree $t$, a source
monomial with derivative exponents $(a,b)$ contains $Y_0^{t-a-b}$.
Substitution at a site can increase the scalar degree by at most $t-a-b$.
Allow its coefficient to have degree at most $H-(t-a-b)$. The local
equations then have degree at most $H$. This uses the library's
[column-dependent height theorem](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/ColumnHeight.lean).

Write $c_t$ for the number of pairs with $a+b\le t$ and $a+2b\le W$.
Each pair contributes once to $c_i$ for each $a+b\le i<t$. The total
cost over pairs at fixed $t$ is therefore $\sum_{i<t}c_i$.
With $D=k-1$, agreement $A$, and multiplicity $m$, the number of
admissible powers of the location variable is $(mA-Dt)_+$. For $v\le H$
the following inequality suffices.

$$
 nr(H+1) <
 \sum_{t=0}^v (mA-Dt)_+
       \left(c_t(H+1)-\sum_{i<t}c_i\right).
$$

Here $r$ is the upper bound on local rank from
[the origin blocks](../../../ArkLib/Research/ProximityGap/Frontier/SecondOrderOriginBlocks.lean).
The left side pays for all $nr$ independent equations.
The proof of `enough_slots` injects the counted columns into the allowed
support. Extra columns can only help.

| Rate | $A$ | $m$ | $W$ | $v$ | $r$ | $H$ | Surplus of scalar coefficients |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/4 | 499,188,794 | 36 | 21 | 66 | 53,456 | 2,460 | 99,248,599 |
| 1/8 | 336,125,354 | 37 | 27 | 92 | 82,776 | 2,274 | 833,294,000 |
| 1/16 | 227,437,570 | 35 | 31 | 118 | 90,579 | 2,947 | 529,233,340 |

## From scalar coefficients to the prize

For the same three profiles the earlier height estimate
$\lfloor nrv/(N-nr)\rfloor$, with $N$ the enumerated source count, would
give 8,602, 7,852 and 10,014. The savings allow the
[tiered chain bound](../../../ArkLib/Research/ProximityGap/Frontier/SharpMixedChain.lean)
to fit the BLS budget. At most $\lfloor W/2\rfloor$ stages pay the cubic
cost and all remaining stages pay at most quadratic cost. At degree $t$
we use $J_t=1+2k(t-1)$ in the charge $C_3J_t^3+C_2tJ_t^2$.
Replacing $J_t$ by $2kt$ at the earlier profiles had left an additional
61,550, 44,902 and 24,183 safe counts out of reach.

`counts` evaluates the finite inequalities in the kernel. `recover` bounds
the exceptional set of line scalars and `safety` converts that bound to
the prize error. `production` puts the safety result together with the
padded failure construction. These are intervals. They leave open where
failure first occurs within each interval.
