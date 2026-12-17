# One shared companion degree raises the P2 quarter floor

[Separating the conditioning cases through nine heads](received-line-nine-head-quarter.md)
raises the verified safety endpoint by another 23,708 errors.

Lean proves MCA safety through **531,840,292 errors**, at tolerance
`2^-128`, on every injective length-`2^30` grid of dimension `2^28`, at
every positive interleaving width. The field cardinality must be at least
`2^159` and its characteristic greater than **1,521,659,501,752**. The
literal second prime `2^30*(2^129+13)+1` satisfies both guards.

On every smooth domain in that prime, the actual first-failure answer lies in
**[531,840,293, 553,648,129]**. This adds **218,419** safe errors to the
[cofactor theorem](received-line-cofactor-quarter.md). The scalar cap
is **2,147,482,914**, with **734** below the budget `2^31`. The [written first-failure floor](integer-head-occupancy.md)
of **536,030,001** remains **4,189,708** errors higher.
The exact threshold remains open.
The newer [BLS-field MCA counts](shifted-cubic-mca.md) have a larger field
hypothesis and do not supersede this P2 bound.

## The allocation used in the numerical theorem

Write `l` for the actual primary value degree. A disjoint assignment of
residual labels to distinct irreducible factors retains all scalar-content
exceptions and all primary multiplicities. Small assignments, including
linear factors, cost at most `L` per factor. For large assignments the
factor divides the same companion surface. Consequently their *actual*
plane degrees `m_f` satisfy

$$
 \sum_{\text{large }f}m_f\le s_2,
 \qquad \sum_f b_f\le l.
$$

For each possible `l`, the certificate supplies nonnegative integer prices
`alpha` and `beta`, with `beta >= L`. Every large factor has the certified
bound `labels_f <= alpha*m_f + beta*b_f`. Thus the whole residual family
costs at most `s_1 + alpha*s_2 + beta*l`. No factor is charged a separate
copy of the companion degree. The primary need not be square-free.

For fixed jet parameters the unrounded section-price numerator is affine
in `m_f`. The checked endpoint inequalities at `b_f` and `s_2`, together
with the low-plane fallback and characteristic guard, bound the entire
interval. The proof therefore covers actual plane degrees smaller than
the chosen jet threshold, as well as every parent value degree from zero
to the primary cap. The all-degree fallback is retained explicitly.

The finite certificate checks **8,589 nonlinear rows**. Exact replay also
checks **32,493 interior and boundary prices**, independently evaluates the
supporting slopes and quotients, and encounters **2,081 negative parent
defects**. Those defects are truncated in the order proved by the cofactor
theorem. Independent-factor proportional pricing at the same choices gives
`2279934961`; even integral value-degree partitioning gives `2265944528`.
Both exceed `2^31`, so the shared companion degree is essential to this
certificate.

## A stronger shared loss, proved separately

For a nonzero original-coordinate surface define the signed loss

$$
 D_e(P)=\operatorname{wt}_d(P)+e\deg_Y(P)
       -\sum_x\operatorname{ord}_x P.
$$

Let `Q` be nonzero and `S` a set of pairwise nonassociated irreducible
positive-value-degree divisors. Suppose `Q` has plane degree at most `s`,
each selected factor has plane degree at most `m`, and each has a family
`G_f` of distinct scalar labels carrying degree-at-most-`d` sections with
at most `e` errors. Require the strict cutoff

$$
 |G_f|>\deg_Y(f)s+\deg_Y(Q)m.
$$

The new theorem proves, over arbitrary fields and without a characteristic
restriction,

$$
 \boxed{\sum_{f\in S}\max(0,D_e(f))\le\max(0,D_e(Q)).}
$$

Here the weights, orders and degrees are those of the actual polynomials;
no square-free or coordinate-content hypothesis is present. The families
need not have disjoint scalar labels for this theorem.

The proof first handles a selected factor with nonnegative loss. For any
divisor `H` of `Q`, extract every copy of that factor from `H`. A resultant
selects a section outside the remaining cofactor, whose received-line
order is at most its weight plus its value degree times `e`. The extracted
copies also have nonnegative loss. Hence **every divisor of Q has
nonnegative loss**. Additivity and the distinct-factor product then give
the displayed budget. If no selected factor has nonnegative loss, its left
side is zero. A further theorem proves that a negative signed parent loss
permits at most one large component; two distinct large families would force
nonnegative loss for every divisor, including the parent.

The large-family hypothesis is necessary. With six sites, `d=1`, `e=0`,
received pair `(X,1)`, and factors `Y-X-Z` and `Y-X-Z^2`, the respective
losses are `-5` and `1`; their product has loss `-4`. The second factor has
valid zero-error sections only at `Z=0,1`, below the required cutoff. Omitting
that guard would assert `1 <= 0`.

## Sharing the resulting tangent-height charge

For each nonlinear factor put

$$
 A=(2b-2)W-b(b-1)d,\quad G=(2b-2)m-b(b-1),\quad R=W+eb,
 \quad \delta=\max(0,D_e(f)).
$$

For any supporting slope `a<b`, the actual retained polynomial sections
have total tangent-denominator height at most

$$
 2\bigl(A+n(a(a+1)+1)-2aR\bigr)_+G+2Wm+4aG\delta.
$$

This is a kernel-checked consequence of the existing received-line
height theorem. Sections retained here satisfy its nonvanishing leading
coefficient and discriminant conditions. All natural-subtraction boundary
cases are included. Summing the inequality charges the loss-dependent term
only once:

$$
 \sum_f 4a_fG_f\delta_f
 \le \bigl(\max_f4a_fG_f\bigr)\max(0,D_e(Q)).
$$

**This stronger shared-loss/height allocation is not used in the numerical
531,840,292 result.** Its remaining integration task is to retain actual
weights and losses for the same factor set while pricing the height bases,
companion degrees, small assignments, and discarded chart labels together.
Independent maximization of these quantities would forfeit the new saving.

## Checks and boundaries


- [Affine prices](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedPrice.lean),
  [factor allocation](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedAccounting.lean),
  and [unrestricted population](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedPopulation.lean).
- [Shared positive loss](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedLoss.lean)
  and [actual tangent-height consumer](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedHeight.lean).
- [Numerical safety](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedQuarterSafety.lean)
  and [all-smooth first-failure bracket](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedQuarterAnswer.lean).

Run the following commands from the repository root.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedQuarterAnswer ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedHeight
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedPrice.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedAccounting.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedPopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedLoss.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedHeight.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedQuarterSafety.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineSharedQuarterAnswer.lean
python3 scripts/probes/probe_received_line_shared_quarter.py
python3 scripts/probes/probe_received_line_shared_loss.py
```

Every reported axiom is in `{propext, Classical.choice, Quot.sound}`; the
numerical table uses only `propext`. The algebraic replay checks 36 polynomial
families, 144 divisors, 1,494 independently computed local orders, nine
negative-parent cases, and three missing-guard counterexamples. Arithmetic
controls check 18,432 truncated-height inequalities and 21,952 weighted-loss
allocations. These finite tests check the computations. Lean proves the general statements.

At the next error, repairing the same primary scalar degree and minimizing
the plane price over the same finite jet range with `beta=L` gives
`2147484159`, exceeding budget by 511. This is only a recipe boundary.
The test does not exclude other primary or companion shapes, dual prices,
jet ranges, or the stronger shared-loss allocation above. The first-failure upper endpoint is unchanged.
