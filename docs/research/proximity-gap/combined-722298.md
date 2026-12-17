# A half-rate list bound through 351,443,841 errors

Let $n=2^{30}$ and $k=2^{29}$. For every prime at least the BLS12-381
scalar prime, every injective grid of length $n$, and every positive
finite interleaving width, any received word has at most
$\lfloor p/2^{128}\rfloor$ list members with at least **722,297,983
joint agreements**. Hence the first list failure is at least
**351,443,842**, an improvement of **51,017** over the
[previous bound](combined-722349.md). The exact threshold remains open.

The proof uses written geometry with exact arithmetic. The [Lean
module](../../../ArkLib/Research/ProximityGap/Frontier/HalfListMarkedComparison.lean)
checks the case split from the degree inequalities, a marked-set cost
estimate and the limiting numerical comparison. No conclusion about the
nonjoint MCA event follows from this list calculation.

## Reduction and case accounting

Pack the columns with independent indeterminates as in the
[residual construction](residual-synthesis.md). Equality of packed
values at a site is equivalent to equality in every column. The packing
also preserves distinctness. An overflowing list at the stated marking
would exceed the budget at 722 million hits. Residual synthesis gives
one primitive irreducible fourth-order equation $H$ with at least

$$
 R=146759943553630590310599705471681762236
$$

distinct regular trajectories. The nonzero evaluated last partial and
independent Taylor tail hypotheses are those of that construction.
Each trajectory still has its original agreements. For any comparison
at a smaller marking, choose that many from its agreement set. This
uses no hypothesis about the new order or overlap of the selected sets.

Let $q$ be the equation's last jet degree, $w$ its derivative weight
and $d$ its total jet degree. There are 268 candidate triples.
The [exact replay](../../../scripts/probes/fourth_order_lists/combined_722298.py)
checks that the explicit ranges agree with the inherited inventory,
then assigns each triple to exactly one row of the table below.

| Triples | Number | Hits used | Argument |
|---|---:|---:|---|
| Above one of the six relaxed degree cuts | 172 | 722,283,000 | [Common sources](initial-degree-bridge.md) |
| Boundary at weights 8–11 | 14 | 722,283,000 | [Affine local orders](initial-degree-bridge.md#fourteen-affine-order-boundary-comparisons) |
| Weight 12, degrees 25–27 | 6 | 722,283,000 | [Grade cuts and moments](initial-degree-bridge.md#weight-twelve-at-degrees-25-through-27) |
| Weights 13–15, degree 22 | 8 | 722,000,000 | [Weight-specific bands](initial-degree-bridge.md#the-low-degree-upper-weights) |
| Remaining weights 8–10 | 48 | 722,297,983 | [Marked full fibres and curvature](fibre-low-weight.md) |
| Weight 11, degrees 22–24 | 6 | 722,297,983 | [Graded variance cuts](graded-eleven.md) |
| Weight 11, degrees 25–28 | 8 | 722,297,983 | [Contact-dependent orders](affine-degree-schedule.md) |
| Weight 12, degrees 22–24 | 6 | 722,000,000 | [Weight-twelve bands](twelve-weight-specific.md) |

The first four rows leave precisely the earlier 68 cases. The
low-weight verifier also checks seven of the boundary triples, giving
55 checks for its 48 required cases. These seven duplicates receive
no additional population charge. The separate component notes give
the round-number controls at 722,298,000 hits. The combined replay
recomputes every comparison that needs the final 17 fewer hits.

The maximum assigned population bound is
$135716351763242027709850028243660800000$, and the maximum among the
last 68 is $10684093268314954195870023813227146006$. Both are strictly
less than $R$. This is a maximum because the equation supplied by
residual synthesis has a single triple. Within a fixed case all the
proper sections needed for the chosen schedule are charged, together
with the coefficient exceptions for that argument. Thus no candidate
triple can carry the required population.

## Why the last seventeen hits can be removed

At weight eleven use a support constrained by the sum $t+x$ of total
degree and positive-slot degree. The multiplier loses exactly the
actual grade $\nu=\max_H(t+x)$. In each grade, let $g$ denote the
contact order. Use orders $b-\rho g$ on the source and
$b-(\rho+1)g$ on the multiplier. These orders charge the drop on both
sides of the [signed quotient](tilted-sixteenth.md#signed-quotient).
The separant bounds the total contact on each marked set. The
coefficient of the unrestricted height excess is positive, so excess
zero is the most difficult case.

For $(q,w,d,\nu)=(2,11,25,32)$ take
$(W,V,c,h)=(577460,980545,118635,1257000)$, $b=907750$ and $\rho=9494$.
The largest difference of ranks is attained at contact 19. Subtracting
the worst debit, the exact comparison at marking $A$ and height excess
$e\ge0$ is

$$
 9121812282311080392965036305
 +(A-722297983)\,13091564653757472471732813248
 +873000722224240046771943\,e > 0 .
$$

At the chosen marking the quotient by the marking slope rounds down
to zero, yet the numerator is positive. At one fewer hit and zero
excess it is negative. This limits this particular support schedule.
It gives no example of list failure.

## Reproduction

Run from the repository root with the Python standard library. Each
component runs in a fresh process to isolate marking-dependent caches.
Use one worker by default, or up to eight on a machine with sufficient
memory. The driver rejects disabled assertions because some inherited
checks rely on them.

```sh
python3 -B -m scripts.probes.fourth_order_lists.combined_722298 --jobs 6 --report /tmp/list-722297983.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/HalfListMarkedComparison.lean
```

The report contains the partition with the selected population bound
for every triple, as well as the exact counts and prices behind each
comparison. The geometric implications from ranks and proper sections
are proved in the linked notes.
