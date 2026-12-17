# A field-independent list ceiling at 722 million agreements

Take any injective grid of length $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, dimension $k=2^{29}$, any positive interleaving
width, and any received word. The number of distinct messages with at
least $722000000$ joint agreements is at most
$$
 L=21343501361839496933251847219279510502666.
$$
In particular, for $p\ge 2^{128}L$ (which includes every prime above
$2^{262}$), the prize budget holds through **351,741,824 errors**.
This ceiling exceeds the BLS budget. The proof is written and uses
the existing single-factor reduction and filtered Taylor count.

If the list size exceeds $L$, fix $L+1$ of its members. Apply the
proof of the [single-factor reduction](residual-synthesis.md) to these
members. The statement there uses the field-dependent budget. The proof
only uses the lower bound of one more than the BLS budget when subtracting
the deletion allowances. Here $L+1$ exceeds that minimum. In its notation, if a residual configuration has
total ceiling less than $R$, the original contradiction still applies.
Otherwise the deletion argument leaves one factor. The only charges
before reaching that factor are the initial charge and the additional
deletions, totaling at most
$$
 C=6480995765648818804262219516799435850
 +854248302679247313960229538420326400.
$$
In particular, the reduction retains more than $L-C$ trajectories.
This uses the deletion proof on these $L+1$ messages, without truncating
to the minimum over-budget size.

The remaining trajectories are regular and have four independent Taylor
tail differentials on one irreducible factor. Its last degree $q$,
derivative weight $w$ and total jet degree $d$ are among the 268
triples in that reduction. All have $d\ge w\ge4q$.
Use $E=d-1$, $G=w-3$, and $P_i=(d-i,w-4i)$.
The [successive separant graph](separant-ladder.md) gives the ceiling
$$
 (k+4)^4\sum_{j=0}^{q-1}\frac{\Phi(P_0,\ldots,P_j)}{j!}
$$
for $q\ge2$. For $q=1$ the identical formula is the
[isolated graph count](saturated-contact.md#4-the-cost-of-isolated-solutions-at-order-four).
In both cases the graph records the trajectory on the open set where
the separant is nonzero. The four numerators cut transversely there,
and distinct packed words have distinct zeroth Taylor coordinates.

The respective maximum multipliers for $q=1,2,3$ are
$113832$, $220608$, and $1027299/4$, each at $(d,w)=(28,15)$.
Consequently the remaining count is at most
$$
 \left\lfloor (k+4)^4\cdot1027299/4\right\rfloor=L-C,
$$
a contradiction. The [arithmetic verifier](../../../scripts/probes/fourth_order_lists/large_722.py)
enumerates the 268 triples and checks these charges.

    python3 -B scripts/probes/fourth_order_lists/large_722.py

[Lean checks all 268 ladder values](../../../ArkLib/Research/ProximityGap/Frontier/LadderCeiling.lean)
using a common denominator of 576, including equality at the maximizer.
It derives the stated upper bound assuming the population split and
the isolated-graph estimate. It also checks that the upper bound fits
the budget for primes of at least $2^{262}$.
