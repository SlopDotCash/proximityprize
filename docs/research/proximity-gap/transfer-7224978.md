# Half-rate list safety at 722,497,800 agreements

For $n=2^{30}$ and $k=2^{29}$, every injective grid over a prime
field of size at least the BLS scalar prime and every positive
interleaving width, the budget $\lfloor p/2^{128}\rfloor$ holds
through **351,244,024 errors**. The first failure is at least
**351,244,025**, improving the [722500000 comparison](combined-7225.md)
by 2200. This is a written bound with exact arithmetic checks.
The [55-case calculation](combined-7224.md) gives a stronger bound.
The exact threshold and end-to-end Lean verification remain open.

Set $A=722497800$, $D=k-1$, $\gamma=A-D+4$, $A_0=722500000$ and
$\gamma_0=A_0-D+4$. Keep the marking of just 722000000 hits wherever
the earlier proof uses that size. Elsewhere mark $A$ actual hits.

## Retaining the 36 cases

For the [primary cofactor comparisons](primary-7225.md) let $S_0$
be the old surplus, $Z$ the source count and $m=480000$.
The height cap only decreases as agreements drop, so the shifted
mass $\mathcal L$ does not increase. Thus an old lower bound
$S_0/\mathcal L_0\ge\gamma_0+h$ gives
$$
 \frac{S}{\mathcal L}-\gamma\ge
 \frac{S_0-2200mZ}{S_0}(\gamma_0+h)-\gamma.
$$
Use $h=260971$ for row L, including all three
[weight-ten grade exclusions](signed-7225.md#the-grade-test),
and $274285$ for X, allowing for the ceiling in the primary table.
The right sides rounded down are 59302 and 68840 respectively.
The cofactor charges are unchanged. The same 36 triples suffice.

## New marking comparisons

For fixed affine orders, the normalized floors for weight eight
in degrees 23 through 33 and weight nine in degrees 28 through 30
drop by exactly 2200. The smallest remaining floor is 72167.
In degree 22 the [weight-eight affine test](eight-ungraded.md)
works at discounted excess at least 288000000. Indeed if $z=Z-Z'$
and $b=m+\rho j$, the increase of the required excess is at most
$\lceil2200(b-\rho)z/(Z'-\rho z)\rceil$. In the two direct rows
with height multiplier $H>M$ check the old lower bound 285294329
on forced excess even at 722000000 agreements. The increase back
to $A$ adds $(A-722000000)mMz$ to the margin, greater than
$(288000000-285294329)(H-M)Z'$. The other four direct rows
stay positive at $A$.

In the weighted rows use the same prices and recompute the intercepts
at $A$. With the same convention of lower deficit endpoint and
variance threshold in units of $10^{-7}$, the schedules are

| Degree | Four pairs in order |
|---:|---|
| 21 | (40319143, 0), (21798814, 5544), (1709350, 11492), (0, 17944) |
| 22 | (37453326, 0), (25555869, 3515), (12399298, 7335), (0, 11561) |

For [weight eleven](eleven-middle.md) the spacing floors for
$(d_0,r)=(22,8),(23,3)$ become 543459 and 27033. In the two-interval
case the floors become 944306 and 1107998, and the moment floor is
46599829. Here and for [weights nine and ten](signed-7225.md)
use the same eight-interval curvature constants computed at
722000000, since $A$ still exceeds that count. In each comparison
using $A$ recompute the source surplus, separant allowance, variance
intercepts and cutoffs there. The 1123 signed comparisons keep the
stored supports and prices and have minimum floor 334035.

For the 2188 retained moment comparisons at weights nine and ten
the same scheduling rule reaches zero in at most six sections.
The run checks 1230586 local states. All section counts therefore
fit the previous population allowances, including the unchanged
comparisons at 722000000 hits. Each of the 36 ceilings stays below
$146759943553630590310599705471681762236$, as required.

Run the [transfer verifier](../../../scripts/probes/fourth_order_lists/transfer_7224978.py)
with assertions enabled. It reuses the reported old floors where a
slope argument suffices. The second command separately replays the
previous proof and its own dependencies as described there.

    python3 -B scripts/probes/fourth_order_lists/transfer_7224978.py
    python3 -B scripts/probes/fourth_order_lists/combined_7225.py --full

[Lean checks the population comparison](../../../ArkLib/Research/ProximityGap/Frontier/ListTransferBudget.lean).
Starting from an over-budget list and the two deletion allowances, it
derives the minimum retained population. It then shows that at least one
trajectory escapes the cofactor and that the six final population bounds
are incompatible with the degree constraints. The geometric payment
bounds, the degree tests and their transfer to the new marking are inputs.
The [ten-case alternative](single-722667.md) gives a shorter comparison
at a larger number of hits.
