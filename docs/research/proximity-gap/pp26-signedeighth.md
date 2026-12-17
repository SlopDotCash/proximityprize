# A signed cubic comparison at eighth rate

For every prime at least the BLS12-381 scalar prime, every injective
grid of length $n=2^{30}$, every centre and every positive finite
interleaving width, the list at rate $1/8$ with at least **310672119
agreements** has size at most
$$
 151277744018538936361238255086287667439
 <154095187621958656428822154526901524485
 \le\lfloor p/2^{128}\rfloor .
$$
Thus **763069705 errors are safe** and first failure is at least
**763069706**, an increase of 39 over the [Hermite comparison](hermite-eighth.md).
This is a computer-assisted written lower bound. The exact threshold
and an end-to-end Lean proof remain open.

The limiting cubic $(34,17,3)$ is too expensive to
[retain as a graph](pp26-terminal.md). Two positive degrees require
particular care in deleting it. For each we replace both the short
and long stopped tests by one signed quotient covering **all**
discounted degrees. The new supports have total degree larger than
the code dimension. An intersection on the derivative graph, at a
level well below that dimension, pays for the cut.

## Two successive spaces of conditions

Set $k=2^{27}$, $D=k-1$, $A=310672119$, $\gamma=A-D+4$. Work with
the [packed scalar trajectories](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
and mark exactly $A$ hits on each. After the primary and earlier
deletions below, take a remaining irreducible primitive factor $H$ of
total jet degree $d=34$, derivative weight $w=17$, last degree $q=3$,
positive-slot degree $\mu$ and discounted degree
$\Delta=\delta+e$, where $\delta=dD-w$ and $e\ge0$.

For regular solutions, the free forward orders $g_a$ of $H$ at the
received values satisfy $0\le g_a\le d+w$ by
[top-weight contact](top-jet-contact.md#two-applications-and-the-formal-boundary).
On each marked set their sum is at most $\Delta+\gamma$. Indeed
differentiating the free chart with respect to its final correction
variable gives $T$ times the chart of $H_{Y_4}$. The latter evaluates
to a nonzero polynomial of degree at most $\Delta-D+4$ with order at
least $g_a-1$ at each marked point.

Use jet monomial caps $(v,W,c,x)$ on total, weight, last and positive
degree. Write $Z,P,U$ for the count, total-degree sum and weight sum.
Use primes after subtracting $(d,w,q,\mu)$ from the four caps.
Let $C=m+15b$, $L=C A-b(\delta+\gamma)$ and $v=\lfloor L/D\rfloor$.
Use local order $C-bg$ and primed order $C-(b+1)g$ at a site of
contact $g$. Both are positive. The first orders sum to at least
$L-be$ along every marked set. With $R,R'$ the
[enlarged local ranks](triangular-contact.md), it suffices that
$$
 (L-be)(Z-Z')-D(P-P')+U-U'+(\delta+e)Z'
   >n\max_{0\le g\le51}\{R(C-bg)-R'(C-(b+1)g)\}.             \tag{1}
$$

Here is the [polynomial lift](tilted-sixteenth.md#a-polynomial-lift-with-the-same-margin)
in this notation. In the space of strict discounted degree below
$J=L+e$, the coefficient widths are nonnegative because
$J\ge Dv$ and $J-\Delta\ge D(v-d)$. First impose membership of each
local image in the embedded primed image multiplied by $H$. This
costs at most the sum of the rank differences in (1), by additivity
of order in the free chart. On this kernel each trajectory evaluation
has the requisite marked zero orders. Choose independent trajectory
rows over the rational function field. There are at most $Z-Z'$ by
the multiples of $H$, and vanishing of each row costs at most
$J-(L-be)$ further conditions. This bound works even if $L-be<0$.

The source dimension is $JZ-DP+U$ and the excluded global multiples
have dimension $(J-\Delta)Z'-DP'+U'$, by primitivity and additivity
of the gradings. Subtracting the two costs and these multiples gives
the margin in (1). A positive margin supplies a proper section
vanishing on all selected regular solutions. Its jet support is
unchanged as $e$ varies. The margin has slope $Z'-b(Z-Z')$ in $e$.

## Certificate for the two degrees

| $\mu$ | $m$ | $W$ | $c$ | $x$ | $b$ | $v$ |
|---:|---:|---:|---:|---:|---:|---:|
| 14 | 288880632 | 355099258 | 53204810 | 303961480 | 3985669 | 666299467 |
| 15 | 898739744 | 1104710902 | 165550404 | 930386480 | 12395567 | 2072934229 |

The maximum difference occurs at $g=15$ for both supports. The two
slopes are respectively 337592603788332483885327563187595093559
and 97349772347223441725480009719912290568487. At zero excess
the margins divided by $(C-b)(Z-Z')$ exceed 130.93 and 0.563.
The second normalized margin is below one. Holding this support and
price fixed and lowering $A$ by one loses one normalized unit.
This limits this particular test.

On the [separant ladder](separant-ladder.md) the ambient normalized
degree is at most $27941557/48$. The new section fits level
$$
 j=\max(\lceil v/33\rceil,\lceil W/14\rceil).
$$
These levels are 25364233 and 78907922, both below $k-2600$.
The proper hypersurface cut on the regular open has pure dimension
three if nonempty and cycle degree at most $j\cdot27941557/48$.
Apply [differential cuts](differential-cuts.md#the-count) there,
using $n/A\le6$, $n/(A-k)\le7$, and the ladder derivation which
raises level by at most one. The resulting cost is at most
$j(27941557/48)(k+80)^3$, below the characteristic in both cases.
Only one cost applies since $\mu$ is fixed by the factor. Adding
the outside, singular and earlier deletion charges at the empty
terminal triple gives at most 115682931960320167716167859358757053373.

## Full population

Keep the primary support, multiplicity 31, Early and Middle of the
[Hermite proof](hermite-eighth.md). At the new $A$, the primary
cutoff 743062429967 leaves $3306315$ even after the optional $4v$
subtraction. The two Early tests have minimum 2279108689466806827554,
and the 27 Middle tests have minimum
$288150479397701823034107609399772760942780496/134217727$ at
$(33,17,4)$. Enumeration leaves 2573 triples and nine exceptions.
Keep the previous complete tests and the 25 remaining stopped tests,
with every cutoff and slope calculation evaluated at the new $A$.
At $(34,17,3)$ this covers $\mu=5,\ldots,13,16,17$ and (1) supplies
the two omitted cases. For a reducible exception keep a proper
partition as before. Each irreducible final comparison removes
the sole remaining factor.

Use the [retained last-slot prices](pp26-terminal.md) and the same
conditioning at $(33,17,3),(23,19,3)$. Recomputing these costs
gives the maximum at $(33,17,3)$ stated above. It exceeds the total
for the two new auxiliary alternatives. Vector messages are packed
using distinct powers of a transcendental, preserving each marked
hit and distinctness.

## Reproduction

Run from the repository root with assertions enabled.

    python3 -B scripts/probes/probe_pp26_signedeighth.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSignedEighth.lean

The [exact verifier](../../../scripts/probes/probe_pp26_signedeighth.py)
checks both new signed comparisons at all 52 contacts, recounts both
ranks at 0, 15, 16 and 51 using triangular cone counts at specialization
100003, and replays the earlier tests and population.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeSignedEighth.lean)
proves the abstract two-stage linear algebra, the cancellation of
the lift height, the passage to unbounded excess and the limiting
degree-15 arithmetic given the computed numbers. The concrete ranks,
geometry, degree estimates and list assembly remain outside Lean.
