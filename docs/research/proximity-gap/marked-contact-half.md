# A marked-contact LIST bound through 351,445,311 errors

For every prime at least the BLS12-381 scalar prime, every injective grid
of length $2^{30}$, every received word and every positive finite
interleaving width, the dimension-$2^{29}$ list with at least
**722,296,513 joint agreements** has at most $\lfloor p/2^{128}\rfloor$
members. The first failing LIST error count is therefore at least
**351,445,312**, an increase of **1,470** over
[combined-722298](combined-722298.md).

This is a written geometric proof with exact integer/rational replay.
The new [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/MarkedContactHalf.lean)
checks a concrete local-cost table, its application to arbitrary marked
sets, the unrestricted excess, and the endpoint arithmetic. The chart-rank
identification, residual extraction and proper-section geometry are not
formalized in that module. The previous Lean half-LIST
floor of 347,262,784 in `PinnedBlsHalf` remains a separate formal result.
The exact threshold remains open. This result concerns only half-rate lists
in the stated field range.

## Paying for the marked contacts

Keep all hypotheses and notation of
[affine-degree-schedule](affine-degree-schedule.md). Use the primitive,
irreducible regular residual factor supplied by
[residual synthesis](residual-synthesis.md), including its evaluated
separant and independent Taylor tails. Write $D=2^{29}-1$, $n=2^{30}$,
$\delta=dD-11$, $\gamma=A-D+4$, and $\Delta=\delta+e$, with $e\ge0$.
For a support and its multiplier support let $z=Z-Y$ and

$$
 C_g=R_M(b-\rho g)-R_{M'}(b-(\rho+1)g),\qquad
 F=(Ab-\rho(\delta+\gamma))z-D(T-T')+U-U'+\delta Y.
$$

The primitive free-chart contact satisfies $0\le g\le d+11$. Every
selected $A$-hit set $S$ obeys
$\sum_{a\in S}g_a\le\delta+\gamma+e$ by the separant bound.
The signed quotient's left side is $F+e(Y-\rho z)$.

For any rational $0\le\lambda\le Y-\rho z$ set

$$
 M=\max_g C_g,\qquad M_\lambda=\max_g(C_g-\lambda g).
$$

Choose one of the residual trajectories and its $A$ marked sites. On
its complement charge $M$. On its marks charge $M_\lambda+\lambda g$.
This bounds the **same sum over all sites** that occurs in the signed
quotient argument, independently of the other trajectories' marked sets.

$$
 \sum_a C_{g_a}\le(n-A)M+A M_\lambda+
                  \lambda(\delta+\gamma+e).
$$

Consequently the single strict comparison

$$
 F-(n-A)M-A M_\lambda-\lambda(\delta+\gamma)>0                 \tag{1}
$$

works for every $e\ge0$. Its remaining excess coefficient is
$Y-\rho z-\lambda\ge0$. The marked-set inequality itself was already
proved in `HalfListMarkedComparison`; the new step applies it to the
actual affine-order cost tables in place of $nM$.

The candidate prices consist of zero, $Y-\rho z$, and the
nonnegative slopes of the upper hull of $(g,C_g)$ within that interval.
On each intervening interval the margin and its positive marking slope
are affine in $\lambda$, so their ratio is monotone or constant.
Checking these candidates thus gives the least certified integer marking for the fixed
support. The replay independently checks every pairwise slope as well.
optimality is not needed for validity of any selected certificate.

## The limiting degree-25 comparison

For both last degrees and every grade $d\le\nu\le d+11$, retain the
[previous schedules](affine-degree-schedule.md#fixed-schedules) with two
changes at $d=25$.

* At grade 30 use $b=908500$ for both last degrees, leaving $\rho$ unchanged.
* At $(q,\nu)=(2,32)$ replace the cap $h=1257000$ by $1254000$.

Apply (1) to all 24 degree-25 rows. Degrees 26–28 retain their previous
unpriced comparisons. The limiting row is still $(q,d,\nu)=(2,25,32)$,
with $(W,V,c,h,b,\rho)=(577460,980545,118635,1254000,907750,9494)$.
Its exact price is

$$\lambda=123099379641925265692875.$$

The supporting line meets contacts 18 and 19. Its intercept and the
absolute maximum are respectively

$$
 M_\lambda=3491175665031396726562928221,\qquad
 M=3493514553244593306611092846.
$$

The margin including excess is exactly

$$
 67214168440520801927461870
 +(A-722296513)\,13085484474544750694394884998
 +e\,663138276816323556620118.                              \tag{2}
$$

Lean checks all 37 local table inequalities and proves that (2) is
positive for every nonnegative integer excess precisely when
$A\ge722296513$. The predecessor fails **this support certificate**;
it is not a received-word example or an upper bound on LIST safety.
The supporting line is also exact for integer contact populations: when
$18A\le B\le19A$, take $19A-B$ marks of contact 18 and $B-18A$
marks of contact 19. Their total contact is $B$ and their total cost is
$AM_\lambda+\lambda B$. Lean proves this identity. Improving the
fixed table requires information beyond this first contact budget.

## Repairing the reserved low-weight comparison

Simply lowering the marking in the previous full replay fails. Its
weight-eight, degree-22 reserved grade-52 comparison is negative already
at 722,296,729 agreements. It must be repaired before claiming a full
endpoint.

For the thirteen-simple-root coefficient, write $h$ for the local
content order and $c$ for the ordered-pair valuation. The complete
Newton-state set satisfies the sharp joint inequality

$$16g\le162+38h+c.                                        \tag{3}$$

Equality occurs at $(g,c,h)=(13,46,0),(17,72,1),(18,88,1)$.
The replay checks all 1,992 compressed states. An independent rational
knapsack enumerates the 1,656 valuation multisets, computes ordered-pair
costs as $2\sum_{i<j}\min(v_i,v_j)$, reconstructs contacts from the Newton
vertices, and obtains exactly the same state set. The enumeration uses
all integral Newton vertices for degree thirteen, not finite-field tests.
Its use for local coefficients is the Newton-polygon reduction already
used by [the low-weight proof](fibre-low-weight.md).

Use the source $(m,W,v,c,H)=(266125,228935,359407,46981,805000)$,
with support grade $2t+x\le H$. Only the total-degree cap $v$ grows, by
2,000, from the earlier reserved source. For actual grades 50, 51 and 52
let $s=R_{M'}(m-17)-R_{M'}(m-18)$ and
$o=R_M(m)-R_{M'}(m-17)-17s$. Concavity of the negative multiplier rank
gives local debit at most $o+sg$. Set the exact prices

$$p_0=\frac{10^8s}{16Y},\qquad c_0=38p_0.$$

Then (3) makes the maximum priced debit exactly
$10^8(o+162s/16)$. The replay checks $c_0\ge10^8$ and
$24p_0\le c_0$, the content and pair-height guards of the inherited
argument. The recomputed excess cutoff is **513,865,204**. The normalized
strict margins at grades 50, 51 and 52 are **3,463,646**, **2,416,277** and
**1,369,080**, respectively.

The enlarged reserved support stays inside the already charged caps
$W\le237675$, $v\le430090$. It adds no population charge. Elsewhere the
smaller marking increases the maximum low-weight moment schedule from
29 to **32** sections. Those 32 sections are charged explicitly. Reusing
the former 29-section bill would not be justified.

## Complete population accounting

An overflowing list supplies a single regular factor with at least

$$
R=146759943553630590310599705471681762236
$$

trajectories. As in the previous proof, the 268 possible triples are
partitioned into 172 initial cuts, 14 affine boundary cases, 6 weight-twelve
boundary cases, 8 upper-weight cases, 48 remaining low-weight cases,
6 early weight-eleven cases, 8 late weight-eleven cases and 6 remaining
weight-twelve cases. The first four groups use their unchanged marking
722,283,000 or 722,000,000. Every marking-dependent remaining comparison
is recomputed at the new marking. The seven extra low-weight checks
repeat cases and carry no extra charge.

The largest bound over all triples is still
$135716351763242027709850028243660800000<R$.
The largest among the final 68 is now
$11789344296071673595442784897354092139<R$, including the longer moment
schedules. Each proper section and coefficient exception is charged within
its case. The different triples are alternatives for the one extracted
factor, so the largest charge suffices. Thus every possible
factor contradicts the required population, proving the stated LIST bound.

## Exact validation

Run the following commands from the repository root.
```sh
python3 -B -m scripts.probes.fourth_order_lists.marked_contact_half --jobs 4 --report /tmp/marked-contact-half.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MarkedContactHalf.lean
```

The default uses one process. At most four are permitted, each limited to
4 GiB of address space. Each component runs in a fresh process, preventing
marking-dependent caches from crossing components. The verifier rejects
`-O` because inherited verifiers use assertions. Production counts use two
integer generating-function specializations. The independent controls also
include 72 directly enumerated small supports, 144 actual chart matrices,
and 1,701 finite contact-population comparisons. These tests check the
implementations. The rank and geometric proofs remain written. No floating-point arithmetic, optimizer, downloaded
data, or additional package is needed for the replay.

The independent workers request a 4 GiB address-space cap and retain
stricter inherited limits. On systems where the address-space limit
aliases the resident-set limit, including macOS, they warn and leave
that unrelated setting alone. A single worker reduces peak usage.
See the [logarithmic derivative test](log-derivative-hankel.md) for a
tight simultaneous histogram at two additional markings.
