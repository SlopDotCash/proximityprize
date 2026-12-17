# Two high-contact trajectories and a retuned list comparison

At length $2^{30}$ and dimension $2^{29}$, **351,462,667 joint list
errors are safe** at tolerance $2^{-128}$ for every injective grid over
a prime field at least as large as the BLS12-381 scalar field, for every
received word and positive finite interleaving width. This adds **1,108**
safe errors beyond the [coefficient census](coefficient-list.md). The
written first-failure lower bound is **351,462,668**.

The binding comparison is degree 25 at weight eleven. A common
coefficient determines the message on one branch if too many sites
have high contact. The other branch needs a different estimate. The
signed comparison below covers both branches with one support.
The two estimates are alternatives.

## What two distinct trajectories imply

Keep the [common-word reduction](residual-synthesis.md), including
transcendental packing, the primitive irreducible factor, its regular
trajectories, the independent Taylor tails and their full hits. Use
$n=2^{30}$, $D=2^{29}-1$ and $A=722279157$. At overflow there are at
least $R=146759943553630590310599705471681762236$ distinct trajectories
on one factor. Select any A joint hits separately for each trajectory.

For weight eleven and degree 25 set $\Delta=25D-11+e$. Let the
maximum of $3t+2x$ be 87, where t is jet degree and x counts letters
in positive jet slots. The possible maximizing pairs are $(23,9)$
and $(25,6)$. Suppose a monomial of the second kind occurs. For its
positive-slot multi-index $\alpha$ of length six, write $C$ for the
nonzero coefficient of $Y_0^{19}Y^\alpha$ in the equation, and B for
the coefficient of $Y_0^{18}Y^\alpha$, allowing zero. If $u$ is the
index of $Y^\alpha$, then
$$
 \deg C\le e-(11-u),\qquad \deg B\le D+e-(11-u).
$$
Let L be the set of grid sites of forward contact $g_a\le18$. Then
$$
                     |L|+e\ge A-D.                               \tag{1}
$$

Suppose otherwise. Every trajectory has more than $D+e$ marked sites
outside L. Use the [free chart](coefficient-list.md#a-common-coefficient)
$X=a+T$, $Y_0=y_a+TU_0$, $Y_i=U_{i-1}+TU_i$ for $1\le i\le4$.
Look only at homogeneous degree 24 in the free variables U.
Terms of jet degree below 24 cannot contribute. The grade bound allows
length at most seven at degree 24 and at most six at degree 25.

* At order 17 the only possible contributions have degree 24 and
  length seven. For each such positive multi-index $\beta$ one gets
  its coefficient evaluated at a times
  $U_0^{17}\prod_{i=1}^4 U_{i-1}^{\beta_i}$. These monomials are
  distinct, including when $\beta_1>0$. Their coefficients vanish
  at every site outside L. Each has degree at most $D+e$ in X.
  They therefore vanish identically. This removes **all** their
  contributions to the next order as well.
* At order 18 the coefficient at
  $U_0^{18}\prod_{i=1}^4 U_{i-1}^{\alpha_i}$ is now exactly
  $B(a)+19y_a C(a)$. The degree-25 term chooses one constant
  ordinate from nineteen. The degree-24 term chooses none.
  Both terms already use all eighteen powers of T, leaving no shift
  of a positive jet or of a coefficient.

Thus for every trajectory f the polynomial $B+19Cf$ has more than
$D+e$ roots. Its degree is at most $D+e-(11-u)$. It must vanish
identically. Since $19C\ne0$, two different trajectories cannot do
this, even with disjoint markings. This proves (1). Without $(25,6)$,
the same argument through order 18 only forces the degree-24 length-six
coefficients to vanish. It gives no uniqueness claim there.

In the notation of the [signed histogram](contact-histogram.md), let
$X=Y-\rho z$ be the excess price and $\ell_g$ the loss per site
from the worst debit. Put $p_0=\min(X,\min_{g\le18}\ell_g)$.
By (1), $Xe+\sum\ell_{g_a}\ge p_0(A-D)$. With the original
grade-87 supports the resulting crossings are as follows.

| Last degree | $p_0$ | Least strict marking on this branch |
|---:|---:|---:|
| 1 | 308433760584852404943528 | 722277493 |
| 2 | 315460929861423758641021 | 722278593 |

## A single comparison covering both branches

Use the [coefficient census](coefficient-list.md) with three changes.

1. At degree 25, weight eleven, grade 87 and last degree two, keep the
   support $(W,V,c,H)=(577460,980545,118635,3450000)$ with
   $3t+2x\le H$. Replace the order by $907130-9505g$. All other
   degree-25 and degree-26 supports and orders remain fixed.
2. For the weight-nine, degree-23 moment pattern of length six and
   multiplicities $1^{11}2^3$, use the price below on the same
   refined support. Recompute all moments and schedules at A.
3. At weight twelve, decrease the squarefree signed last cap for
   degree 25 by 50. Start the degree-27 primary at grade 89 and add
   grade 88 to the existing signed boundary checks.

For the first change take one common cutoff, the minimum of the
integer marked order sums over the population. The maximizing
contact is 19. With $p=74957251778249348985761$ the computed
$\ell_g$ satisfy $\ell_g\ge0$ and $\ell_g\ge p(19-g)$ for
$0\le g\le36$, with equality in the latter at 18 and 19.
Also $p\le X=1112772824205867074192004$. Summing on the minimizing
marking adds at least $p(19A-(24D+A-7))$ to the raw signed numerator.
Indeed the excess e and unused separant allowance have remaining
prices $X-p$ and $\rho z+p$, both nonnegative. This is the
[dual estimate](contact-histogram.md#exact-price-for-the-relaxed-histogram).
It does not also spend (1). The resulting margin at A is
406691493706316006811298853 and its slope is
13061395856027509242468309198. At $A-1$ it is
$-12654704362321193235657010345$. This failure concerns the chosen
comparison only. Over all grades the other three limiting markings
remain 722279131 at degree 25 and last degree one, and 722265293 and
722265231 at degree 26 and last degrees one and two.

For the second change use the following integer vector, in the units
and order of [the fibre proof](fibre-low-weight.md).

    9551223119, -22699753186, 30132074306, 39283201,
    42598653, 256916702, 73608151, 94993459

It comes from rounding a 1:3 mixture of the two
[switching prices](joint-caps-half.md#five-sections-instead-of-thirty-two)
down coordinatewise. Recheck each local quadratic and the height
allowance directly after rounding. On all 7,849 states one fixed
price now gives seven sections. At the new marking the previous
price would need 122, exceeding the inherited 100-section limit.
The four refined schedules use 6, 7, 11 and 11 sections over
3,581, 7,849, 43 and 4,994 states. The full moment computation checks
1,208 patterns and 567,386 states. The weight-eight schedules use 8
and 34 sections, and the ungraded degree-22 cutoff is 529689059.
The same three graded coefficient comparisons cover the deferred
thirteen-root case.

For the last change, at weight twelve the old squarefree cap 15834
gives margin $-5499$ in the degree-25, last-degree-two, grade-94 test.
Use 15784, reducing the cap on the inner space by the same amount.
The four signed margins at grades 93 and 94 are now 1563153 and
34942 for last degree one, 1537795 and 9582 for last degree two.
The original section caps still cover this smaller support.
At degree 27 the former primary at grade 88 gives margin $-78814$.
Increasing that cutoff by one gives 81936. Keep the moment ranges
strictly below 88. At grade 88 use the same signed source as for the
other two [boundary grades](coefficient-list.md#repairing-the-other-boundary-cases)
with the actual degree and grade subtracted for the multiplier.
The two strict crossings are 722173624 and 722176957. At degrees
25, 26 and 27 the 1,716, 1,945 and 1,569 moment patterns use at most
3, 3 and 2 sections respectively. The extra section at degree 26 is
included in its charge, still below its primary alternative. Each factor
has one actual grade. Take the maximum of the alternative charges,
and sum all required sections within a schedule.

## Accounting and checks

Keep the [same disjoint partition](coefficient-list.md#assembly-and-reproduction)
of 268 triples. The six primary cuts, 16 affine boundary cases,
eight upper weights and six weight-twelve boundary cases account for
200. In the remaining 68, use the 48 low-weight, six early weight-eleven
and four repriced degree-25 and degree-26 cases. For the ten unchanged
cases retain the written lower-marking comparisons at degrees 27 and
28 of weight eleven and at degrees 22 through 24 of weight twelve.
The [probe](../../../scripts/probes/probe_contact_high_sites.py)
recomputes their charges. The maximum over the 68 cases is
28012746756953663994098525888308147248, and over all 268 is
135716351763242027709850028243660800000. Both are strictly below R.

```sh
python3 -B -m scripts.probes.probe_contact_high_sites --jobs 3 --report /tmp/high-sites.json
python3 -B -m scripts.probes.probe_contact_high_sites --component controls
```

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactHighSites.lean)
proves the two-message argument given the extracted chart equations,
the resulting debit bound, all 37 contact price inequalities and the
signed crossing and adjacent failure. The probe matches the table
to the two cone counts and tests both homogeneous coefficient layers.
The chart extraction, rank counts, residual synthesis, section costs
and global reduction remain written or computational inputs. No
claim about the exact first failure or nonjoint MCA follows.
