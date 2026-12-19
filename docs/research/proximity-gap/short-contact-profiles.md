# Tightening the first-order list bounds at the two named fields

Let $n=2^{30}$. For any injective evaluation grid, any received
word and any positive finite interleaving width, the closed
Reed–Solomon list at the error count below has **at most $n$ words**.
The argument applies in characteristic zero or prime characteristic
$p>2^{157}$. With tolerance $2^{-128}$ it raises eight lower endpoints
for the first failures at the [two designated primes](full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields).
Their list budgets are $n$ and $2n$.

| Rate | Required hits $t$ | Safe errors | First failure at least | Gain over [split contacts](split-contact-weights.md) |
|---|---:|---:|---:|---:|
| $1/2$ | 750,227,881 | 323,513,943 | 323,513,944 | 102,906 |
| $1/4$ | 518,677,590 | 555,064,234 | 555,064,235 | 47,086 |
| $1/8$ | 359,942,113 | 713,799,711 | 713,799,712 | 83,521 |
| $1/16$ | 251,387,107 | 822,354,717 | 822,354,718 | 136,916 |

This is a written proof using the existing geometric arguments and
new finite inequalities. It leaves the exact first failures open.
The improvements concern list sizes only. The stronger known BLS
bounds and the ordinary MCA bounds are unchanged.

## What carries over from interpolation

[Dao, Kominers and Thaler](https://opencryptology.org/2026/2056.pdf)
use the value and first derivative to impose conditions at a received
point without knowing the derivative there. [Gabizon](https://opencryptology.org/2026/2048.pdf)
also gets a linear list estimate from this idea. The coefficient of
$n$ matters at the two named primes. Here we keep the first-order
equation and work within its quotient, using
[the symmetric contact argument](symmetric-all.md) and
[the split coefficient costs](split-contact-weights.md).
We give the changes to those proofs below.

As in those arguments, scalarize interleaved words with algebraically
independent coefficients and work over the algebraic closure.
Let $d$ be one less than the dimension $nR$ at rate $R$. Denote by
$N(W,h)$ the count of monomials in $(X,Y,V)$ of weight strictly below
$W$ under weights $(1,d,d-1)$ with $V$-degree at most $h$. Write
$C(m,h)$ for the dimension of the local image after
$X=x+u,\ Y=y+uz,\ V=z+u w$ modulo $u^m$ and set it to zero for
$m\le0$. We use the same primary order and derivative cap $(r_0,h_0)$
and group threshold $L=\lfloor n/\ell\rfloor$ as in the split proof.
All integers in the table are checked directly.

| Rate | $(r_0,h_0)$ | $\ell$ | $b_0=\lfloor(r_0t-1)/(d-1)\rfloor$ | $N(r_0 t,h_0)-n C(r_0,h_0)$ |
|---|---:|---:|---:|---:|
| $1/2$ | $(21,5)$ | 400 | 29 | 10,654,746 |
| $1/4$ | $(15,6)$ | 400 | 28 | 1,066,535,449 |
| $1/8$ | $(13,5)$ | 256 | 34 | 41,145,531 |
| $1/16$ | $(10,5)$ | 128 | 37 | 1,402,202,911 |

Positivity gives a nonzero primary polynomial vanishing identically
after substituting any list section $(f,f')$. In a proposed violation
with more than $n$ sections there must be a factor of positive
derivative degree with at least $L$ assigned sections, since
$h_0L+b_0\le n$. Let $g$ be the squarefree product of these large
factors, $D<r_0t$ its weight and $v$ its derivative degree.

## Tight costs at high weights

Write $o$ for the local order of $g$ at the received point. We have
$0\le o\le b_0+v$. For nonnegative integers $a,b,c$ use the same orders
and individual lower bound on weighted hits as in
[the two hit costs](symmetric-all.md#two-individual-costs-of-a-hit),

$$
m(o)=[a-b(o-1)_+-c\max(\lceil o/2\rceil,o-v)]_+,\qquad
W=at-b(D-d+1)-c(D-v(d-1)).
$$

Use the actual integer maximum
$P=\max_o\{C(m(o),h)-C(m(o)-o,h-v)\}$ in place of the rounded square
previously used to pay for every site. The same quotient argument
requires $N(W,h)-N(W-D,h-v)>nP$. The checker uses the lower
parabola from the symmetric contact proof, scaled by $8d$, and
checks $W-D\ge h(d-1)$ and
$v\lfloor(W-1)/d\rfloor+h b_0<L-b_0^2-b_0$.
The latter leaves enough solutions on each large factor after
discarding the singular and leading-coefficient losses. A successful
quotient comparison gives a polynomial coprime to one such factor
and vanishing on those surviving solutions. The mixed resultant
has too small an ordinate degree for this to happen.

At fixed $v$ the scaled surplus is concave in $D$ since
$v(b+c)^2\le(h-v+1)(2(b+c)+1)$. For $v\ge3$ the intervals cover
$[v(d-1),r_0t-1]$. For $v=2$ they start at $b_{\rm cut}d-2$
with $b_{\rm cut}=11,10,11,12$ in rate order. The new boundaries
lie inside overlaps of the admissible ranges. The checker contains
all cuts. At half rate it inserts an interval with $c=1$ at the
bottom of $v=4$, where the leading-coefficient penalty costs
nothing at the left endpoint. It adds one interval for $v=2$ at
half and eighth rate, and replaces the first $v=2$ interval at
sixteenth rate.

## Three changes to the quadratic comparisons

For the remaining $v=2$ cases write $g=A+B V+T V^2$ and work in
$bd-2\le D\le(b+1)d-3$ for $2\le b<b_{\rm cut}$. In this band
$\deg_{Y,V}g\le b$ and $o\le b+2$. Use the same multiplicity profiles
for $T$, the same costs (5) and (6) of the symmetric argument,
and the same degree simplex for the leading coefficient.

**Uniform orders.** Use $(r,h)$ from the following table and use
the original order 50,000 with its midpoint choice of cap elsewhere.
The uniform order is imposed at every site. Every section in the
large group has at least $t$ hits for this test, so the resultant
can use the full group size $L$ and the degree bound $b$. We check
$L>2\lfloor(rt-1)/d\rfloor+hb$.

| Rate | Band $b$ | $r$ | $h$ |
|---|---:|---:|---:|
| $1/2$ | 10 | 290,000 | 98,574 |
| $1/4$ | 9 | 340,280 | 152,129 |
| $1/16$ | 10 | 693,868 | 318,799 |

**A secant at the active orders.** At quarter rate in band 9, take
the profile consisting of a single multiplicity-one piece of
ordinate degree seven. For each site let $c_x$ be the clipped
content order and $D_x=l_0(l_0-1)+v_0^2$ the discriminant cost
of this one piece in the notation of (5). The two enumerations of
local marks verify $6o\le20+9c_x+D_x$. Put
$F(o)=C(r,h)-C(r-o,h-2)$, $\delta=F(6)-F(5)>0$.
For each $0\le o\le11$ we have
$F(o)\le F(5)+(o-5)\delta$, by the nondecreasing increments of $C$
in its first argument. The checker also verifies every value.
This is sharper at the critical orders than the secant through
zero and one. Thus the total cost is at most

$$
 n(F(5)-5\delta)+\frac{\delta}{6}
     (20n+9\deg C+42d+12w_0),
$$

where $C$ here is the content polynomial of $T$ and $7d+w_0$ is
the weight of its primitive part. The checker compares this
upper bound to the source at each simplex vertex and both band
endpoints. The cost is affine and the source lower bound is concave
on each vertex as $D$ varies.

**An extra split at sixteenth rate.** In band 11 split the profile
with a single multiplicity-two piece of ordinate degree four by
the gcd with $B$. Every shared degree from zero to four is allowed.
For each nonempty complementary piece $P_i$ of degree $a_i$ and
weight $a_i d+w_i$, use the global charge in
[equation (2)](split-contact-weights.md#two-charges-for-repeated-factors),

$$
  \sum_x [l_i p_x+v_i(o-p_x)]
  \le a_i(D-d+1)+(b-1)w_i .
$$

Here $p_x$ is the ordinary order bound for $A,B$ in that proof.
The charge is independent of the choice of retained word. We can
therefore subtract its nonnegative price from the local cost in
the weighted test, then add the price times the right side to
the total. If the full piece is shared, use the individual
separant cost (3) instead. This fifth case has no complementary
piece. The new split adds four cases to the original 795.

The checker stores the replacement weighted schedules in `ROWS`.
It uses the tangent argument of
[the weighted comparisons](symmetric-all.md#six-remaining-quadratic-cases).
For individual costs $u_j$ with budgets $U_j$ and global costs $v_j$
with budgets $V_j$, take $m=[a-\beta\cdot u]_+$,
$W=at-\beta\cdot U$, and
$\alpha=\max(C(m,h)-C(m-o,h-2)-\gamma\cdot v)$ over all marks.
The new prices are nonnegative. Write $Q(W,D)$ for $8d$ times the
parabolic source lower bound. At each vertex the checker proves

$$
 Q(W,D)-8(W-W_0)^2>8d(n\alpha+\gamma\cdot V).
$$

This replaces the quadratic in $W$ with a tangent. At fixed $D$
the comparison is affine in the resources and hence holds on the
full simplex. On each vertex $W$ is affine and nonincreasing in
$D$, giving concavity of the comparison on the indicated range.
The degree tests use $W-D\ge h(d-1)$ and
$L-4b_0^2>2W/d+hb_0$ to pay for discarded sections. All remaining
quadratic cases use the inherited prices. Numerical optimization
only selected integer candidates. The checks use exact arithmetic.

## Closing the linear case

The remaining large factor has $v=1$ and at least
$M=n-(h_0-1)L-b_0$ assigned sections. The primary parameters,
degree bounds, low-degree cutoffs and rank allowances agree with
[the split proof](split-contact-weights.md#linear-factors-and-final-bounds).
The checker repeats the normalized curve, linear site, nullity,
characteristic and stationary branch inequalities with the new $t$
and weight limits. Hence the same
[symmetric contact proof](symmetric-all.md#two-ranks-of-the-same-data)
excludes this last possibility.

| Rate | High intervals | Quadratic cases | Of which weighted | Linear pieces |
|---|---:|---:|---:|---:|
| $1/2$ | 16 | 187 | 2 | 33 |
| $1/4$ | 15 | 120 | 2 | 32 |
| $1/8$ | 11 | 200 | 9 | 30 |
| $1/16$ | 8 | 292 | 9 | 31 |

## Reproduction and next obstructions

Run the [probe](../../../scripts/probes/probe_short_contact_profiles.py)
with `python3 -B scripts/probes/probe_short_contact_profiles.py`.
It uses two local rank calculations, both mark enumerations, both
resource descriptions and 252 local row checks. With `--smt` and
`z3-solver` installed it also proves the interval comparisons over
the reals by checking for counterexamples. Both modes passed. This
finite check uses the written geometric implications above. No new
Lean theorem is claimed.

For each rate, replacing $t$ with $t-1$ makes the indicated strict
comparison fail. The probe prints the positive and negative scaled
margins. These failures apply to the fixed schedules only.

| Rate | First unsuccessful comparison with these parameters | Weight $D$ |
|---|---|---:|
| $1/2$ | Band 10, one double piece of degree four, tangent at edge 782/1000 | 5,788,542,159 |
| $1/4$ | Band 9, squarefree degree seven, order-five secant | 2,415,919,093 |
| $1/8$ | Band 10, single and double degrees two and three, shared degree three, tangent at edge 476/1000 | 1,406,064,905 |
| $1/16$ | First high interval at $v=2$, $(h,a,b,c)=(160000,381970,40199,0)$ | 805,306,354 |

At half and eighth rates the fixed primary counts stay positive
for 3,074 and 16,230 additional errors, respectively. At quarter
and sixteenth rates they stay positive for 390,672 and 658,311
additional errors. Each primary comparison fails at the next count.
Further work at the latter two rates can concentrate on the
low-degree coefficient estimates and the transition between the
quadratic and high intervals.
