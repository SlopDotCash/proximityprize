# Adapting the interpolation order to the contact already present

Let $n=2^{30}$ and let the prime $p$ be at least the BLS12-381 scalar
prime. On every injective grid over this field and at every positive
width, the following agreement counts suffice for MCA safety at
tolerance $2^{-128}$.

| Rate | Agreements $A$ | First failure at least | Gain over [higher variations](mca-higher-variation.md) |
|---|---:|---:|---:|
| $1/4$ | 486,431,268 | **587,310,557** | 168,732 |
| $1/8$ | 323,163,779 | **750,578,046** | 206,221 |
| $1/16$ | 214,811,215 | **858,930,610** | 138,785 |

These are written proofs with exact integer checks. The two smaller
benchmark primes have much smaller label budgets and lie outside these
hypotheses. The bounds do not determine any of the three first failures.

## 1. Why ask for different orders at different sites?

An equation that already holds on all remaining witnesses has two uses.
It gives a subspace of local conditions we can discard, and it limits
how much contact can be concentrated on any one witness. In the earlier
[quotient argument](mca-quotient.md) the interpolant starts from the
same order everywhere and multiple spaces are compared in succession.
Here we change the initial order at each site and make a **single**
comparison. The new argument needs the subtracted local dimension in
the opposite direction. This is where the [exact rank of the two
filtrations](mca-third-flags.md) matters.

Use $k$ for the code dimension, $D=k-1$, $\gamma=A-D$. Use the scalar
reduction, mixed contact interpolation and strict factor assignment of
[the third-order argument](mca-third-quotient.md). Keep an original
nonjoint witness set for each bad scalar, retaining $A$ sites $I$ of
that set for contact. Charge the singular, lower-order and pure scalar
exceptions by [the higher-variation bound](mca-higher-variation.md#2-one-degree-bound-on-the-singular-and-order-two-pieces).
The remaining witnesses lie on regular order-three factors. Keep only
factors with assigned witnesses.

Let $G$ be the squarefree product currently being tested, primitive
over $\mathbb F_p[X]$. At every pending witness $G$ vanishes and its
partial in the highest jet, called the separant, is nonzero upon
evaluation. Both properties persist after discarding other factors.
A monomial has scalar degree $c$ in $Z$, jet exponents $(s,a,j,l)$
on $U_0,\ldots,U_3$, jet degree $t=s+a+j+l$, and index $a+2j+3l$.
Write $(h,d,w)$ for the actual maxima on $G$ of $c+t,t,$ and index.
Let $\delta=\Delta(G)$ be the maximum of site degree plus $Dt$.
All four maxima add under multiplication by taking highest parts for
each weight separately. We have $h\ge d$, $3d\ge w$ and $\delta\ge dD$.

At site $x$ let $L_x(Z)$ be the received affine line. Set $g_x$ to
the order in $T$ after the substitution
$$
 X=x+T,\qquad U_0=L_x(Z)+TV'-T^2B'+T^3C'-T^4E',
 \quad U_1=V',\quad U_2=2B',\quad U_3=6C'.
$$
Inverting $T$ recovers the input variables by an invertible change of
coordinates. Thus the orders are finite and additive on nonzero products.
Differentiate the substitution of $G$ in $C'$ and $E'$. Multiply the
first derivative by $T$ and add the second. The sum is the substitution
of $6T G_{U_3}$ and still has order at least $g_x$. At a hit, substituting
the actual ordinary derivatives at $x+T$ uses a regular value for $E'$
by backward Taylor expansion. The evaluated separant is nonzero of
degree at most $\delta-D$. Consequently
$$
                  \sum_{x\in I}g_x\le A+\delta-D=\delta+\gamma.       \tag{1}
$$
Only this upper bound is needed for the entire product.

### A single comparison

Use caps $C=(H,V,W)$ on the first three maxima and
$C'=C-(h,d,w)$. Write $S(M;C)$ for the source dimension with strict
cutoff $\Delta<M$. Write $R(r;C)$ for the local image dimension
modulo $T^r$ with unrestricted nonnegative site powers under the
three caps. Take it to be zero for $r\le0$. Translation by $x$ and
$L_x(Z)$ preserves those caps in both directions. With
$e=W-a-2j-3l$, the contributions of each allowed jet monomial to
$S$ and $R$ are respectively
$$
 (H+1-t)(M-Dt)_+,\qquad
 (H+1-t)(r-s-\min(3s,3e,e+a+j,\lfloor(6e+3a)/4\rfloor))_+ .
$$
The second formula uses the exact rank cited above, including for $C'$.

For positive integers $m,i,b$ take
$$
 r_g=(m+i b-i g)_+,\quad M_0=(m+i b)A-i\gamma,\quad M=M_0-i\delta .
$$
By (1), $\sum_I r_{g_x}\ge M$. The sufficient inequality is
$$
 S(M;C)-S(M-\delta;C')>
 n\max_{g\ge0}\left(R(r_g;C)-R(r_g-g;C')\right).                \tag{2}
$$
Indeed multiplication by $G$ embeds the second local image into the
first by additivity of order. At each site impose membership in this
subspace. We compose evaluation into the full local image with the
quotient by the subspace. We need no surjectivity for evaluation of the
globally bounded source. These linear constraints have total rank at
most the right side. By primitivity and Gauss's lemma every multiple of
$G$ over $\mathbb F_p(X)$ in the source is a polynomial multiple.
Additivity of all four degrees makes the dimension of that forbidden
space exactly $S(M-\delta;C')$.

Thus (2) gives an auxiliary outside the forbidden space. Locally it
agrees with a multiple of $G$ modulo $T^{r_{g_x}}$. At a hit, the
chosen witness kills this multiple identically. Summing the orders
and using the strict degree bound proves identical vanishing of the
auxiliary on every pending witness. At least one retained irreducible
factor does not divide the auxiliary. Its assigned witnesses therefore
lie in a proper intersection. Remove that factor and repeat if the
round calls for another comparison. The auxiliary itself needs no
strictness or separant assumption.

## 2. How the finite checks cover whole intervals

For each row in the next table take $h_0\le h\le h_1$,
$\delta\in[L,U]$ and $d\le d_0$. Write $q=5A+D$ at quarter rate.
Set
$$
 V=\max\left(m+ib+W+d_0,\left\lfloor(M_0-iL-1)/D\right\rfloor\right).
$$
The verifier checks $H\ge V$, $H-h_1\ge V$ and
$\lfloor(M_0-(i+1)U-1)/D\rfloor\ge W$. In the reduced local rank,
$V-d$ covers every possible positive summand since $s<r_g$ and
$a+j+l\le W$. In the reduced source the effective cap is at most
$V-d$ by $\delta\ge dD$. Also $H-h\ge V-d$ for the rows below.
Thus we can evaluate both sources just
with their effective cutoff, eliminating $d$ from the comparison.

| Rate | $w$ | Heights | $d_0$ | $[L,U]$ | $m$ | $W$ | $H$ | $i$ | $b$ |
|---|---:|---|---:|---|---:|---:|---:|---:|---:|
| 1/4 | 4 | 165–175 | 9 | $[9D,10D]$ | 3000 | 2520 | 12000 | 42 | 5 |
| 1/4 | 4 | 146–175 | 10 | $[10D,q]$ | 1440000 | 1199100 | 36000000000 | 71640 | 6 |
| 1/4 | 4 | 146–175 | 10 | $[q,11D]$ | 1440000 | 1199100 | 36000000000 | 68000 | 6 |
| 1/8 | 5 | 216–240 | 28 | $[4D,12D]$ | 6000 | 6300 | 15900 | 42 | 5 |
| 1/8 | 5 | 240–280 | 28 | $[4D,12D]$ | 6000 | 6300 | 15900 | 37 | 5 |
| 1/8 | 5 | 175–280 | 28 | $[12D,14D]$ | 24000 | 23760 | 110000000 | 1157 | 6 |
| 1/16 | 8 | 3–1300 | 48 | $[4D,9D]$ | 3600 | 3744 | 4500000 | 147 | 4 |
| 1/16 | 8 | 3–1300 | 48 | $[9D,14D]$ | 3600 | 3744 | 4500000 | 137 | 5 |
| 1/16 | 7 | 390–418 | 48 | $[4D,18D]$ | 6000 | 7620 | 20700 | 33 | 6 |
| 1/16 | 7 | 418–485 | 48 | $[4D,18D]$ | 6000 | 7620 | 20700 | 30 | 6 |
| 1/16 | 7 | 366–1300 | 18 | $[18D,19D-1]$ | 168000 | 192465 | 1680000000 | 6648 | 6 |
| 1/16 | 7 | 315–1300 | 48 | $[19D,21D]$ | 24000 | 27840 | 400000000 | 957 | 6 |

For each fixed $\delta,g$ the difference in (2) before maximizing is
affine in $h$. Both endpoints suffice, and only
$0\le g\le\lfloor(m+ib-1)/i\rfloor$ can have positive cost.
At fixed height both source dimensions are affine between consecutive
changes of $\lfloor(M-1)/D\rfloor$ or
$\lfloor(M-\delta-1)/D\rfloor$. The verifier jumps across the entire
integer interval of constancy of both floors, checking both ends.
For quarter-rate degree ten, (1) allows average contact exactly six
at $\delta=q$. Using a different slope on either side improves the
minimum of (2).

### Exact summation

For each fixed index cap, use the [gain layers](mca-higher-variation.md#4-summing-the-local-ranks-in-linear-time)
to compute the local dimension and its first moment in jet degree.
Here the gain-layer variable $g$ is independent of the site contact.
The number of pairs $2j+3l=u$ and their sum of $j+l$ are
quasipolynomials of period six and degrees at most one and two.
This follows by counting the $l$ of the appropriate parity up through
$\lfloor u/3\rfloor$. Their prefix sums weighted by $u^a$ have degree
at most $2+a,3+a$. For a gain layer the three prefix arguments are
$W-g$, $W-g-1$, and $W-g-\lfloor g/3\rfloor-1$. Negative arguments
give zero. Split at $4g=3W$ for the last argument. The middle argument
at $g=W$ uses the empty sum, also the polynomial continuation at $-1$
by the prefix recurrence. On each part and residue class modulo 18
the arguments have fixed residues modulo six. The layer count and
moment, after summing the allowed $s$, have degrees at most four and
five by the displayed gain sums in the cited argument.

For the global sums at total jet degree $t$ use the coefficient of
$X^W$ in the Gaussian binomial divided by $1-X$,
$$
 \frac{\prod_{a=1}^3(1-X^{t+a})}{(1-X)\prod_{a=1}^3(1-X^a)} .
$$
This counts partitions with at most $t$ parts of size at most three
and total at most $W$. Expand the numerator. Each term uses a
degree-three quasipolynomial of period six at $W-at-b$, zero for
negative arguments. This follows by summing the preceding pair count
with the two unit weights. Sum through $t=W$ and use the constant
layer size thereafter. Moments through order two suffice. The verifier
sums these polynomials exactly by forward differences and
$\sum_{j=0}^{s-1}\binom ji=\binom{s}{i+1}$. It compares both
calculations with direct summation on smaller inputs, and all uniform
rank pairs with the earlier linear-time algorithm.

## 3. Allocation of the interpolation steps

Use the exceptional charge (1), ordinary strip test (5), removal charge
(6) and direct counts (3) and (4) of
[higher variations](mca-higher-variation.md). All regular factors use
the highest jet, so each has index at least three. For a strict
assigned factor $f$ the [triple commutator](mca-two-stage.md#2-the-quarter-rate-transition)
gives $3\sum_I\nu_x(f)\le4(\Delta(f)-D)$. This implies
$\Delta(f)\ge4D+3$ and $\delta\ge4D$ on a nonempty product.
For a **single** such factor it also gives
$\sum_I g_x-\delta\le\lfloor(\delta-4D)/3\rfloor$.

The uniform profiles below give $(m,W,H)$ with
$V=\lfloor(mA-1)/D\rfloor$. Every ordinary profile has positive
surplus $\Sigma=S(mA;C)-nR(m;C)$. For each corner $(x,y,z,r)$ in
the verifier, apply the ordinary strip test when
$h\ge x,d\ge y,w\ge z,\delta\ge rD$. The verifier calculates the
loss for the entire telescope, checking
$$
 \eta\sum_{j\ge1} N\left(H-jx,\min\left(V-jy,
 \left\lfloor\frac{mA-1-jrD-(j-1)\eta}{D}\right\rfloor\right),
 W-jz\right)<\Sigma .
$$
Here $N$ counts scalar and jet monomials under the three indicated
caps and $\eta=\gamma$ except for the two indicated single-factor
tests. As in the earlier proof, use the current product for every
interpolation and the fixed entry product for the degree charge of
the round.

| Role | Quarter | Eighth | Sixteenth |
|---|---|---|---|
| Primary | 60,46,1936 | 61,58,2500 | 71,82,4540 |
| Early | 119,92,3500 | 121,118,5000 | 141,164,9000 |
| Middle | 1800,1404,120000 | 1200,1180,45000 | 1800,2088,150000 |
| Index reduction | — | 2200,2112,220000 | 9000,10260,4500000 |
| Short | 12000,9720,192000 | 6000,6060,112000 | 6000,7140,192000 |
| Tall | 6000,4710,5400000 | 12000,11520,20000000 | 9000,10260,4500000 |

The primary embedding has caps $(H,V,W+2)$. Use it for exceptions
and Early. For a transition into a body $(a,b',q')$ we require
$h\le a,d\le b',w\le q'-2$. The three tests at
$(a+1,1,3,4)$, $(b'+1,b'+1,3,b'+1)$, and
$(j,j,q'-1,\max(j,4))$ for $j=\lceil(q'-1)/3\rceil$ cover every
violation. Remove one omitted factor at each step, stopping if empty.
For every ordinary removal and every adaptive removal except the
last two quarter-rate rows, an entry body $(a,b',q')$ incurs cost
$$
 4k^3 P_3(a,b',q')\left\lceil\max(H/a,V/b',W/q')\right\rceil
$$
using the normalized volume from the
[regular removal proof](mca-third-quotient.md#regular-factors-removed-by-the-quotient-argument).
The hypothesis needed from the auxiliary is a proper cut containing
the assigned witnesses on the removed factor. Section 1 supplies it.
If different profiles can be used within a round take the largest
dilation, since the sum of removed factor degrees is bounded by the
entry divisor degree.

| Rate | Body after Early | Final body | Maximum index before direct alternatives |
|---|---|---|---:|
| 1/4 | $(640,34,12)$ | $(640,34,12)$ | 5 |
| 1/8 | $(1150,46,18)$ | $(535,28,12)$ | 6 |
| 1/16 | $(2200,85,24)$ | $(1300,48,12)$ | 7 |

**Quarter.** Middle uses $(2,2,6,4)$ until $w\le5$. At most one factor
remains. At $w=5$ use Tall with lower bound $6D$ when possible.
Otherwise use lower bound $4D$ and $\eta=\lfloor2D/3\rfloor$ by
the single-factor inequality. At $w=3,4$ take the Short and Tall
corners in the verifier and the quarter rows of (2). For degree ten
the upper interval ends at $11D$, where Tall takes over for $h\ge146$.
The new charge for the two rows with $d_0=10$ is proved below.

**Eighth.** Middle reaches the final body. The index reduction test
$(3,3,7,4)$ leaves $w\le6$. At $w=6$ on a single factor use Tall
with lower bound $7D$ or, below $7D$, with lower bound $4D$ and
$\eta=D$. At $w=5$ use Short at $(280,6,5,6)$, Tall at $(2,2,5,14)$
and the three eighth-rate rows of (2).

**Sixteenth.** Middle reaches the final body. For index reduction use
$(3,3,9,4)$ for $w\ge9$. At $w=8$ use $(3,3,8,14)$ above $14D$
and the two index-eight rows of (2) up through $14D$. These tests
apply to the **whole product**, including a possible pair. Their
dilations are no larger than the index reduction dilation. The product
enters with $w\le10$, so one deletion already gives $w\le7$.
At $w\le7$ on one factor use the Short and Tall corners in the
verifier and the remaining rows of (2). On the narrow interval
$18D\le\delta<19D$ we necessarily have $d\le18$. Price the corresponding
index-seven row in body $(1300,18,12)$, since it removes just this
single factor. The next row starts at $19D$.

**Alternatives.** After index reduction, if two factors remain, count
each directly **before** testing final auxiliaries. At eighth rate
their indices must both be three. At sixteenth rate they can be
$(3,3)$ or $(3,4)$. The verifier checks twice the maximum corresponding
direct cost. With one remaining factor, a successful final cut ends
the process. Otherwise use its direct cost. These last choices are
exclusive. All intervals are tested for every
$3\le w\le w_{\max},\ \lceil w/3\rceil\le d\le b',\ d\le h\le a$.
A triple escapes direct counting only if the eligible tests cover the
entire integer interval from $\max(d,4)D$ through the field-size bound.
Every current $\delta$ is below the prime by the primary cutoff.

## 4. Clearing the highest jet in the last quarter-rate auxiliary

Suppose $h\le175,d\le10,w=4$. Write the remaining factor as
$S U_3+F$ where $S$ has caps at most $(174,9,1)$ and is independent
of $U_2$. On the selected regular chart solve $U_3=-F/S$. Substitute
this into the proper auxiliary and clear $S^r$ with
$r=\lfloor W/3\rfloor$. This gives a nonzero equation in
$(Z,U_0,U_1,U_2)$ since the factor is irreducible and does not divide
the auxiliary. Each replaced $U_3$ saves one scalar-plus-jet degree,
one jet degree and three index units. Thus the new caps are at most
$$
                (H+174r,\ V+9r,\ W+r).
$$
In the embedding of caps $l=(174,9,2)$ either row requires dilation
at most $\lambda=207296252$. The normalized volume is
$3\cdot2^2(2\cdot174\cdot9-9^2)-3\cdot174\cdot2^3+7\cdot2^4/8
=32450$. To decompose a monomial under $\lambda l$, distribute the
copies of $U_2$ into separate slots, then the copies of $U_1$ with
two index units per slot. The jet degrees so far are at most two.
Distribute $U_0$ within the remaining jet capacities and finally $Z$
within the remaining scalar-plus-jet capacities. Consequently the
proper equation cuts a hypersurface of degree at most $\lambda\cdot32450$
in this embedding, or has no solutions.

Use the [low-index recurrence](mca-two-stage.md) on the chart.
With $D_0=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}$,
the derivative at order $3+j$ is $N_j/S^{j+1}$, where $N_0=-F$ and
$$
 N_{j+1}=S D_0N_j-F\partial_{U_2}N_j-(j+1)N_jD_0 S .
$$
Induction gives caps at most $(175,10,4)+jl$, so the four terminal
equations of orders $k$ through $k+3$ fit $(k+4)l$.
At a selected point the first three have rank three **in the ambient
chart** by [fixed-scalar rank](mca-third-quotient.md#rank-three-and-the-last-curve).
Thus no component of dimension at least two through such a point can
satisfy all four equations. Cut these properly by generic combinations
over the infinite field $\mathbb F_p(X)$, discarding components away
from the selected open. On a remaining curve use a proper cut if
possible. Otherwise it agrees locally with the ambient smooth solution
curve, and the persistence argument gives an affine polynomial family
with at most $n-A+1$ bad labels. A varying scalar on the curve forces
degree at least 174 since all its powers through 174 are in the
embedding, and $174(k+4)\ge n-A+1$. A constant scalar costs one.
There are therefore at most three further charges of $k+4$, giving
$$
      \lambda\cdot32450\cdot(k+4)^3
           =130114532686604160147490747643806400000 .
$$

## 5. Verification and scope

The verifier sums the exceptional, Early, Middle and applicable
index-reduction charges. It adds the largest final alternative and
compares against
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.

| Rate | Strip tests | Triples | Direct evaluations | Maximum direct at $(h,d,w)$ | Unused label budget |
|---|---:|---:|---:|---|---:|
| 1/4 | 14 | 62,317 | 12,237 | $(145,10,4)$ | 92784954321164213341114511263747376 |
| 1/8 | 11 | 56,803 | 32,109 | $(215,11,5)$ | 4907020659841350339525191921353249207 |
| 1/16 | 19 | 299,861 | 204,789 | $(365,18,7)$ | 402428721239898557522794639355991714 |

In each case the largest final alternative is the largest direct
count. This proves safety through $n-A$ errors. The
[interleaving theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean)
extends it to positive width.

```sh
python3 -B scripts/probes/probe_mca_adaptive_contact.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaAdaptiveContact.lean
```

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaAdaptiveContact.lean)
proves the truncation sum and the existence of a nonmultiple for
arbitrary site-dependent image spaces and injective multiplication
maps given the dimension bounds. It checks the final budgets on the
supplied maxima. The chart, exact rank formula, degree arguments,
identification of the spaces and application to all witnesses are
written mathematics. The [exact verifier](../../../scripts/probes/probe_mca_adaptive_contact.py)
checks the dimensions, endpoint comparisons, interval coverage and
label bounds. This is separate from an end-to-end theorem on MCA.

### Accounting for different costs across sites

The verifier above charges every site the largest local codimension.
The [binary companion argument](../../wiki/prize-companion.md#the-next-binary-proposal)
suggests a refinement. Write $c_x=\dim W_x-\dim U_x$ for the cost of
asking that the evaluation at $x$ lie in the image of an injective map
$U_x\to W_x$. The lemma `adaptive_step_sum` needs only
$\dim B+\sum_x c_x<\dim V$. Here $B$ is the subspace of forbidden
multiples in the source $V$.

For example, take two sites of costs zero and two, a three-dimensional
source and a zero forbidden subspace. The exact cost is two, so there
is a nonzero solution. Charging both sites two would require four
dimensions of slack.

The lemma `adaptive_step_grouped` permits an integer base $b$ and
corrections $d_j$ on finite sets $S_j$. Given
$c_x\le b+\sum_{j:x\in S_j} d_j$ for every site, it suffices that
$$
  \dim B+n b+\sum_j |S_j|d_j < \dim V.
$$
The corrections can be negative. Injectivity keeps each actual cost
nonnegative. The sets may overlap if the pointwise bound includes all
applicable corrections. Applying this refinement to the table above
would require bounds on the distribution across **all** $n$ sites.
Equation (1) only controls the retained $A$ sites. The reported
numerical bounds therefore stay unchanged.
