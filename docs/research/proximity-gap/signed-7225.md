# Signed comparisons for weights nine and ten at 722,500,000 hits

Use the [packed half-rate setting](primary-7225.md) with one centre,
any positive interleaving width and any injective grid over a prime
field whose size is at least the BLS scalar prime. Put
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad A=722500000,\quad
 \alpha=A/n,\qquad \gamma=A-D+4=185629093.
$$
For one primitive irreducible fourth-order equation $H$ of total
jet degree $d$, derivative weight $w$ and last degree $q$, the table
bounds distinct regular trajectories of degree at most $D$ with at
least $A$ hits.

| $w$ | $q$ | $d$ | Uniform upper bound |
|---:|---:|---:|---:|
| 9 | 1 | 24–27 | 8753543108467532390229449244686745654 |
| 10 | 1 | 22–27 | 3770150273819465109511321220407956876 |
| 10 | 2 | 22–27 | 7540300547638930219022642440815913697 |

This written argument excludes these triples from the reduction.
It imposes no restriction on discounted excess or Taylor independence.

## The grade test

Write $\Delta=dD-w+e$ for discounted degree, $e\ge0$, and let
$\mu$ be the maximum of $3t+2x$ over its monomials, where $t$ is
total jet degree and $x$ counts positive slots with multiplicity.
The following lower bounds on $\mu$ already suffice for one proper
section at weight ten, for both last degrees.

| $d$ | $\mu$ at least | $\lfloor S/\mathcal L\rfloor-\gamma$ |
|---:|---:|---:|
| 25 | 94 | 620611 |
| 26 | 92 | 287306 |
| 27 | 85 | 260971 |

Indeed apply the [cofactor test](primary-w-half.md#which-factors-can-remain)
with just [support L](primary-7225.md#degree-cutoffs), order $480000$,
weight $W=353662$, degree $645846$, last cap $66060$, grade cap
$2264404$ and surplus $S=12757036155549714715410235225433569218$.
If a regular trajectory avoids the maximizing cofactor, marking $A$
hits forces $S\le\gamma\mathcal L$. For the mass $\mathcal L$ sum the
counts after subtracting $j(w,d,1,\mu_{\min})$ from the four caps,
$j\ge1$. Retain only degree $t$ satisfying
$$
 3t+(3d+1)j\le\lfloor3(480000A+W+\gamma)/D\rfloor.
$$
This uses $\Delta+w+\gamma\ge(d+1/3)D$ since $3\gamma>D$.
Using one instead of the actual last degree can only enlarge the mass.
The strict comparisons therefore force the whole population onto that
cofactor section.

## One coefficient and the moment rows

Use the [weight-nine Newton calculation](nine-ranges.md#one-coefficient-and-its-newton-polygons)
and its [weight-ten extension](ten-ranges.md#the-common-coefficient-argument).
Take a shortest positive-slot monomial of weight $w$ with nonzero
coefficient $B(X,Y_0)$, of length $r$. Remove at most $d-r$ polynomial
roots of $B(X,f)=0$. Group the primitive factors of $B$ over the
algebraic closure of constants by distinct multiplicities $\lambda_i$.
Each group $F_i$ is squarefree with ordinate degree $t_i$ and height
$t_iD+E_i$ for weights $(1,D)$. In particular
$$
 \mu\ge\max(3d,3(r+\deg_{Y_0}B)+2r),\qquad \mu\le3d+2w.
$$

Initially discard the groups with $t_i=1$. Retain $t_i$ copies of
each other $\lambda_i$ in a partition $\pi$ and let $d_0=r+\sum\pi$.
If $d_0\le21$, choose only $722000000$ hits per trajectory. The
[weight-nine ranges](nine-ranges.md#successive-deficit-ranges)
and [weight-ten ranges](ten-ranges.md) then use at most 59 and 11
sections respectively. Here we apply just their retained-degree
moment calculations. The actual degree can be larger because
discarded groups are paid by evaluation and the support reductions
are lower bounds. We charge every section at the actual $d$ below.

For $d_0\ge22$ mark $A$ hits. Use the same two loss tables and
the same integer [moment inequalities](nine-ranges.md) with
denominator $M=10^9$. In the lower bound on expected deficit
$u_f=\Delta+\gamma-\sum_{a\in I_f}g_a$ use the constant
$(d_0-1)D+A-6$ for both weights. This weakens the weight-nine
constant by one. Use the [eight-interval estimate](nine-ranges.md#occupied-orders-in-eight-intervals)
at $(320000,235968,429120,43904,1510720)$. Its old curvature bounds
remain valid since the maximum positive displacement $320000(1-\alpha)$
decreases. Increase its surplus by $320000\cdot500000 Z$, update
$\alpha,\gamma$ in all the moment and interval tests and use support
reductions $j(9,d_0,1,3d_0+2r)$ for both weights. All four reductions
are conservative by the chosen coefficient. For each partition
outside the signed table the verifier constructs the successive
ranges through zero. It checks the endpoint and interior minima
of each local quadratic, including prices supplied in the data file.

## Groupwise charges

For the signed table put back every possible singleton group. Its
multiplicity must be absent from $\pi$ and the added multiplicities
are distinct with sum at most $d-d_0$. Now put
$m_0=\sum_i\lambda_i t_i=\deg_{Y_0}B$ over all groups. At each mark
write $h$ for content order, $a_i$ for the ordinary clipped order
and $V_i$ for the sum of the second coordinates of the fractional
packets of $F_i$. The multiplicity of the marked root on specialization
is $a_i+V_i$ since each packet $(u,v)$ contains $u+v$ roots and
contributes $u$ to the clipped order. Put $I_i=1$ when this
multiplicity equals $t_i$, and zero otherwise.

In one group abbreviate $F=\sum_{j=0}^t A_jY_0^j$ and
$R=-A_{t-1}/(tA_t)$. At a full fibre $I=1$ the primitive
specialization has unit leading coefficient and $R$ specializes to
the mark. Exclude the one possible trajectory equal to $R$ per
group. For any remaining trajectory $tA_t f+A_{t-1}$ is nonzero
of degree at most $D+E$. Its zeros include all full fibres among
the marked hits. Thus
$$
 \sum I\le n-A+D+E.
$$

For a selected group with $t\ge2$ also consider
$$
 J=(tA_t)^t F(X,R)/A_t .
$$
This is polynomial of degree at most $tD+tE$. For $j<t$ the
summand has $j$ factors of $A_{t-1}$ and $t-j-1$ factors of $A_t$
besides $A_j$ and constants. The top summand is $(-A_{t-1})^t$.
If $J\ne0$, its order at a full fibre is at least the clipped order
$a_i$, by substituting a regular function specializing to the mark.
Consequently $\sum I_i a_i\le t_iD+t_iE_i$.
If $J=0$ identically then multiplicity $t-1$ is impossible.
With a unit leading coefficient the mean of $t-1$ copies of the mark
and one distinct root is neither root. With vanishing leading
coefficient, multiplicity $t-1$ requires $A_{t-1}$ nonzero there,
and the surviving terms give $(1-t)(-A_{t-1})^t\ne0$.
These calculations use $t$ below the characteristic.

## Signed rows and population

Use the [signed quotient](tilted-sixteenth.md#signed-quotient)
on the indicated support of order $m$, with optional grade cap.
Write $Z,T,U,R$ for count, degree sum, weight sum and triangular
rank. Prime the quantities after subtracting $(w,d,q)$ and, when
present, the actual grade $\mu$. Set $Y=Z'$, $z=R'(m)-R'(m-1)$ and
$$
 F_0=mA(Z-Y)-D(T-T')+U-U'+(dD-w)Y-n(R(m)-R'(m)).
$$
Since $g_a\le d+w<m$ by primitivity, convexity gives a proper
section if $F_0+eY>z\sum g_a$.

Use the [Newton faces](nine-ranges.md#one-coefficient-and-its-newton-polygons)
for all groups to bound $g_a$. Charge the pair terms $C_{ij}$,
the indicators $I_i$ and optionally the selected centred term above,
in that order. Write $c_j$ for these local charges and
$B_j+\sum_i H_{ij}E_i$ for their total budgets. For the zero
alternative of the centred term omit its charge and delete the
forbidden specializations. Check both alternatives for the same
group. Require nonnegative integer prices satisfying
$$
 Mz/Y\le H_*\le M,\qquad
 \sum_j u_j H_{ij}\le H_*\lambda_i,\qquad
 b+H_*h+\sum_j u_j c_j\ge Mzg_a/Y.
$$
For each run of unchanged Newton loss only the first content order
is needed by $H_*\ge Mz/Y$. Reconstruct the least nonnegative
integer intercept $b$ from all local inequalities. By additivity
of height, $\sum h+\sum_i\lambda_i E_i\le(d-r-m_0)D+e$.
Thus the sufficient strict comparison is
$$
 MF_0>Y\left(nb+H_*(d-r-m_0)D+\sum_j u_j B_j\right).
$$
The verifier visits every integer grade between the displayed lower
and upper bounds outside the grade test, allowing different prices
at different grades. Its 214 stored rows use inclusive grade
intervals. Each specifies $(w,d,q,r)$, the full partition, the
grade endpoints, the support, the zero-based group index (or $-1$
for no centred term) and one or two price vectors ending in $H_*$.
Groups are in increasing multiplicity order and pair charges use
lexicographic upper-triangular order. In a pair of vectors the first
handles $J\ne0$ and the second $J=0$. These rows give 1123 strict
comparisons with minimum margin, divided by $MY$ and rounded down,
of 489133 at weight ten and degree 25.

Finally use the [regular graph bound](nine-ranges.md#regular-population)
and the dimension-three differential cut with filtration $(d,w+1)$.
All supports except L fit degree and weight caps $(429120,235968)$.
The graph costs a factor $q$ for $q\le2$, and the total number of
exceptions from coefficient roots and group means is at most $2d$.
Set $s_9=59$ and $s_{10}=19$, allowing up to 19 new moment sections.
By nonnegativity of the mixed degree coefficients a common ceiling is
$$
 2d+\left\lceil q(k+80)^3\max\left\{
 s_w\Phi(d,w+1;d,w;429120,235968),
 \Phi(d,w+1;d,w;645846,353662)\right\}\right\rceil.
$$
The support degrees fit below $k-2600$, $6A\ge n$, $10(A-k)\ge n$
and the charges are below the characteristic.

The [verifier](../../../scripts/probes/fourth_order_lists/signed_7225.py)
reads the [integer prices](../../../scripts/probes/fourth_order_lists/signed_7225.json)
and exposes the ceiling as `cost(d,w,q)`. Run with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/signed_7225.py
