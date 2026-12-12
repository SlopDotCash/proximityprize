# A signed comparison and a hit moment for the degree-seventeen linear factor

Take $n=2^{30}$, $k=2^{29}$, $D=k-1$, $A=723120000$ or $723060000$
and $\gamma=A-D+4$. Use the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
of [the half-rate argument](hermite-half.md), over a prime field
$p\ge P_{\rm BLS}$ with any injective grid and any positive interleaving
width. This calculation concerns **one regular deletion**. It gives
no primary interpolation or global list bound at these agreements.

Suppose the remaining primitive product $G$ has total jet degree 17,
derivative weight 8 and degree one in $Y_4$. Every factor uses $Y_4$,
so there is a single irreducible factor over the function field.
For a jet monomial write $t$ for its degree, $x$ for the number of
positive-slot letters and $w$ for its weight. The maximum $\mu$ of
$3t+2x$ satisfies $51\le\mu\le67$, since $x\le w\le8$. Write
$\Delta$ for the degree with weights $1,D,D-1,\ldots,D-4$ on
$X,Y_0,\ldots,Y_4$ and put
$$
 e=\Delta+8-17D\ge0,\qquad E=600000000.
$$
For **all** such grades and excesses, the population of regular
solutions of degree at most $D$ with at least $A$ agreements is at most
$$
 4256121536016157611667414901888778254.
$$
The initial singular locus is charged separately.

Write $g_a$ for the free forward order of $G$ at site $a$.
Then $0\le g_a\le25$. Indeed after translating the ordinate, primitivity
gives a term of parameter exponent zero. In its
[homogeneous block](top-jet-contact.md#why-two-units-of-contact-cost-one-power-of-the-site-parameter)
the forward order is at most the total jet degree plus eight, by
invertibility of the triangular change and weight at most eight.
For any $A$ hits $I_f$ on a regular word $f$,
$\sum_{a\in I_f}g_a\le\Delta+\gamma$. The separant evaluated on
$f$ is nonzero and has degree at most $\Delta-D+4$. Varying the last
free parameter in the forward chart shows its order at each hit is
at least $g_a-1$.

## A signed comparison for unbounded excess

At $e\ge E$ take the Linear support parameters
$$
 (m,W,v,c,C)=(5120000,3748800,6897440,695200,24155200)
$$
and $I=5503000$, $b=28250$, $J=125000$. Here $m$ normalizes
the margins. At step $0\le j\le J$ the caps on $w,t$, last exponent
and $3t+2x$ are
$$
 (W,v,c,C)-j(8,17,1,\mu).
$$
Let $Z_j$ count these jets, $C_j$ sum $Dt-w$ on them, and $R_j(g)$
be the [exact enlarged local rank](triangular-contact.md#formula)
at order $I-(b+j)g$. The order stays positive through $g=25$.
The grade cap is an upper bound on $x$ at each $t$ and is preserved
by ordinate translation. The enlarged space allows arbitrary local
coefficient powers, so the terminal rank can be subtracted exactly.

On every chosen hit set the sum of local orders is at least
$L_j=IA-(b+j)(\Delta+\gamma)$. The
[signed quotient](tilted-sixteenth.md#signed-quotient)
applies at each step. Multiplication by $G$ gives exactly the stated
cap drops by additivity of the gradings, and lowers the required
multiplier order by $g_a$ at each site. If no step gives a proper
cut on the regular population then for $0\le j<J$
$$
 L_j(Z_j-Z_{j+1})-C_j+C_{j+1}+\Delta Z_{j+1}
 \le\sum_a\big(R_j(g_a)-R_{j+1}(g_a)\big).
$$
In particular this does not require nonnegative $L_j$. In the
[polynomial lift](tilted-sixteenth.md#a-polynomial-lift-with-the-same-margin)
take a common large cutoff $H$ making all coefficient widths
nonnegative and $H\ge L_j$. Forcing the evaluations on a basis of
at most $Z_j-Z_{j+1}$ trajectory rows to vanish costs at most
$H-L_j$ conditions per row after imposing the local quotient
conditions. Subtracting the $(H-\Delta)Z_{j+1}-C_{j+1}$ global
multiples cancels $H$.

Summing and collecting adjacent terms gives a contradiction if
$$
 L_0Z_0-C_0-\gamma\sum_{j=1}^J Z_j-L_JZ_J+C_J
 -n\max_{0\le g\le25}\big(R_0(g)-R_J(g)\big)>0.                   \tag{1}
$$
The terminal term keeps its sign without width clipping. The left
side is affine in $e$ with slope $JZ_J-b(Z_0-Z_J)$. The verifier
checks $\lfloor JZ_J/(Z_0-Z_J)\rfloor\ge28330>b$ for all 17 grades,
and tests (1) at $E$. The count of the sum uses a sixth lattice
coordinate $1\le j\le J$ with the four displayed cap drops.

## Small excess and the top coefficient

Let $e<E$. Choose a shortest positive-slot monomial of weight eight
with nonzero coefficient $B(X,Y_0)$, of length $r$. Since at most
one letter is in slot four, $3\le r\le8$. Exclude at most $17-r\le14$
polynomial roots of $B$. As in [the hit moment argument](linear-hit-moment.md#removing-degree-one-groups)
write $B$ over the algebraic closure of the constants as content times
$\prod F_i^{\lambda_i}$, grouping primitive factors of equal multiplicity.
Write $d_i=\deg_{Y_0}F_i$ and $E_i=\deg_{(1,D)}F_i-d_iD$.
Keep groups with $d_i>1$ and set
$$
 m_0=\sum_{\rm kept}\lambda_i d_i,\qquad
 l=\sum_{d_i=1}\lambda_i,\qquad
 T=(17-r-m_0-l)D+e-\sum_{d_i=1}\lambda_i E_i .
$$
The grade satisfies $\mu\ge5r+3m_0$ by the leading ordinate term of
$B$. Choose one scheme per factor, including when the actual grade
is larger than the lower bound used.

| Condition | Lower grade $\mu_0$ | Gap $U$ | Moment $Q$ |
|---|---:|---:|---:|
| $5r+3m_0<56$ | 51 | 13,500,000 | 0.45420 |
| $5r+3m_0\ge56$ | 56 | 12,350,000 | 0.45412 |

Call a word tight if some $A$ hits have total contact at least
$\Delta+\gamma-U$. Choose such hits for each tight word. For any
distribution on these words after the exclusions put
$p_a=\Pr(a\in I_f)$. We show $\sum p_a^2>nQ$.

At a site write $h$ for content order and $a_i,a_i+b_i$ for the
minima of $u+j,2u+j$ on terms of translated parameter and ordinate
exponents $u,j$ in $F_i$. Set
$g'=(g_a-\sum_{d_i=1}\lambda_i a_i)_+$. Each nonzero evaluation
on a word bounds $\sum_a p_a a_i\le d_iD+E_i$, with the site index
on $a_i$ suppressed. Since $\deg_{(1,D)}B\le(17-r)D+e$, weighted
degree additivity and subtraction of the discarded evaluations give
$$
 \sum_a h+\sum_{\rm kept}\lambda_i E_i\le T\le(17-r-m_0)D+E,\qquad
 \sum_a p_a g'_a\ge(r+m_0-1)D+A-4-U+T.                         \tag{2}
$$
The constant $-4$ comes from $-8+4$ in $\Delta+\gamma$.

Use the [length bands](linear-hit-moment.md#a-local-estimate-sensitive-to-length)
and [two local minima](stopped-half.md#the-retained-linear-factor-of-weight-eight).
Those local arguments use only weight, last degree and length.
With $x_0=\sum_{\rm kept}\lambda_i a_i$, $y_0=\sum_{\rm kept}\lambda_i b_i$,
the upper bound for $g'$ is
$$
 \min\left\{
 x_0+h+r-L_r(h+x_0),\
 x_0+y_0+2h+r-\min_{h\le u\le h+y_0}(u+L_r(u)),\
 m_0+r+h-L_r(h)
 \right\}.
$$
Use the [pair charges](linear-hit-moment.md#a-strict-discriminant-inequality)
for kept indices $i\le j$, writing $\epsilon_{ij}=\mathbf1_{i=j}$.
They are $C_{ij}=a_i a_j+b_i b_j-\epsilon_{ij}a_i$ with two possible
extra units on the diagonal.

* Add one for $h=0$ and $g'>m_0-\lambda_i(d_i-a_i-b_i)$.
* For length six and partition $(3,3,3)$ add one at
  $(a_i,b_i,h,g')=(2,1,1,13)$ by the
  [cubic discriminant](repeated-cubic-half.md#a-local-constraint-on-the-cubic).
  The proof allows discarded degree-one groups.

Thus $\sum_a C_{ij}\le d_i(d_j-\epsilon_{ij})D+
(d_j-\epsilon_{ij})E_i+(d_i-\epsilon_{ij})E_j$.

## Checking the moment and interpolation

Each [dual row](../../../scripts/probes/fourth_order_lists/seventeen_linear.json)
gives $r$, the partition with $d_i$ copies of each retained
$\lambda_i$, and integers $(c_0,s,q,z,(u_{ij}),(v_i))$ in increasing
multiplicity order and upper triangular pair order. All except $s$
are nonnegative. With $M=10^{10}$ check
$$
 c_0+sp_a+qp_a^2+\sum u_{ij}C_{ij}+p_a\sum v_i a_i+
 (M+z)h-Mp_a g'\ge0.
$$
Enumerate all $0\le a_i\le d_i$, $0\le b_i\le\min(a_i,d_i-a_i)$,
$0\le h\le r$ and every integer contact through the local ceiling.
Test the endpoints and any interior minimum on $[0,1]$.
For $h\ge r$ the ceiling is $x_0+h+r$ and the bonuses vanish,
so the worst contact grows by one per step at cost at least
$M(1-p_a)+z$. The 303 partitions across lengths, including empty
ones, require 665,099 configurations.

Supposing $\sum p_a^2\le nQ$, sum the dual inequality using the
pair and evaluation bounds. The verifier checks that the coefficient
of each $E_i$ is at most $(M+z)\lambda_i$. Apply (2) to absorb
content and these heights. The resulting upper bound on
$M\sum_a p_a g'_a$ falls short of the lower bound by at least
$$
 M((r+m_0-1)D+A-4-U)-c_0n-sA-qQn-z((17-r-m_0)D+E)
 -D\left(\sum u_{ij}d_i(d_j-\epsilon_{ij})+\sum v_i d_i\right).
$$
This difference is positive in every case.

Use half of each Linear parameter for each of the two populations.
For non-tight words use uniform order $m$ on that smaller support
with allowance $\eta=\gamma-U$. For tight words use $\eta=\gamma$
and [minimum-norm orders](stronger-linear-half.md#two-preimages-per-positive-tuple)
with variance threshold $V_0=Q-(A/n)^2>0$. Specifically, let $Z$ be
the smaller jet count, $J_0$ twice the positive-tuple count under
the weight and last caps, and $l_0$ the nearest integer to $Z/J_0$.
The weighted cutoff is $(m-1)A+\lfloor nl_0V_0\rfloor$ with rank
debit $J_0(n/8+nl_0^2V_0/2)$. Both use the
[full width loss](stopped-half.md#shared-parameters-and-width-count)
at $(17,8,1,\mu_0)$ with slope $\lfloor6\eta/D\rfloor/6$ and
excess lower bound zero. Each successful comparison cuts the same
irreducible factor properly on its own population.

The following floors divide the moment difference by $M$ and
interpolation margins by the respective $mZ$.

| Test | $A=723120000$ | $A=723060000$ |
|---|---:|---:|
| Minimum moment difference | 1,295,737 | 470,525 |
| Non-tight, grade bound 51 | 67,786 | 8,955 |
| Tight, grade bound 51 | 54,296 | 15,956 |
| Non-tight, grade bound 56 | 61,182 | 2,324 |
| Tight, grade bound 56 | 42,968 | 4,618 |
| Minimum of (1) | 57,080 | 5,494 |

The limiting moment case has length seven and seven unit parts.
The minimum signed comparison is at grade 65 and contact 14.

## Population and replay

Apply the [regular three-dimensional cut](differential-cuts.md#a-three-dimensional-component)
with $H_0=G$ and filtration caps $(17,9)$. Only regular trajectories
are being counted, so no leading or singular complement is added.
Each proper cut with auxiliary caps $(v,W)$ costs at most
$4(k+80)^3\Phi(17,9;17,8;v,W)$ by the
[deletion charge](half-cuts.md#charges). Here $6A\ge n$,
$10(A-k)\ge n$, all initial levels are below $k-2600$ and the
charge is below $p$. The auxiliary coefficient heights from the
polynomial lift do not enter the filtration over the function field.

Large excess uses one full support. At smaller excess the two half
supports give the same charge by linearity, plus at most 14 exceptions.
The resulting ceiling fits the single Linear allowance at $(39,11)$
of $23986409021578639319305904974158888960$.

Run the [verifier](../../../scripts/probes/fourth_order_lists/seventeen_linear.py)
with assertions enabled. It also compares the accelerated and direct
rank counts at contact 14 for the initial support and terminal
grades 64 and 65.

    python3 -B scripts/probes/fourth_order_lists/seventeen_linear.py
