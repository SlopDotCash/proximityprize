# A common weight-nine moment test at half rate

At **723,075,000 agreements** one coefficient certificate covers the
last-linear weight-nine branch in every degree from 10 through 15,
including every grade and degree excess. This note also verifies
the ordinary comparisons, the signed rows listed below, the retained
degree-sixteen comparison and quadratic covariance. The
[exact verifier](../../../scripts/probes/fourth_order_lists/nine_moment_half.py)
checks these parts of a deletion schedule. The primary construction,
remaining cells and total population bound are separate inputs.

## Setup

Take any injective grid over a prime field with $p\ge P_{\rm BLS}$,
any positive interleaving width and any received word. Use
[scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
over $F$ and the [regular product setup](repriced-half.md#deletion-comparisons)
with
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad A=723075000,\quad
 \gamma=A-D+4=186204093.
$$
After reserving singular solutions and factor intersections, let $G$
be the current primitive squarefree product of distinct irreducibles
over $F(X)$ involving $Y_4$. Write $(d,w,q,\mu)$ for its maxima
of total jet degree $t$, derivative weight, last degree and grade
$3t+2x$ with $x$ counting positive slots. Write
$\Delta=dD-w+e$ for discounted degree, $e\ge0$, and assume
$\Delta+4<p$. The forward orders $g_a$ are at most $d+w$ by
[primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary).
Their sum over any $A$ selected hits of a regular solution is at
most $\Delta+\gamma$ by the [separant bound](dual-sixteenth.md#the-dual-comparison).

An auxiliary on the whole regular population missing a factor lets
us cut on that factor and restart with the other factors. We use
separate subpopulation auxiliaries only on irreducible products.
The condition $q=1$ already implies irreducibility.

## Weight-nine coefficient

Suppose $(w,q)=(9,1)$, $10\le d\le15$. Set
$$
 U=20000000,\qquad Q=45420/100000,\qquad E_d=(15-d)D+900000000 .
$$
First take $e<E_d$. A tight word has some set $I$ of $A$ hits with
$\sum_{a\in I}g_a\ge\Delta+\gamma-U$. Fix such a choice on each
tight word. We prove that after at most twelve exclusions every
probability distribution on these words has
$\sum_a p_a^2>nQ$, where $p_a$ is the probability of marking site $a$.

Choose a shortest positive-slot monomial of weight nine with nonzero
coefficient $B(X,Y_0)$ in $G$. Its length $r$ is between three
and nine. For every term $T^u(Y_0-y_a)^j$ of $B(a+T,Y_0)$ after
translation into powers of $Y_0-y_a$, we have
$$
                 g_a\le j+r+u-L_r(u).                         \tag{1}
$$
Use these entries starting at zero and then zeros.

| $r$ | $L_r$ |
|---:|---|
| 3 | 3, 2, 1 |
| 4 | 4, 2, 1, 1 |
| 5 | 5, 3, 2, 1, 1 |
| 6 | 6, 3, 2, 1, 1, 1 |
| 7 | 7, 4, 2, 2, 1, 1, 1 |
| 8 | 8, 4, 3, 2, 1, 1, 1, 1 |
| 9 | 9, 5, 3, 2, 2, 1, 1, 1, 1 |

Indeed use the [homogeneous block argument](linear-hit-moment.md#a-local-estimate-sensitive-to-length)
with degree $t=j+r$ and weight minus coefficient exponent $9-u$.
In the translated coordinates $H_i=(-1)^iT^iY_i$ the block after
removing $T^{u-9}$ has weights from $9-u$ through nine. In
$V_i=\sum_{l=0}^i H_l$ it has weights at least $g_a+9-u-t$
and at most nine, proving the zero-loss bound. For positive
$L=L_r(u)$ a violation requires $V$-weights $10-L$ through nine.
Set $V_0=H_0=1$ and enlarge to all monomials in that range
with last exponent at most one. Expand each as a column in the
$H$-basis. Rows of weight below $9-u$ must vanish on the coefficient
vector, as must weight-nine rows of length below $r$ by minimality.
For each entry the verifier checks that these rows span all weight-nine
rows of length $r$, contradicting the chosen coefficient. The rational
pivots have nonzero numerators and denominators of magnitude below
$2^{200}$, so elimination works in every sponsor characteristic.

## From height to hit moments

Discard the polynomial roots of $B(X,f)$, at most
$m_0=\deg_{Y_0} B\le d-r\le12$. Over the algebraic closure of the
constant field factor $B=c(X)\prod_i F_i^{\lambda_i}$ into primitive
squarefree groups of equal multiplicity. Write
$d_i=\deg_{Y_0} F_i$, $E_i=\deg_{(1,D)}F_i-d_iD$, $h=\operatorname{ord}_a c$.
Let $a_i,a_i+b_i$ minimize $u+j,2u+j$ over translated terms of
$F_i$. These minima add on products and
$0\le b_i\le\min(a_i,d_i-a_i)$. The nonzero evaluations give
$\sum_a p_a a_i\le d_iD+E_i$.

Keep groups with $d_i\ge2$, writing
$$
 m=\sum_{\rm kept}\lambda_i d_i,\quad
 T=(d-r-m_0)D+e-\sum_{d_i=1}\lambda_i E_i,\quad
 g'=\left(g_a-\sum_{d_i=1}\lambda_i a_i\right)_+ .
$$
As $\deg_{(1,D)} B\le(d-r)D+e$, height additivity gives
$$
 \sum_a h+\sum_{\rm kept}\lambda_i E_i
 \le T\le(15-r-m)D+900000000.
$$
Subtract the degree-one evaluation bounds from expected tight contact.
Using $-9+4=-5$ gives
$$
             \sum_a p_a g'\ge(r+m-1)D+A-5-U+T.               \tag{2}
$$

Put $x_0=\sum_{\rm kept}\lambda_i a_i$ and
$y_0=\sum_{\rm kept}\lambda_i b_i$. Applying (1) to the
[two minima and the content term](stopped-half.md#the-retained-linear-factor-of-weight-eight)
gives
$$
 g'\le\min\left\{
 x_0+h+r-L_r(h+x_0),\
 x_0+y_0+2h+r-\min_{h\le u\le h+y_0}(u+L_r(u)),\
 m+r+h-L_r(h)
 \right\}.                                                   \tag{3}
$$
For the first two bounds take the least $T$-exponent among
minimizers, which adds on products. A discarded linear group
contributes exponent zero, since its specialized root multiplicity
equals $a_i$ and $b_i=0$. For each kept group that exponent is at
most $a_i$ for the first minimum and at most $b_i$ for the second,
the latter by $u+j\ge a_i$. For the third bound use the least
ordinate exponent at $T^h$. This also shows that at $h=0$,
$g'\le\sum_{\rm kept}\lambda_i s_i$ for specialized root
multiplicities $s_i$. All three ceilings are nonnegative.

For kept pairs $i\le j$ use $\epsilon=[i=j]$ and
$$
 C_{ij}=a_i a_j+b_i b_j-\epsilon a_i+
 \epsilon[h=0,\ g'>m-\lambda_i(d_i-a_i-b_i)].
$$
By the [strict diagonal bound](linear-hit-moment.md#a-strict-discriminant-inequality),
$$
 \sum_a C_{ij}\le d_i(d_j-\epsilon)D+
 (d_j-\epsilon)E_i+(d_i-\epsilon)E_j.
$$
Indeed the indicator forces $s_i>a_i+b_i$ by the preceding
specialization bound. No repeated-cubic bonus is used here.

Each [integer certificate](../../../scripts/probes/fourth_order_lists/nine_moment_half.json)
specifies $r$, a partition with $d_i$ copies of each kept $\lambda_i$,
and coefficients $c_0,s,q_0,z,(u_{ij}),(v_i)$ in increasing
multiplicity and upper triangular pair order. All except $s$ are
nonnegative. With $M=10^{10}$ the verifier checks for $0\le p_a\le1$
$$
 c_0+sp_a+q_0p_a^2+\sum u_{ij} C_{ij}
 +p_a\sum v_i a_i+(M+z)h-Mp_a g'\ge0 .
$$
It enumerates $m=0,\ldots,15-r$, including the empty partition,
all allowed minima, $0\le h\le r$ and every integer contact through
(3). Test the two endpoints and any interior quadratic minimum.
For $h\ge r$ the ceiling is $x_0+h+r$, all indicators vanish and
an additional content order at maximum contact costs
$M(1-p_a)+z\ge0$.

Suppose $\sum_a p_a^2\le nQ$. After summation and the pair and
evaluation bounds, the verifier checks that each $E_i$ has
coefficient at most $(M+z)\lambda_i$. Hence $M\sum_a p_a g'$ is
at most
$$
 nc_0+As+nQq_0+D\sum u_{ij}d_i(d_j-\epsilon)
 +D\sum v_i d_i+(M+z)T.
$$
Subtract this from $M$ times (2) and use the upper bound on $T$
in the remaining $-zT$. Over 189 partitions and 251,231 local
checks the minimum resulting difference divided by $M$ rounds down
to **47,486,037**, at $r=3$ and partition $(3,3,3,3)$.
This contradiction proves the moment claim.

## Weight-nine deletion

Use half of Linear in all five entries, in order of local order,
weight, total degree, last degree and grade,
$$
                  (2560000,1874400,3448720,347600,12077600).
$$
Use the [ordinary comparison](stopped-half.md#shared-parameters-and-width-count)
with slope $\lfloor6(\eta+e_0)/D\rfloor/6$ for allowance $\eta$
and excess lower bound $e_0$ unless stated otherwise. Its floor
is the surplus after loss divided by order times support size,
rounded down. For $e<E_d$ use $\eta=\gamma-U$ on the complement
of tight words. On tight words after exclusions use
[weighted interpolation](weighted-curvature.md#weighted-interpolation)
with variance threshold $Q-(A/n)^2$ and allowance $\gamma$.
The moment proof applies to the minimum-norm distribution in
particular. Both tests use lower bounds $(10,9,1,30)$ with $e_0=0$.
They give floors **62518** and **67956**.

For $e\ge E_d$ use one comparison with allowance $\gamma$,
lower bounds $(d,9,1,3d)$ and $e_0=E_d$. In degree order 10 through
15 the floors are $24080,24977,26036,27308,28862,30805$.
The excess is fixed for the factor, so either branch costs at most
$$
 2J_{\rm Linear/2}(15,9)+12=
 5154097570922994809328544500449280012
 <J_{\rm Linear}(39,11)=23986409021578639319305904974158888960
$$
in the [population ledger](repriced-half.md#population-and-arithmetic).
The entire last-linear product is removed.

## Ordinary comparisons

Use the [ordinary supports](repriced-half.md#ordinary-tests)
with Middle variant replaced by $(256000,184320,345088,28400,1208320)$.
This keeps its two geometric caps. The following entries give lower
bounds on the four degrees, with $e_0=0$ and $\eta=\gamma$ except
where specified.

| Support | $(d',w',q',\mu')$ | Floor |
|---|---|---:|
| Light | $(3,12,2,15)$ | 71264 |
| Light | $(4,12,1,12)$ | 85212 |
| Low contact, $\eta=4$ | $(1,4,1,3)$ | 2081870 |
| Middle | $(40,4,1,120)$ | 403801 |
| Middle, $\eta=132682453$ | $(2,8,2,6)$ | 218475 |
| Middle | $(15,9,2,45)$ | 4917 |
| Middle variant, slope $9/26$ | $(9,10,2,27)$ | 299 |
| Middle | $(7,11,2,21)$ | 115248 |
| Adaptive | $(20,8,2,60)$ | 17367 |
| Linear | $(24,7,1,72)$ | 17762 |
| Linear | $(21,8,1,63)$ | 33892 |
| Linear | $(16,9,1,48)$ | 8640 |
| Linear | $(10,10,1,30)$ | 9525 |
| Linear | $(6,11,1,18)$ | 106334 |

For the variant $26\gamma-9D=9468219>0$ verifies the slope
condition. At weight at least twelve use Light since any top-weight
term has at least three positive slots, and $w\le3d+q$ forces
$d\ge4$ for $q=1$. Low contact applies only on solved factors
at contact sum at most $\Delta+4$. The smaller Middle allowance
applies to $(w,q)=(8,2)$ when $[Y_4^2]G$ has ordinate degree
at most nine, by the [frequency test](split-covariance-half.md#setup-and-first-comparisons).
Keep the reserve of $n^2$ exceptions for this step.

## Signed comparisons

Use the [signed comparison and price rule](repriced-half.md#signed-tests)
with prices selected at $A_0=723120000$ on the six inherited triples
$$
 (d,w,q)=(16,8,1),(19,8,1),(7,10,1),(8,10,1),(18,8,2),(7,10,2)
$$
and the supports and centres there. The minimum normalized floor
here is **63526**. Set $e_0=10^9$ at $(16,8,1)$ only, zero elsewhere.
For the additional triples select prices at $A_0=723080000$ with
physical parameters below. Insert $v=3400000$ for $q=1$,
$v=485714$ at $(19,8,2)$ and $v=340000$ otherwise.

| $(d,w,q)$ | Grade | $(m,W,c,C)$ | $j$ | Floor |
|---|---|---|---:|---:|
| $(18,8,1)$ | all | $(2513750,1965150,385650,11970050)$ | 14 | 53146 |
| $(20,8,1)$ | all | $(2517750,1947150,385650,11910050)$ | 15 | 215322 |
| $(9,10,1)$ | all | $(2504000,1550000,285000,11987500)$ | 7 | 243923 |
| $(13,9,2)$ | $\mu\le47$ | $(251500,174500,22000,1192000)$ | 10 | 10991 |
| $(13,9,2)$ | $\mu\ge48$ | $(251900,173000,22000,1190000)$ | 10 | 11736 |
| $(14,9,2)$ | all | $(251500,174500,22000,1192000)$ | 11 | 18423 |
| $(19,8,2)$ | all | $(360714,269285,29142,1714285)$ | 14 | 185107 |
| $(8,10,2)$ | all | $(250400,168550,20250,1198750)$ | 7 | 299382 |

All thirteen triples have $w\ge9$ or $d\ge16$. Thus
$\max(3d,15)\le\mu\le\min(5d,3d+2w)$. The checker enumerates
223 grade cases and 5,247 contacts over $0\le g\le d+w$.
For price $\alpha$ and intercept $b=m+j\alpha$ the fixed-price
surplus changes from the reference by
$$
 (A-A_0)(b-\alpha)(Z-Z')+(e-e_0)(Z'-\alpha(Z-Z')),
$$
where $Z,Z'$ count full and multiplier supports. The second
coefficient is nonnegative, so the normalized floor decreases by
exactly $A_0-A$ for all tests at $e_0$. The geometric caps fit
Linear for $q=1$, Adaptive for $q=2,w=8$ and Middle for $q=2,w>8$.

## Remaining weight-eight comparisons

At $(16,8,1)$ with $e<10^9$ use the
[retained factor proof](weighted-curvature.md#retained-linear-factor)
with gap $15200000$ and moment $45405/100000$. The same 233 duals
give minimum floor $2229873$. The non-tight and weighted floors
on one sixteenth of Linear are $922$ and $15363$. Keep Low contact
separate. The high-contact cost of the two cuts and 13 exceptions
is $75237704433533940488504030896656893$, below the full allowance
$601901635468271523908032247173255026$.

For $(w,q)=(8,2)$ with $d\le16$ the frequency case above leaves
ordinate degree $10\le M_0\le14$ of $[Y_4^2]G$. A split product
uses the [two weight-four estimates](split-covariance-half.md#setup-and-first-comparisons)
including Low contact on each. Their isolated sum fits one
weight-four allowance. On an irreducible product use
[quadratic covariance](split-covariance-half.md#covariance-and-comparison)
with one band per ordinate degree. The checker replays 369 local
states and verifies $a_0,b_0>0$, $a_0^2>V_0(5M_0)^2/256$ and
$2a_0b_0>115V_0/4$ there for each gap $T$. The leading term forces
$d\ge M_0+2$, $\mu\ge3M_0+10$. Use these lower bounds on both
subpopulations with full Adaptive and the spaced weighted test.

| $M_0$ | $T$ | $10^6 V_0$ | Non-tight | Weighted |
|---:|---:|---:|---:|---:|
| 10 | 19700000 | 750 | 8338 | 46368 |
| 11 | 17300000 | 620 | 7190 | 27931 |
| 12 | 15400000 | 490 | 14000 | 9493 |
| 13 | 12300000 | 395 | 4982 | 5944 |
| 14 | 9700000 | 319 | 4001 | 10478 |

These cost two Adaptive cuts and at most 14 roots in the existing
exception reserve.

## Scope of the replay

Run the checker with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/nine_moment_half.py

The enclosing argument must supply the [degree-seventeen](seventeen-linear.md)
linear cell at weight eight and the quadratic cells at weight eight
and degree 17, weight nine and degrees 3–12, and weights ten and
eleven and degrees 3–6. With those comparisons the isolated degree
caps at weights four through eleven remain $39,39,39,23,16,9,6,5$.
The enclosing argument also supplies the initial product, all
characteristic and degree guards, the outside and singular counts
and the combined population bound. The verifier returns the full
retained high-contact allowance for that calculation.
