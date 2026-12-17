# When a large vector list must lie on one moving line

## A physical rigidity theorem

Let $k=2^{27}$, $n=8k=2^{30}$, $p>2^{254}$ prime and
$K=\mathbb F_p$. Use **any** $n$ distinct evaluation sites in $K$.
The word is arbitrary and the positive interleaving width is arbitrary.
A hit means that the entire symbol agrees.

**Theorem.** Suppose more than $2^{126}$ distinct vector messages
of coordinate degrees below $k$ each have at least
$$
 t=9k/4=301989888
$$
hits. Then **all** of them lie on one affine line over $K(X)$.
More explicitly, for a translation $F_0$ and a primitive vector
$D$ of polynomials, every message is
$$
 F_i=F_0+D g_i,\qquad \deg g_i< k-b,\qquad
 b=\max_j\deg D_j<0.15 k .
$$
The $g_i$ are scalar polynomials. The same statement holds for
the members of a list whose hit sets are only given by marked
subsets of their actual hits.

This rules out any example at these parameters needing two
rationally independent directions. A scalar list has only one
direction to begin with. The theorem neither excludes such a list
nor reaches the proposed endpoint of $142606336$ agreements.

### Why singularities help

The simplest projection keeps two coordinates. Weighted
interpolation puts the projected list on an algebraic curve
whose equation can vary with $X$. On a smooth part of its
surface in $(X,Y,Z)$, a vanishing condition costs roughly the
square of the requested order. At a point of multiplicity $m$
it can cost $m$ times as much. A uniform order at every point
would lose the main advantage.

But each section of the surface is a pair of polynomials. Follow a
partial derivative of the equation along one section. At every
singular hit that derivative has to vanish. Its degree controls
the aggregate multiplicity of the singular hits on **that
particular section**. We can therefore ask for less vanishing at
expensive points, with a simultaneous lower bound on what every
section still receives. The second interpolation is on the same
surface. On a conic the determinant of the quadratic form gives
a more efficient version of the charge.

The proof combines elementary interpolation, multiplicity, a
derivative count and the [order-three scalar list estimate](third-order-list-bounds.md).
The use of a section's own derivative to price a variable
interpolation order is the feature I wanted to test here.
I make no claim about priority for the method.

## 1. One equation of small weighted degree

We first prove collinearity in width two, with distinct messages
$(f_i,g_i)$. Assign weights $1,k,k$ to $X,Y,Z$. There is a nonzero
polynomial $P$ of weight below $4t=9k$ vanishing to order at least
four at each word point $(x,w_1(x),w_2(x))$. Indeed the source
dimension is
$$
 \sum_{j=0}^{8}(j+1)(9k-jk)=165k,
$$
whereas the number of conditions is at most
$n\binom63=160k$. At every hit, substitution into $P$ supplies a
zero of multiplicity at least four, so $P(X,f_i,g_i)=0$ identically.

Factoring over $K[X,Y,Z]$, at most eight factors counting
multiplicity can have positive $(Y,Z)$-degree. Factors in $X$
alone do not vanish identically after substitution. Thus some
irreducible factor $F$ contains more than $2^{123}$ sections,
viewed as distinct points over $K(X)$. Write
$$
 e=\deg_{Y,Z}F,\quad H=\mathrm{wt}(F),\quad T=H/k,
 \qquad 1\le e\le T<9 .
$$
The factor is primitive over $K[X]$ and irreducible over $K(X)$
by Gauss's lemma. In particular $F(x,Y,Z)$ is never identically
zero at a site. Its order $m_x$ at the word point, taken in the
**three** ambient variables, satisfies $0\le m_x\le e$.

We show that $e\ge2$ is impossible.

## 2. Interpolating on a single component

Let $a=10000$. For a price $c$ specified below, set
$$
 v_x=\max(0,a-c(m_x-1))\quad(m_x\ge1),\qquad
 v_x=0\quad(m_x=0),\qquad
 L=a t-c(H-k).
$$
A nonzero partial derivative in $Y$ or $Z$ exists since $e<p$.
It has weight at most $H-k$. Its vanishing identically on a
section of $F$ occurs for at most $e(e-1)$ sections, by plane
Bézout over $K(X)$. Indeed this derivative has smaller degree
and is coprime to $F$. Coprime plane polynomials over the ground
field remain without a common component over an algebraic closure,
as also follows by a resultant after a generic linear change.

On every other section, substitution into the derivative gives
a nonzero polynomial of degree at most $H-k$. At a hit $x$ the
partial derivative vanishes to order at least $m_x-1$. Consequently
on any $t$ marked hits,
$$
 \sum_{\text{hits}} (m_x-1)\le H-k,\qquad
 \sum_{\text{hits}} v_x\ge L. \tag{1}
$$

Seek another polynomial of weight below $L$, taken modulo $F$.
If $S(B)$ is the number of monomials of weight below $B$, the
quotient has dimension $S(L)-S(L-H)$ by additivity of weighted
degree under multiplication. This is at least
$$
 \frac H2\left(\frac{L-H}{k}\right)^2 . \tag{2}
$$
Indeed for every monomial in $Y,Z$ of degree at most
$\lfloor(L-H)/k\rfloor$ there are $H$ extra powers of $X$.
All the parameters below have $L>H$.

At a point impose vanishing to order $v_x$ **on $F$**. In the
local coordinates at that point the cost is at most
$$
 \binom{v_x+2}{3}-\binom{(v_x-m_x)_++2}{3}
 \le m_x v_x(v_x+1)/2 . \tag{3}
$$
In fact the target is the polynomial ring modulo the $v_x$-th
power of the point ideal and $F$. Multiplying by $F$ raises the
least total Taylor degree by exactly $m_x$ on nonzero elements,
giving the subtraction in (3). On a section contained in $F$
the multiples of $F$ disappear, so this condition still implies
the required order after substitution.

Whenever (2) exceeds the sum of (3), there is a nonzero residue
class solving the conditions. Take a representative $Q$ of
weight below $L$. By (1) the polynomial $Q$ vanishes identically
on every nonexceptional section. But $F$ does not divide $Q$,
even over $K(X)$ by primitivity, and $\deg_{Y,Z}Q<22500$.
Bézout bounds the total number of sections including the
exceptions by $e(e-1)+22500e<2^{123}$. This contradicts the
choice of $F$.

## 3. The numerical gap and the conic case

For $e\ge3$ put $U=22500+c$ and $V=c+1$. Then
$(L-H)/k=U-VT$. The following table supplies the strict gap.
The column $A$ bounds $m v(v+1)$ for all $0\le m\le8$.
The last column is a strict lower bound.

| Range of $T$ | $c$ | $A$ | $T(U-VT)^2-8A$ exceeds |
|---|---:|---:|---:|
| $[3,3.3]$ | 2900 | 101000000 | 18598000 |
| $[3.3,5]$ | 1500 | 148000000 | 13163000 |
| $[5,9]$ | 1000 | 197000000 | 134325000 |

For $T$ between endpoints $s,b$, the difference between the
cubic and the chord through its endpoint values is
$$
 (T-s)(b-T)V(2U-V(T+s+b)).
$$
This is nonnegative in all three ranges. Endpoint substitution
and the nine direct cost checks suffice. Multiplying the strict
inequality by $k/2$ proves the required comparison.

For $e=2$ choose $c=0$. Write the homogenization in $Y,Z$ as
a symmetric ternary quadratic form over $K[X]$. Its determinant
has degree at most $3H-4k$, since a determinant term contains
four positive-weight indices. If the determinant is zero the
conic is singular over $K(X)$. An irreducible singular conic
has at most one rational point. Indeed projection away from the
rational kernel point leaves a binary quadratic form with no
rational zero other than the origin, since otherwise it factors.
Rank at most one would already give a reducible form.

At a word point of ambient multiplicity two, translate $Y,Z$ by
the constant word values. The homogeneous matrix has bottom
right entry divisible by $(X-x)^2$ and both other entries in its
last column divisible by $X-x$. Its determinant is divisible by
$(X-x)^2$. This translation preserves the determinant. Therefore
$$
 \sum_x m_x\le n+(3H-4k)/2 .
$$
The required strict inequality now follows from
$$
 T(22500-9)^2>
 (8+(3T-4)/2)\,10000\cdot10001 \qquad (T\ge2).
$$
This is affine in $T$ and is checked at 2 and on the slopes.
It proves the gap by (2) and (3) since $T<9$. Thus the large
component from Section 1 is a line.

## 4. Even one outlier is too many

The following scalar inputs are useful also for a small increase
in message dimension. In Sections 1–4 we can take **any integer**
$k_0\le k\le1.03 k_0$ where $k_0=2^{27}$, keeping $n=8k_0$
and taking $t=\lceil9k/4\rceil$. In that case Section 1 uses
weight below $9k\le4t$ and $20n\le160k$. In Section 2 take
$L=22500k-c(H-k)$, which is at most the guaranteed sum of
orders. All upper bounds using $n$ remain valid with $8k$.

Take two messages on the large line. Divide their difference
by the gcd of its coordinates to get a primitive polynomial
direction $D$. No finite site kills the entire vector.
Writing $b$ for the largest coordinate degree, the messages
therefore have the form $F_0+Dg_i$ with distinct scalar
polynomials $g_i$ of degree below $k-b$. Indeed the rational
multipliers are polynomial by the Bézout identity on the entries
of $D$. On the union of the marked hits of line members the word
determines one scalar target at every site.

If $F_*$ is off this line, the nonzero determinant
$\det(D,F_*-F_0)$ has degree below $k+b$. It vanishes wherever
$F_*$ hits on that union. Thus the union size is at most
$$
 n-t+k+b\le (6.75+b/k)k. \tag{4}
$$
Here is the scalar certificate for all four possible ranges.
Denote the upper dimension by $\kappa=\lceil uk\rceil$ and
the upper domain size by $n'=\lceil vk\rceil$. We can always
pad the domain arbitrarily up to that size and embed the scalar
polynomials in dimension $\kappa$. The prime field has more
than enough sites. In the last row there is no need for (4).

| $b/k$ | $u$ | $v$ | multiplicity $m$ | weight $W$ | jet cap $j$ | rank $R$ | cap divided by $2^{126}$ below |
|---|---:|---:|---:|---:|---:|---:|---:|
| $[0,.01]$ | 1 | 6.76 | 54 | 52 | 121 | 3401118 | .124800 |
| $[.01,.05]$ | .99 | 6.80 | 46 | 44 | 104 | 1565971 | .056819 |
| $[.05,.15]$ | .95 | 6.90 | 46 | 44 | 108 | 1565971 | .059321 |
| $[.15,1]$ | .85 | 8 | 46 | 44 | 121 | 1565971 | .104344 |

For clarity the inputs to the scalar result are as follows.
Use the block formula for $R$ in
[the order-three calculation](third-order-list-bounds.md#the-origin-rank)
with jet degree through $j$ and the indicated $m,W$. In the
notation there let $C_3(i,W+1)$ count the allowed derivative
triples at total degree $i$. The needed inequalities are
$$
 \begin{aligned}
 mt&\le(\kappa-1)(j+1),\\
 n'R&<\sum_{i=0}^j C_3(i,W+1)(mt-i(\kappa-1))_+ .
 \end{aligned}
$$
They imply the scalar cap
$$
 \prod_{a=1}^3\frac{n'-\kappa+a}{t-\kappa+a}
 \sum_{i=1}^j i(1+2\kappa(i-1))^3 .
$$
This is the general rank-to-list argument from
[ThirdOrderAllWidthLists](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderAllWidthLists.lean)
using its component estimates at length $n'$. Its packaged
production profiles themselves have length fixed to $2^{30}$.
The proof of the scalar implication uses the length in the rank
comparison, the three displayed factors, the radius and the
characteristic check. Our characteristic exceeds every length,
dimension and jet degree used here.

To verify the whole interval of dimensions, bound the first left
side divided by $k$ by $9m/4+m/k_0$ and the first right side
divided by $k$ from below by $(u-1/k_0)(j+1)$. The source sum
divided by $k$ is at least
$$
 \sum_{i=0}^j C_3(i,W+1)(9m/4-ui)_+.
$$
The cost divided by $k$ is at most $(v+1/k_0)R$. In the list cap
bound each ratio by $(v-u+3/k_0)/(9/4-u-1/k_0)$ and use the
largest $\kappa$ throughout the sum. The
[replay](../../../scripts/probes/probe_list_moving_plane.py)
uses exactly these rational comparisons as well as checking the
base case separately with both rank formulas.

Each row has cap below $2^{123}$. The large line already has more
members than that. Thus there can be no off-line member, and the
last row gives $b<0.15k$ even without an off-line member.

## 5. Returning to any width

If the original list is not contained in a line over $K(X)$,
choose a noncollinear triple and extend it to a sublist of
$2^{126}+1$ distinct members. A constant linear projection to two
coordinates can preserve the triple and distinguish all pairs.
Indeed for each pair take one nonzero coefficient of its message
difference and require that the first linear functional not kill
that vector. For the triple some coefficient of the projected
two-by-two determinant is a nonzero polynomial of degree two in
the projection entries, since some coordinate projection works.
The product of these constraints is nonzero of degree at most
$\binom{2^{126}+1}{2}+2<p$, so there is a permissible projection
over $K$. It preserves all marked hits. Sections 1–4 give a
contradiction. On the resulting line in any width use primitivity
and the last scalar row exactly as before. This proves the theorem.

## 6. The consequence for scalar decoding

Suppose at the original dimension $k_0$ a scalar over-budget
family has at least $t_0\ge 9k_0/4$ hits apiece. Choose any
$t_0$ marked hits per member. Set
$$
 k_1=\min(\lfloor4t_0/9\rfloor,\lfloor1.03k_0\rfloor).
$$
Apply the theorem at $k_1$ to a vector with the original filling
and **all** [active templates](list-relation-degrees.md) as its
coordinates. The vector messages are distinct because the first
coordinate separates them. The template rows together with the
row of ones are independent over $K(X)$ by the relation identities.
Consequently exactly one relation degree is greater than $t_0-k_1$.
At least one must be greater than $t_0-k_0$ already.

Write $\mu_{(1)},\mu_{(2)}$ for the largest two degrees including
multiplicity. Every such marked family satisfies
$$
 \mu_{(1)}\ge t_0-k_0+1,\qquad
 \mu_{(2)}\le t_0-k_1,\qquad
 \mu_{(1)}-\mu_{(2)}\ge k_1-k_0+1 . \tag{5}
$$
For example these are the resulting gaps.

| Marked hits $t_0$ | Enlarged dimension $k_1$ | Minimum gap |
|---:|---:|---:|
| 307800000 | 136800000 | 2582273 |
| 309000000 | 137333333 | 3115606 |
| 310672157 | 138076514 | 3858787 |

**Even lifting just the specified word is restrictive.** Assume
$k_1>k_0$. Write $P_i$ for the complementary locators, $U$ for
the marked union and $N_U$ for its vanisher. Write $f_i$ for the
original scalar messages. For some short basis row $b$ of degree
$s\le t_0-k_1$ we have
$$
 B=\sum_i b_iP_i f'_i\ne0 .
$$
Indeed otherwise $f'$ belongs to the two-dimensional rational
space spanned by the ones row and $f$, by the annihilator
description of the short relations. Differentiation would
preserve that space by the product rule. The
[differential closure bound](list-moving-sites.md#2-if-differentiation-preserves-the-span)
excludes this population.

If moving the sites by $x\mapsto x+\epsilon v_x$ lifts this
particular filling in dimension $k_0$ with $\epsilon^2=0$, the
message corrections $g_i$ have degree below $k_0$ and satisfy
$\sum_i b_i(x)P_i(x)g_i(x)=-v_x B(x)$ at the marked sites.
By the interpolation argument of the moving-site note,
$$
 \sum_{x\in U}\frac{x^j B(x)v_x}{N_U'(x)}=0,\qquad
 0\le j<t_0-k_0-s .
$$
Here the left side before interpolation has degree at most
$|U|-1-(t_0-k_0-s)$. The nonzero $B$ has degree at most
$|U|-2-(t_0-k_0-s)$, so the conditions are independent by the
Vandermonde determinant. Thus **at least $k_1-k_0$ independent
constraints** apply to velocities lifting this particular list,
at its actual message dimension. The earlier estimate tested all
fillings at some potentially different dimension.

## 7. Verification and remaining question

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListMovingPlane.lean)
addresses (1) as a sum inequality, the local cost arithmetic, the
cubic chord bound and the conic comparison. The source and scalar
profile computations have an [exact replay](../../../scripts/probes/probe_list_moving_plane.py).
The interpolation, geometric arguments, use of the scalar bound
at the modified lengths and implications for the degree profile
are written proofs.

At the proposed eighth-rate endpoint the relative agreement
count is only $17/16$ in units of $k_0$, far below $9/4$.
Even in the interval covered by this theorem a single active
template may have many distinct entries. The gap (5) is a
necessary condition for a large scalar list, not an upper bound
on its size.
