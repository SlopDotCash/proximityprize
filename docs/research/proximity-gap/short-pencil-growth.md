# Growth under every rational pencil of height at most three

Let $n=2^{30}$, $D=536870911$, $A=549453955$ and
$B=154095187621958656428822154526901524485$. Work on a smooth
multiplicative grid of length $n$ in characteristic zero or $p>100n^2$.
Suppose $M>B$ distinct messages of degree at most $D$, at any positive
finite interleaving width, agree with one word at $A$ or more sites each.
Mark exactly $A$ hits per message. Suppose the affine dimensions of
messages and monic complementary locators satisfy $r+s=134$.

Use the scalar packing, translation and common parameter $X$ of
[common-agreement descent](common-agreement-quotient.md). Denote the
base-point-free message and locator spaces on the parameter line by
$U,V$, of dimensions $r,s+1$. Their individual ratios each generate
the rational function field. For a nonconstant $z=f/g$ in lowest terms
put
$$
       \delta_z(E)=\dim(fE+gE)-\dim E=\dim(E+zE)-\dim E.
$$

**Theorem.** Over every extension of constants, if the height of $z$
on the parameter line is at most three, then
$$
                 \delta_z(U)\ge4,\qquad \delta_z(V)\ge6.
$$
This applies to every marking as above. In particular it controls
incomplete pencils of quadratics and cubics, even when adjoining
the full space of quadratic or cubic multipliers gives a much larger
increase. The case $r+s=134$ and the prize thresholds remain open.

## 1. The two enlargements

Extend constants to an algebraic closure. By [field rigidity](pp26-fieldrigidity.md),
the [Schwarzian result](schwarzian-fibres.md#6-application-to-the-list-predecessor)
and the [shift count](shift-growth-budget.md), we can use
$$
 55\le r,s\le79,\qquad d=r-1+k,\quad c=s+w,\quad k\ge7,\quad w\ge13.
$$
Here $d,c$ are the intrinsic degrees of $U,V$. Packing cannot decrease
the dimension sum below 134 by [dual support](pp26-dual-support.md).
Keep $d+c+4$ active parameter values. At these values there is a word
$y$, distinct $p_i\in U$ and nonzero $Q_i\in V$ with $p_i=y$ wherever
$Q_i\ne0$. A common change of coordinate places all these values
in the affine chart. Use binary forms of their indicated degrees,
or dehomogenize in this chart.

Let $Z=\langle f,g\rangle$ be a coprime pencil of degree
$\tau\in\{1,2,3\}$. Enlarge just one space, giving a pair $(C,D')$
of dimensions $(l,m)$ as follows.

| Side | Pair | Dimensions | First gains excluded | Last gain to exclude |
|---|---|---|---|---|
| Message | $(UZ,V)$ | $(r+\delta,s+1)$ | $1,2$ | $3$ |
| Locator | $(U,VZ)$ | $(r,s+1+\delta)$ | $1,2,3,4$ | $5$ |

Here $\delta$ is the gain on that side. It is positive because no
nonzero finite-dimensional rational function space is stable under a
nonconstant multiplier. Both enlarged series remain base-point-free
and birational since their ratios include the original ratios.

For the last message gain, degree one can be discarded at once.
Indeed $\dim UP_1=r+3$ would imply $\dim UP_3\le r+9$, by adding
successive shifts, each increasing dimension by at most three.
Here $P_a$ denotes all polynomials of degree at most $a$.
The [first shift count](shift-growth-budget.md#1-one-quotient-word-and-the-first-count)
gives $\dim UP_3\ge r+10$. Thus for every message enlargement to test
the new codimension $k+\tau-\delta$ is at least six. For every
locator enlargement the new codimension $w+\tau-\delta$ is at least nine.

## 2. Two population inequalities

Write $W_{a,b}(C,D')$ for the space of tensors with $a$ message slots
and $b$ locator slots, symmetric separately and zero on every diagonal
between the two kinds of slots. Use symmetric tensors as invariants,
dual to homogeneous forms. All spaces here are polynomial spaces,
so the diagonal is ordinary multiplication of the two indicated slots.

**Locator enlargement.** As in the
[whole-power count](shift-growth-budget.md#2-keep-a-whole-symmetric-power-on-each-label),
use the symmetric tensors of order $b$ on each $Q_iZ$. This gives
$$
               (b+1)M\le\sum_{a\ge0}\dim W_{a,b}(U,VZ).             \tag{1}
$$
Indeed, map the direct sum of those label spaces into successive
degrees $a$ by appending $p_i^{\otimes a}$ and summing over labels.
On the kernel of all preceding maps every cross diagonal vanishes,
since multiplication by $y$ modulo the grid vanisher acts on $Q_i Z$
as multiplication by $p_i$. The product degree is at most $d+c+3$.
The total kernel is zero by Vandermonde interpolation on a linear
functional separating the $p_i$.

**Message enlargement.** In the formal direct sum $UZ\oplus Z$ take
the planes $E_i=\{(p_i h,h):h\in Z\}$. As in the
[reverse count](dual-shift-growth.md), degree-$s$ forms restrict onto
the direct sum of all degree-$s$ forms on the planes. For clarity,
at a parameter value $t$ the functional on the direct sum sends
$(v,h)$ to $v(t)-y(t)h(t)$. Across two different labels $i,j$ the
functionals for which $Q_i(t)\ne0$ span the dual of $E_j$.
In fact $p_i-p_j$ is nonzero at least four times on that set,
and no nonzero element of $Z$ can vanish at all four. The functionals
with $Q_i(t)\ne0$ kill $E_i$. The
[subspace separation argument](shared-locator-rank.md#restriction-to-whole-subspaces)
now gives the claimed surjection, since the locator dimension is $s+1$.

Dually the symmetric tensors of order $s$ on the $E_i$ are independent
in their sum. Appending one $Q_i$ per label preserves injectivity
by contraction with a functional nonzero on all $Q_i$. Filter this map
by the number $a$ of slots in $UZ$, starting at zero. By symmetry
one ordering suffices. On the kernel of the previous components each
diagonal of a polynomial slot with the locator vanishes. The preceding
component, with that slot in $Z$, is zero, and multiplying its two
slots by the same rule $h\otimes Q\mapsto yhQ$ modulo the vanisher
gives the claimed diagonal. Again $d+c+3$ is below the site count.
The other $s-a$ slots give dimension $s-a+1$. Consequently
$$
          (s+1)M\le \sum_{a=0}^s(s+1-a)\dim W_{a,1}(UZ,V).           \tag{2}
$$

## 3. The two rank floors

Use independent generic point conditions to shorten $C,D'$ to
dimensions $i,j$. Denote the product rank by $R(i,j)$. Write
$(P,Q)=(7,14)$ on the message side and $(8,10)$ on the locator side.
The [generic-root lemma](secant-rank.md#2-generic-roots-of-a-birational-series)
gives
$$
          R(2,j)\ge j+\min(j,P),\qquad R(i,2)\ge i+\min(i,Q).
$$
Indeed the codimension plus one bounds the number of residual roots
from below on each side. We need at most fourteen jointly generic roots
on a side, and all degrees are below the characteristic in the positive
characteristic case. A generic pencil member vanishes on these roots,
its partner is nonzero there, and they are independent of the other
side's cuts.

With $\epsilon=0$ to start, a simultaneous floor is
$$
 L(i,j)=\begin{cases}
 i+j-1 & \min(i,j)=1,\\
 j+\min(j,P)& i=2,\\
 i+\min(i,Q)& j=2,\\
 i+j+\min(i+j-4+\epsilon,P+i-4,Q-2)& i,j\ge3.
 \end{cases}                                                        \tag{3}
$$
When $R(3,3)=9$ we can take $\epsilon=1$. Here is the propagation
in both cases. The array $R-i-j$ is separately nondecreasing with
nonincreasing integral increments by
[rank concavity](secant-rank.md#3-product-ranks-after-independent-point-conditions).
Thus each row or column grows by at least one until its final value.
At $(3,3)$ it is at least two, for otherwise the increment from
$(2,3)$ is zero and the column cannot reach $Q-2$ at $(l,3)$.
Start at $2+\epsilon$ there and propagate to $(i,3)$, giving at least
$\min(i-1+\epsilon,Q-2)$. From $(2,m)$ propagate to $(i,m)$,
giving at least $\min(P+i-4,Q-2)$. Propagating along row $i$
now gives (3). In particular $R(3,4),R(4,3)\ge10$ already at the first step.

## 4. Contract, keeping the number of message slots

Let $v_a(i,j)$ majorize $\dim W_{a,1}$ after the cuts. Use
$$
 \begin{aligned}
 v_0(i,j)&=j,& v_1(i,j)&=ij-L(i,j),\\
 v_a(i,j)&=v_a(i-1,j)+v_{a-1}(i,j-1) &&(2\le a<j,\ i>1).
 \end{aligned}
$$
Set $v_a=0$ for $a\ge j$, and for $i=1,\ a>0$.
This follows by [evaluation in the first message slot](pp26-sandwich.md#keep-the-degree-through-both-contractions).
Symmetry puts every message slot of the kernel in the shortened space.
The diagonal rule puts the locator of the image in its shortened space.
Vanishing for $a\ge j$ follows by evaluating at $a$ independent generic
message points, which force all $j$ locator coordinates to vanish.

Write $T=\sum_a v_a$, $H=\sum_a(j-a)v_a$. At $i=1$ these are $j,j^2$,
and at $j=1$ both equal one. In the interior either function equals
its values at $(i-1,j)$ and $(i,j-1)$ added together, less
$$
           L(i,j)-L(i-1,j)-1
$$
for $T$, or $j-1$ times that expression for $H$. This is an identity on
the majorants. One never subtracts an upper bound for an actual dimension.

Use $H(l,m)$ on the right of (2). For (1) take $b=r-6$ and evaluate
the first locator repeatedly at fresh generic points. In the kernel
all locator slots are shortened by one. In the image one locator slot
is removed and all message slots are shortened by one. At locator
dimension zero a positive locator power vanishes. Thus the right side
of (1) is at most
$$
             \sum_{j=1}^{m}\binom{m-j+b-2}{b-2} T(7,j).              \tag{4}
$$
The $b-1$ prefix sums leave $r-b+1=7$ message dimensions.

The following maxima include all $55\le r\le79$, after division by the
factor on the left and rounding down. The first two rows include every
positive gain up to their indicated one. In each the maximum occurs at
the indicated gain.

| Side | $\epsilon$ | Gain | Maximizing $r$ | Upper bound on $M$ |
|---|---:|---:|---:|---:|
| Message | 0 | 2 | 66 | 91305639818963242554727191239094356507 |
| Locator | 0 | 4 | 68 | 97152970727096358038517581092059018505 |
| Message | 1 | 3 | 65 | 153030222939623626983170922212520752488 |
| Locator | 1 | 5 | 69 | 148781130544523733882022466686369327136 |

All are below $B$. We may now use the first two rows for **every**
short pencil on the original pair. To justify the last two we still
need full rank at $(3,3)$ for the respective enlarged pair.

## 5. Descend a common bivariate relation

Suppose $R(3,3)=8$. There is a unique projective relation
$F(X,Y)\in C_3\otimes D'_3$ vanishing on $X=Y$. Drop any one of
the locator point conditions. The space of relations on $(3,4)$
has dimension at most two by (3), and at least two because evaluation
at a fresh generic locator point has a nonzero image and a
one-dimensional kernel. Thus this evaluation has rank one.
Identifying the fresh point with an indeterminate, all the relations
are proportional over the field of rational functions in $Y$.
Indeed write each in a basis of $C_3$ and all two-by-two minors of
the coefficient columns vanish. The same holds with $X$ and $Y$
exchanged on dropping a message condition.

Remove from $F$ all its pure $X$ and pure $Y$ factors, and normalize
one coefficient of the remaining polynomial $\Phi$ to one. Multiplying
a polynomial by a rational function of just one variable does not change
this normalized part, by unique factorization. The preceding rank-one
argument therefore shows that $\Phi$ is defined over the rational
function field omitting **each** individual cut point. For each omitted
point use any nonzero relation before imposing its condition, chosen over
the smaller field. Intersecting these fields removes all the cut parameters.
This is the [rank-one descent](pp26-curvature.md#3-rank-one-descent-and-the-sharp-concavity-profiles)
in both variables.

Write $\Phi=\sum_{i=1}^t a_i(X)b_i(Y)$ with both lists independent.
Its diagonal is zero and $2\le t\le3$, since pure factors do not
change tensor rank. The spaces $S_C,S_{D'}$ spanned by the respective
lists have no common factor within each list. Homogenize each space to
the maximum degree of its members. For either parent $E=C,D'$ put
$$
                     J_E=\{u:u S_E\subset E\}.
$$
We have $\dim J_E\ge\dim E-2$. Indeed $F$ is a pure factor in each
variable times $\Phi$. Its factor on the indicated side belongs to
$J_E$ over the extended field, by independence on the opposite side,
and vanishes at the $\dim E-3$ prescribed points since $S_E$ has no
base point. Each generic point cuts a nonzero space by exactly one.
Thus for independent $a,b\in S_E$,
$$
                aE\cap bE\supseteq abJ_E,\qquad \delta_{a/b}(E)\le2. \tag{5}
$$

## 6. One enlarged parent bounds the direction on both sides

Take $E$ to be the enlarged parent, equal up to scaling to $W+zW$
with $W=U$ or $V$. Write $K$ for the constant field and $\rho=a/b$
for any ratio in (5). Then
$$
                \dim_{K(\rho)}\langle E\rangle_{K(\rho)}\le2.
$$
In fact adjoining $\rho E,\ldots,\rho^j E$ costs at most $2j$
dimensions over $K$ by (5), since each successive increment is bounded
by the first. A family of $u$ independent elements over $K(\rho)$ gives
$u(j+1)$ independent elements over $K$ by these shifts. Let $j$ increase.

If $\deg\rho>1$, the rank of $W$ over $K(\rho)$ cannot be one.
Otherwise its ratios lie in a proper subfield of $K(X)$, contradicting
birationality. Hence $W$ and $E$ span the same two-dimensional space
over $K(\rho)$, stable under $z$. This is a vector space over $K(\rho,z)$.
Either $z\in K(\rho)$, in which case $\deg\rho$ divides $\tau$, or
the extension has degree two and $W$ spans a line over $K(\rho,z)$.
In the latter case birationality forces $K(\rho,z)=K(X)$ and
$\deg\rho=2$. In all cases $\deg\rho\le3$.

If $t=3$, write $H$ for the common binary degree of $S_E$.
A generic pair is coprime because the series has no base point.
Thus $2\le H\le3$.

* If $H=2$, then $S_E=P_2$ and $J_E P_2\subseteq E$.
  Successive shifts each cost at least one dimension and
  $\dim J_E\ge\dim E-2$, so $\dim J_E P_1=\dim J_E+1$ and
  $J_E P_2=E$. A space of dimension $u$ growing by one under $P_1$
  equals a single multiple of $P_{u-1}$. To see this, its subspace
  of elements whose first shift stays inside has codimension one.
  Repeating this construction loses at most one dimension per step
  by injection of successive quotients under the shift. Hence a
  nonzero element survives $u-1$ shifts, providing a basis.
  Base-point-freeness would make $E$ the complete series, contrary
  to its positive codimension.
* If $H=3$, choose a basis $a,b,c_0$ with $a$ coprime to the
  other two. The field calculation for degree three forces
  $K(b/a)=K(c_0/a)=K(z)$ with $\tau=3$. Both ratios are therefore
  fractional linear functions of $z$. Their pole divisors on the
  parameter line are both the zero divisor of $a$. Distinct poles
  on the $z$ line have disjoint inverse images, so these two functions
  have the same single simple pole on the $z$ line. Together with
  one they span at most two dimensions, a contradiction.

Thus $t=2$. The diagonal identity $a_1 b_1+a_2 b_2=0$ identifies
$a_1/a_2=-b_2/b_1$. This gives a pencil of height at most three
on the **unenlarged** parent as well. Its gain is at most two by (5),
contradicting the first two rows of the table. This proves full rank
for the last two rows and finishes the argument.

## 7. Arithmetic certificate

The [replay](../../../scripts/probes/probe_short_pencil_growth.py)
computes the full degree vectors, compares their two sums to the scalar
recursions, and checks (4) both by repeated summation and by binomial
coefficients. An independent formula is useful for
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ShortPencilGrowth.lean).
Put
$$
 \gamma_{ij}=L(i,j)+L(i-1,j-1)-L(i-1,j)-L(i,j-1)
 \qquad(i,j\ge2).
$$
By (3) this vanishes outside $2\le i\le Q,\ 2\le j\le P$.
Indeed the increment in $i$ is identically one for $i>Q$, and
that in $j$ is identically one for $j>P$. Let
$N=l+m+1-i-j$ and $h=l+1-i$. Formula (4) equals
$$
             \binom{l+m-1}{l}-
                    \sum_{i\le7,j}\gamma_{ij}\binom Nh .
$$
For (2) we have
$$
 H(l,m)=\binom{l+m-1}{l}+2\binom{l+m-1}{l+1}-
    \sum_{i,j}\gamma_{ij}\left((j-1)\binom Nh+\binom N{h+1}\right).
$$
To check these, the two initial binomial expressions solve the
respective boundary recursions with no correction. A mixed difference
at $(i,j)$ contributes to the debit at all $(i,j+u)$, $u\ge0$.
Each contribution propagates by Pascal paths. Summing
$\binom{l-i+m-j-u}{l-i}$ gives $\binom Nh$. Weighting by $u$
gives $\binom N{h+1}$ by one more prefix sum. In (4) begin at
$l-b+1$ and take $b-1$ prefix sums in $m$, which raises both binomial
indices by $b-1$ and leaves the cutoff $i\le7$.

The replay compares these formulas on all 200 cases before division.
Lean proves the budget comparisons by kernel reduction of the mixed
sums, with no rounding step. The two tensor bounds, the geometric
descent and the derivation of the sums are written arguments.
