# A graph on the poles of a rational function

## Why the fourth label changes the problem

In the [three-label proof](list-three-defects.md) a line can
contain at most five directions of completing pairs. A tempting
extension is to put four reciprocal evaluations in projective
three-space and bound the number in a plane by a constant of
similar size. This fails. In the field of the BLS example,
**112 disjoint completions can have rank two**.

Here is the structure behind the failure. Write an unordered pair
as a point of a plane. Its coordinates are its sum and product.
For each pole of a rational function draw the line of pairs
containing that pole. The intersections of those lines never
give legal completions. Yet they are the most useful points of
the curve. If the curve splits, a component must choose some
of those intersections. On every line it has to choose exactly
as many as its degree. The resulting regular graph determines
the component and forces ratios of the original coefficients.

This gives two ways to read the same information. On a curve
that stays irreducible, a sufficiently large family of completions
determines all the coefficients. On a curve that splits, the
graph alone tells us some of the coefficients, even in the
example of rank two. A local symmetry which ruins the first
argument makes the second one inexpensive.

## 1. Consequences for list decoding

Use any prime at least the BLS scalar prime, the same domain and
width conventions as the [previous bound](list-three-defects.md#1-consequences-at-eighth-rate),
and put $B=154095187621958656428822154526901524485$,
$h=2^{22}$. On $m$ labels in $\mu_{256}$, take a scalar word $v$
differing in at most $d$ positions from
$$
 P(y)+\lambda(y^{32}-c/y),\qquad
 \deg P\le31,\quad \lambda\ne0,\quad c\in\mu_{256}.
$$
A selector is a 33-set where $v$ interpolates in degree at most 31.

**Physical theorem.** For $m=256$ and $d\le13$ take any two
physical words $W_0,W$ on the same smooth coset of size $256h$
with any positive interleaving width. Normalize the coset to the
group. Count distinct messages of degree below $32h$ having
$34h$ or more hits on $W$ and agreeing with $W_0$ on all the
fibres of some selector under $Y=X^h$. The count is below
**$0.987B$**. Each message can choose its own selector. One
common $v$ must work for all the choices. The two physical
words may coincide.

**Scalar theorem.** For $m=254$ and $d\le15$, fix up to $2^{30}$
pairs of an external label in $\mu_{256}$ and an accepted value.
Fewer than **$0.978B$** degree-at-most-31 scalar polynomials have
at least 33 hits on $v$ and make any one of those predictions.
For $2^{22}$ allowed values at one missing label the bound is
**$0.959B$**. Only $256\mid p-1$ is required here. In particular
an overflow in the [scalar problem](list-structure.md#5-the-remaining-mathematical-question)
must differ at 16 or more labels from every displayed formula.

The curve and graph arguments below work for arbitrarily many
specified defects. The numerical list bounds use their four-defect
case. The unrestricted production thresholds remain unknown.

## 2. The curve of completing pairs

Write $v(Y)=Y^{32}-c/Y+\delta_Y$ after subtracting $P$ and
dividing by $\lambda$. In the scalar problem apply the same
transformation to the messages and to the accepted values.
Call labels with nonzero $\delta$ exceptional. Fix a selector
meeting the exceptional labels in exactly $D$, with $|D|=j$.
Remove a pair $x,y$ of ordinary labels. The remaining ordinary
labels are the core $I$, of size $31-j$. Use
$\pi_S=\prod_{z\in S}z$ and $L_S(Z)=\prod_{z\in S}(Z-z)$.
For $Q(Z)=(Z-x)(Z-y)$ the
[interpolation equation](list-two-defects.md#2-the-interpolation-equation)
becomes
$$
  1-\frac{A}{xy}=\sum_{z\in D}\frac{U_z}{Q(z)},\qquad
  A=\frac{c}{\pi_D\pi_I},\qquad
  U_z=-\frac{\delta_z}{L'_D(z)L_I(z)}.                      \tag{1}
$$
All these coefficients are nonzero. Equivalently $R(x)=R(y)$ for
$$
             R(Z)=Z+A/Z+\sum_{z\in D} U_z/(Z-z).
$$
This follows by subtracting the two evaluations and dividing by
$x-y$. Its poles are $E=D\cup\{0,\infty\}$, all simple.

Use the projective plane of binary quadratics. At $[u:s:t]$
the affine polynomial is $uZ^2-sZ+t$. Write
$$
   \ell_z=u z^2-s z+t,\qquad \ell_\infty=u,\qquad
   c_\infty=1,\quad c_0=-A,\quad c_z=-U_z\ (z\in D).
$$
The equation of the plane curve is
$$
       F=\sum_{i\in E}c_i\prod_{k\in E\setminus\{i\}}\ell_k=0 .
                                                               \tag{2}
$$
The completion has $u=1$ and avoids all the lines. The same
construction is defined for any $v_0$ distinct projective poles
and nonzero coefficients, with $v_0=|E|$ here. Work over the
algebraic closure for statements about factors.

### An intersection bound

We use the elementary plane version of
[Bézout's theorem](https://agag-gathmann.math.rptu.de/class/pac-2026/pac-2026.pdf#page=31).
Here is the needed inequality. Two coprime homogeneous forms of
degrees $a,b$ have at most $ab$ distinct common projective points.
Take any finite selection of $q$ such points and fix representatives.
Forms of degree $N\ge q-1$ interpolate arbitrary values there.
For each point multiply linear forms vanishing at the others but
nonzero at that point and raise the degree if needed. The multiples
of the two forms are killed by evaluation. Their intersection is
the multiples of the product by unique factorization. With
$D(n)=\binom{n+2}2$ and $N\ge a+b$ the quotient therefore has
dimension
$$
           D(N)-D(N-a)-D(N-b)+D(N-a-b)=ab .
$$
This proves the inequality over the field in use.

## 3. How to read off a factor

**Component theorem.** Take any $v_0\ge3$ poles and (2).
An irreducible factor $H$ of degree $r$ determines a simple
$r$-regular graph on $E$. For $2r<v_0$ the graph determines $H$
up to scale, even if the coefficients of $F$ are allowed to vary.
For fixed $H$ the permissible coefficient vectors are exactly
the original coefficient vector multiplied by a separate constant
on each connected component of its graph. Here the original
coefficients are nonzero. In the last assertion the new vector
may have zeros.

**Proof.** No three of the pole lines meet, since a nonzero
binary quadratic cannot have three distinct roots. On the line
$\ell_i=0$ the restriction of $F$ is the nonzero polynomial
$c_i\prod_{k\ne i}\ell_k$ with $v_0-1$ simple zeros. In
particular there are no pole-line factors. The restriction of
$H$ to this line has degree $r$ and selects $r$ distinct zeros.
Declare $ik$ to be an edge if $H$ vanishes at that intersection.
This is symmetric and gives the regular graph. The complementary
factor $J=F/H$ is nonzero at every edge and vanishes at every
nonedge intersection. These facts also preclude repeated factors.

The graph gives $v_0r/2$ distinct points on $H$. When $2r<v_0$
this exceeds $r^2$. By the intersection bound no two different
irreducible curves of degree $r$ can have this graph.

For a second form $F'$ of type (2), set $s_i=c'_i/c_i$.
If $F'=HJ'$ then on the line $\ell_i=0$ one has $J'=s_iJ$
by cancellation. At an edge $ik$ the value of $J$ is nonzero,
so $s_i=s_k$. A path propagates this relation.

Conversely, if the constants agree along edges, prescribe $s_iJ$
on each line. These prescriptions agree at all intersection
points. At nonedges both values are zero. They therefore extend
to a form $J'$ of the same degree. To see this, add one line
at a time. The discrepancy on the new line vanishes at its
distinct intersections with all preceding lines. It is divisible
by the product of their restricted equations, or zero if there
are too many. Extend the quotient from the new line to the plane
by using two coordinates on that line. Multiplying by the preceding
equations and adding corrects the discrepancy without changing
previous restrictions. Now $F'-HJ'$ vanishes on all $v_0$ lines.
Its degree is at most $v_0-1$, so it is zero. This proves the
converse.

In particular the dimension of the space of coefficient vectors
giving forms divisible by $H$ is the number of graph components.
Each such component has at least $r+1$ vertices. If $F$ is
reducible, a smallest irreducible factor always satisfies
$2r\le v_0-1$, so the part of the theorem that recovers the
factor from its graph always applies to this choice.

## 4. A rank test in every dimension

In the irreducible case consider a hyperplane on the $j$
reciprocal coordinates $1/Q(z)$, $z\in D$. Its equation clears to
$$
           G=\sum_{z\in D} b_z \prod_{w\in D\setminus\{z\}}\ell_w .
$$
This is nonzero by restricting to a line with $b_z\ne0$. The
degrees of $F,G$ are $j+1,j-1$, so they are coprime for $j\ge2$.
They meet at the $\binom j2$ intersections indexed by pairs of
labels in $D$. All are invalid as completions. Hence the number
of remaining pairs in any hyperplane is at most
$$
                     (j+1)(j-1)-\binom j2
                         = (j-1)(j+2)/2.                     \tag{3}
$$
No arithmetic property of roots of unity was used. In particular
for $j=4$ the bound is nine. For any $j\ge3$ different pairs
give distinct projective points since three evaluations recover
a monic quadratic from its projective class.

For a reducible curve, restrict the reciprocal functions to one
irreducible component $H$ away from the lines. The linear
relations that hold identically there are precisely the
coefficient vectors in §3 with zero entries at $0,\infty$.
Indeed clearing denominators gives a form of type (2), and
vanishing identically is equivalent to divisibility by $H$.
Thus each connected component of the graph avoiding both
$0,\infty$ contributes exactly one independent relation.
This describes a loss of rank in terms of the poles alone.

### All blocks must be whole fibres

There is a further constraint on every disconnected graph, even for
large $j$. **Its connected components all have the same cardinality
$m_0\ge2$ and are complete fibres of one rational function of
degree $m_0$.** In particular $m_0$ divides $j+2$.

Take a graph component $C$. By §3 keep its coefficients and set
the others to zero. Cancel all outside line factors. The form
$$
       F_C=\sum_{i\in C} c_i\prod_{k\in C\setminus\{i\}}\ell_k
$$
is still divisible by $H$, as $H$ is no pole line. Define
$$
       R_C(X)=[\infty\in C] c_\infty X
                       -\sum_{i\in C\setminus\{\infty\}}\frac{c_i}{X-i}.
$$
Its simple poles are precisely $C$, so its degree is $|C|$. At
every edge $xy$ in a different component $C'$ we may evaluate
$F_C$ on the quadratic with roots $x,y$. No factor in the
denominator vanishes. For finite roots division by the product
of the lines gives $(R_C(x)-R_C(y))/(x-y)=0$. For roots $\infty,y$
use the linear polynomial $Z-y$, giving
$\sum_{i\in C}c_i/(i-y)=0=R_C(\infty)$. Thus $R_C$ is constant
on $C'$. Consequently $|C'|\le|C|$. Interchanging $C,C'$ proves
equality. All the components are complete fibres of $R_C$,
including its pole fibre. Equivalently the binary forms with
these root sets lie in one pencil, the span of the homogeneous
numerator and denominator of $R_C$.

### One factor accounts for the whole kernel

Take more than $(j-1)(j+2)/2$ legal pairs for $j\ge2$ and let $K$
be the space of linear relations on their reciprocal vectors over
the algebraic closure. If $K\ne0$, one irreducible factor $H$ of
$F$ works **simultaneously for every relation**. Indeed the proof
of (3) forces a common factor for every nonzero relation, even
when $F$ is reducible. Divisibility by any specified factor is
a linear condition on $K$. Finitely many proper subspaces cannot
cover $K$ over an infinite field, as a product of nonzero linear
forms annihilating them would vanish everywhere.

By §3 applied to $\ell_0\ell_\infty G$, each relation is a
multiple of the original coefficients on each block and zero
on the blocks containing $0$ or $\infty$. Therefore
$$
 \dim K\le \#\{\text{blocks meeting neither }0\text{ nor }\infty\}.
$$
The factor has a disconnected graph if $K\ne0$. When $j+2$ is
prime, the rank must be $j$. More generally, for $p_0$ the least
prime factor of $j+2$ the rank is at least
$j-\lfloor(j+2)/p_0\rfloor+1$. Rank is unchanged on extending
the field.

Given $A$, the solutions for the $U_z$ in (1) form a translate
of $K$. Thus a block touching $0$ or $\infty$ determines all the
corresponding $U_z$. The only way this determines no coordinate
is for $\{0,\infty\}$ itself to be a block. All blocks are then
pairs, the degree of $H$ is one, and $R_{\{0,\infty\}}(X)=X+A/X$.
Every other block is $\{a,A/a\}$. If $j=2r$, then
$\pi_D=A^r$ and $A^{r+1}=c/\pi_I$. Over a fixed core all
exceptional four-label sets therefore use the **same** inversion,
since cubing is bijective on $\mu_{256}$.

These deductions have a separate [Lean check](../../../ArkLib/Research/ProximityGap/Frontier/ListPoleFibres.lean)
of the finite partition, common subspace, dimension and inversion
steps. The geometric inputs remain written.

## 5. Four exceptional labels

Assume $j=4$, so the core has 27 labels and the pole set has six.
Let $n$ be the number of ordinary labels available. Work with
one selector per listed message, as in the
[two-label count](list-two-defects.md#2-the-interpolation-equation).
Two different selectors meet in at most 31 labels. In particular
at this fixed core any two completing pairs are disjoint.

### A small graph can be counted before observing a single completion

Suppose (2) splits. A smallest component has degree one or two.
There are 15 matchings on six vertices, and 70 simple 2-regular
graphs, namely 60 six-cycles and 10 pairs of triangles. By §3
each possibility determines at most one factor, independently of
$I$ and its product. Ignore graphs not realized by any factor.

Let $U_l(m)$ bound the number of $l$-subsets of $m$ allowed
labels avoiding one query with prescribed product and prescribed
nonzero locator value at that query. The positions of the allowed
labels may be arbitrary. For each fixed $D$ the number of
reducible cores is at most
$$
     E(n)=85\cdot256\, U_{27}(n)+
                    3\left\lfloor\binom n{25}/338\right\rfloor .       \tag{4}
$$

Indeed, an edge from $\infty$ to a label $a\in D$ fixes $U_a$
since $c_\infty=1$. This fixes $L_I(a)$ by (1). Allow 256
possible products of $I$ and all 85 graphs.

If there is no such edge then the graph is a matching containing
$0\infty$. There are only three. The edge $0\infty$ fixes $A$
and therefore the product of $I$. An edge $ab$ among the remaining
poles fixes $U_a/U_b$ and therefore $L_I(a)/L_I(b)$. To count
these cores, remove any two of the 27 labels. The 25 remaining
labels determine the missing pair's product $t$ and its ratio
$Q(a)/Q(b)$. If $t\ne ab$ these determine the sum as well, since
two different sums $s,s'$ giving the same ratio would satisfy
$$
               (a-b)(t-ab)(s-s')=0 .
$$
At most 13 of the 351 possible deletions have product $ab$.
Counting the remaining 338 or more per core proves the second
term of (4). Every exceptional core has at most 114 disjoint
completions, since four labels are exceptional and 27 are in $I$.

### The remaining cores

Write $d_I$ for the number of selected completions of $I$.
For an irreducible curve the number $e_I$ of ordered independent
quadruples of their reciprocal vectors satisfies
$$
           e_I\ge d_I(d_I-1)(d_I-9)_+^2 .
$$
The first two distinct directions are independent. At each of
the next two steps the span so far is contained in a hyperplane.
Equation (3) leaves at most nine completions there. The integer
secant through 62 and 63 gives
$$
                 766258 d_I\le36884358+e_I .
$$
For $d_I\ge9$ the difference factors as
$(d_I-62)(d_I-63)(d_I^2+106d_I+9443)$ when using the lower
bound. For smaller values the inequality holds directly.

For $j=2,3,4$ define
$$
      Z_j(n)=256 U_{31-j}(n-2j)
                \prod_{i=0}^{j-1}\binom{n-2i}{2}.                    \tag{5}
$$
This charges an ordered independent tuple of $j$ completions
and the product of the core. Given these data, (1) determines
all $U_z$ and hence $L_I(z)$ for each $z\in D$. Use just one
of those values in the locator estimate. The core must avoid
all $2j$ labels appearing in the tuple. This last exclusion is
important at the numerical boundary.

Each row with these four defects gives $\binom{29}2=406$
deletions. The total number of such rows for fixed $D$ is
therefore at most
$$
 M_4(n)=\frac{36884358\binom n{27}+Z_4(n)}{406\cdot766258}
                         +\frac{114 E(n)}{406}.                     \tag{6}
$$
Thus the singular case is paid for by the forced residue ratios,
even though no independent quadruple may exist there.

## 6. A counterexample to a uniform rank assumption

Take a primitive 256th root $\eta$ in the BLS scalar field and
$k=\eta^5$. The involution $z\mapsto k/z$ has no fixed labels.
Take $D=\{\eta,\eta^2,\eta^3,\eta^4\}$, two of its pairs.
Of the remaining 126 pairs take thirteen whole pairs and one
member of a fourteenth to form $I$. Use $c=k\pi_I\pi_D$.

Set $H(Z)=Z+k/Z$ and
$$
 R(Z)=H(Z)+\frac{\alpha}{H(Z)-H(\eta)}
                +\frac{\beta}{H(Z)-H(\eta^2)}.
$$
Choose $\alpha,\beta$ to give residues 1 and 2 at $\eta,\eta^2$
respectively. Explicitly $\alpha=1-k/\eta^2$ and
$\beta=2(1-k/\eta^4)$. If the residue at $a$ is $u$,
the residue at $k/a$ is $-ku/a^2$. These four nonzero residues
define the four changes of the word via (1).

On each of the 112 intact pairs $R$ has a common value $r$.
For the concrete choice of $I$ in the verifier all 112 values
are different. For any such $r$ the expression
$$
     f_r(Z)=Z^{32}-c/Z-L_{D\cup I}(Z)(R(Z)-r)
$$
is a polynomial of degree at most 31. The leading terms cancel
and the pole at zero cancels by the product rule. The other
denominators divide $L_{D\cup I}$. On the 31 core and defect
labels it agrees with the same word independently of $r$,
and it also agrees on the corresponding completing pair.

Every one of these pairs has $t=k$, so
$Q(z)=z(H(z)-s)$. Each pair of reciprocal poles gives
proportional coordinates of the direction. The rank is two,
as is also clear from injectivity of the projective points.
In (2) the factor is the line $t=ku$. Its matching graph is
precisely the three pairs $0\infty$ and the two pairs in $D$.
This is an actual small list, far below budget.

## 7. Prices on the remaining set of labels

For clarity, here are all changes to the inputs from the
[three-label calculation](list-three-defects.md#5-shorter-locators-at-the-same-prime).

**Locator multiplicity.** Rotate the query to 1. With $m'$ allowed
sites, at most 15 have exponents divisible by 16. If exactly $e$
are available, there are $M=m'-e$ ordinary positions. After fixing
the selected high-valuation sites take $N$ remaining selected
sites. For $N\ge17$ use
$$
 C_N(M)=\min_r
       \left\lfloor\frac{\binom M{N-r}K_r}
              {\binom Nr\theta_{N,r}}\right\rfloor,\qquad
 \theta_{N,r}=
 \frac{2.76-0.004607-
     N\sqrt{0.7716/3}/(1+\sqrt{(N-r)(N-1)/r})}{2.76+1.595}.
$$
Take $13\le r\le17$, $r<N$ and $\theta_{N,r}>0$.
The [moment proof](list-uniform-anchor.md#3-what-can-a-partial-set-predict)
uses a sample from a fixed set. It does not require all 240
positions to be available. The bounds $K_r$ for exact collisions
on the full set still apply. Only the count of possible samples
changes. For $N<17$ use
$C_{17}(M)\binom M{17-N}/\binom{M-N}{17-N}$ rounded down, by
padding inside the allowed set. Finally take
$$
 U_l(m')=\max_{\max(0,m'-240)\le e\le15}
               \sum_{i=0}^e \binom ei C_{l-i}(m'-e).
$$
All inputs here have $l\ge27$ and ample padding room.

**Clean rows in the physical theorem.** For $243\le n\le256$ use
the exact expression $C_n$ in equation (7) of the
[coupled direction count](list-coupled-directions.md#6-combine-the-charges)
at the actual $n$. We need that expression only for the messages
belonging to no region of size 153 or more. Here is why its use
extends below the three sizes in that note.

* In the count on 36 sites, deleting $256-n$ labels leaves
  each matching of initial size $k$ with size between
  $k-(256-n)$ and $\min(k,\lfloor n/2\rfloor)$. Use the largest
  correction in this range for each of the two initial sizes.
  The cubic pencil count on the full grid remains an upper bound.
* In the two-origin calculation $t=n-33$ satisfies
  $210\le t\le223$. There are at most 111 exterior pairs
  of a given product. The second moment is on the full grid,
  and the cell inequality only replaces $t$ by its upper bound
  223. The self-transition correction $2t-293$ stays positive.
* The shortening estimate for intermediate regions depends on
  $n$ through its displayed binomials and interpolation parameters.
  In every term the verifier checks the interpolation dimension
  inequality, the characteristic condition and the positivity of
  the final denominator. We do not extend the subsequent
  classification of the larger regions.

The [extra-coordinate proof](list-auxiliary-product.md#3-there-is-room-for-only-one-large-patch)
gives at most one large region since $306-n>33$. It costs at most
$2^{30}U_{33}(255)$ with the original full-grid bound for size 33.
As there we may truncate to $B$ messages at the outset.
For the scalar theorem simply use the price of the accepted
predictions on the clean rows.

**Rows containing changes.** With $n=m-d$, the total contribution
to either theorem is at most
$$
 256d U_{32}(255)+\sum_{j=2}^4\binom dj M_j(n)
           +\sum_{j=5}^d\binom dj\frac{\binom n{32-j}}{33-j}.          \tag{7}
$$
Use the original full-grid estimate at size 32. The [two-label
proof](list-two-defects.md) gives
$M_2=(6\binom n{29}+Z_2)/1350$. The [three-label proof](list-three-defects.md)
gives $M_3=(1170\binom n{28}+Z_3)/(162\cdot435)$ with
the secant $162u\le1170+u(u-1)(u-5)$ for integers $u\ge5$,
by $(u-9)(u-10)(u+13)\ge0$. For $u<5$ use $162u\le1170$.
Equation (6) gives $M_4$. The last sum still counts only
disjoint 32-subsets, so it loses the information in (1).

Here are selected upper bounds in millionths of $B$, rounded
up after each entire sum.

| Model | Changes | Rows with changes | Total |
|---|---:|---:|---:|
| Physical | 0 | 0 | 986748 |
| Physical | 1 through 8 | 174710 | 866355 |
| Physical | 9 | 251278 | 563421 |
| Physical | 10 | 348491 | 624741 |
| Physical | 11 | 468441 | 713228 |
| Physical | 12 | 612810 | 830325 |
| Physical | 13 | 782834 | 976480 |
| Scalar, $2^{30}$ predictions | 0 through 13 | 624140 | 643289 |
| Scalar, $2^{30}$ predictions | 14 | 780496 | 799644 |
| Scalar, $2^{30}$ predictions | 15 | 957924 | 977073 |

For the smaller scalar palette add only $2^{22}U_{33}(255)$
to (7), giving less than $0.959B$ throughout. The same prices
exceed the budget at 14 physical or 16 scalar changes. Neither
of those failures is a construction.

## 8. Verification and next obstruction

[The exact verifier](../../../scripts/probes/probe_list_pole_components.py)
counts the small regular graphs, constructs and checks the BLS
example, and computes the prices with exact fractions and outward
integer square roots. The [component module](../../../ArkLib/Research/ProximityGap/Frontier/ListPoleComponents.lean)
checks the dimension identity for the intersection bound, the
regular graph comparison, the local agreement and ratio steps,
and the reciprocal difference. The [counting module](../../../ArkLib/Research/ProximityGap/Frontier/ListFourDefects.lean)
checks the integer secant, summation and deletion argument.
The factor theorem, interpolation, independent-tuple construction
and assembly of the numerical bounds are written mathematics.

The graph theorem applies without a fixed bound on $j$. It gives
a way to diagnose the loss of rank before counting witnesses.
The independent-tuple count still charges two labels for each
additional coefficient it recovers. For large $j$ the cost of
these labels overwhelms the one locator bound used in (5). The
current calculation also makes no assertion that an arbitrary
physical list must have 33 complete fibres.
