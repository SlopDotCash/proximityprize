# Arbitrary blocks at equality in the degree bound

## Can an unrelated partition replace the multiplicative fibres?

Here is an exclusion for an arbitrary collection of disjoint blocks.
The grouping need not come from a function, and no proportionality
of the evaluations on a message space is assumed. The degree after
removing the common agreements is important.

Use $n=256h=2^{30}$ and $k=32h$ over any eligible prime field on
a smooth multiplicative coset, at any positive width. Write
$B=154095187621958656428822154526901524485$ for the minimum budget.
Fix integers
$$
 h<m\le\left\lfloor(32h-1)/31\right\rfloor,\qquad
 g=32h-1-31m.
$$

**Theorem.** Fix $g$ common sites and any number of disjoint blocks
of $m$ sites each, disjoint from the common sites. For every received
word fewer than $B$ messages agree at all the common sites and
throughout at least 33 blocks of their choice.

The guaranteed hits are $g+33m=32h-1+2m$. At $m=h+1$ this is
$34h+1$. At $m=h$ the same formula would give $34h-1$ and the
theorem would be false by the reserved-fibre construction. The
result leaves open partial agreements and families with additional
degree after the common sites have been divided out.

### Outline

Represent each block by the polynomial vanishing on it. In a
large list there are many ways to change two selected blocks while
keeping 31 others. Such a change uses up all the available degree.
The equations at the gained blocks then reveal which of the
vanishing polynomials lie on the same projective line, also called
a pencil here.

There are two parts to the proof. When no pencil is large, we count
how many different interpolations can use one set of 33 blocks.
The precise variance matters. In the orthogonal decomposition on
subsets, any order from two on sees disjoint contributions from
different pencils before projection. This is because a pair of
blocks determines its pencil. At order one that argument fails,
and we use an average over the two ends of a pair.

When a large pencil is present we use it to define a rational map.
A projection of the messages then counts how the data on the
entire pencil agree across different selections. A Wronskian
bound prevents the blocks outside the pencil from collapsing into
too few values of this map.

## 1. From physical observations to a reciprocal count

Scale the coset to the group. For vector messages use a scalar
projection with independent indeterminate coefficients and work
over the algebraic closure of the resulting rational function
field. This preserves distinctness, degrees and every hit. Subtract
one message and divide by the common-site vanisher, making the
same transformation to the received symbols elsewhere. The
degree is now at most $31m$.

Denote the monic vanisher of block $i$ by $P_i$. These forms of
degree $m$ are pairwise coprime. If there are $N$ blocks then
$(N-31)m\le224h+1$, so $N\le254$. Mark a 33-set $T$ per message
on which it agrees throughout. Any 32 blocks determine at most one
message. Thus the 32-subsets of the marked sets, called shadows,
are disjoint across messages.

Assume there are $M\ge B$ messages. For this section pad the
configuration to $n_0=254$ labels by adding generic projective
points outside the lines already determined. Padded labels are
never selected. All projective lines below are intersections with
the finite configuration, including lines with only two points.

Fix a selector $T$ and an exterior label $x$. Form the graph on
$T$ whose edges $ij$ record other selectors retaining $T-\{i,j\}$
and gaining $x$. The graph is empty if $x$ is padded.
For an edge, the difference of the corresponding messages is a
nonzero scalar times $\prod_{a\in T-\{i,j\}}P_a$ by the degree
bound. Reducing at block $x$, it follows that all edges give the
same projective product
$$
 P_i P_j \pmod{P_x}.
$$
Indeed all differences agree there with the same error vector
of the original message, and all retained factors are units.
The images of $P_i$ in the quotient by $P_x$ are proportional
precisely when their projective points belong to the same line
through $P_x$. This uses equality of degrees. Multiplication by
the common product and inversion pair these direction classes
by an involution, allowing fixed classes and missing partners.

Write $d_i$ for the vertex degrees. For the 33-set $U=T-i+x$,
exactly $1+d_i$ of its 32-subsets are occupied shadows. The first
is $U-x$. Every other one, say $U-j$, comes from an exchange
deleting $i,j$ and gaining $x$. Its final added label cannot be
$i$, since then two selectors would share 32 blocks. Conversely
each edge at $i$ supplies this shadow. Thus as $T,i,x$ vary,
each $U$ encountered is counted with total weight one if we
assign weight $1/(1+d_i)$ to each occurrence. No selector can
itself be encountered. Consequently
$$
 \sum_T\sum_{x\notin T}\sum_{i\in T}\frac1{1+d_i}
 \le \binom{254}{33}-M.
$$

Two paired classes of sizes $a,b$ contribute at least
$a/(1+b)+b/(1+a)\ge a/(1+a)+b/(1+b)$.
A fixed class of size $a$ contributes at least $a/(1+a)$.
For each line $L$ put $b=|L|$, $u=|L\cap T|$. Summing the
class charges over $x$ gives at least $\sum_L(b-u)u/(1+u)$.
Since $\sum_L(b-u)u=33\cdot221$, define
$$
 f_b(u)=\frac{(b-u)u(u-1)}{2(u+1)},\qquad S(T)=\sum_L f_b(u).
$$
The preceding upper bound on reciprocal charges implies
$$
 \mathbb E_T S(T)\ge
 \frac{33\cdot221}2+1-\binom{254}{33}/M>1701.789. \tag{1}
$$

## 2. A simultaneous constraint on small pencils

First suppose the maximum line size $\ell$ is at most 87.
Put $P=254\cdot253$. Use $\mathbb E_b$ for the law of the size
of the line containing two uniform distinct labels. Each line
has probability $b(b-1)/P$.

We need two constraints on this law. There exists $c\in[0,\sqrt{254}]$
such that
$$
 c^2+\sum_L\frac{(b-c)_+^2}{b-1}\le254. \tag{2}
$$
To prove this, set $w_L=(b-c)_+/(b-1)$ and choose $c$ by
continuity so that $\sum_Lw_L=c$. Summing $b w_L$ gives the
left side of (2). The squared norm of the point incidence vector
with line weights $w_L$ is at most
$c^2+\sum_L(b-1)w_L^2$, since distinct lines meet at most once.
This also equals the left side. Cauchy's inequality over the
254 points proves (2), including the stated bound on $c$.

Also
$$
 \mathbb E_b(1/b)\ge\ell(254-\ell)/P. \tag{3}
$$
Count pairs crossing a largest line. Each other line joins at
most one of its points to at most $b-1$ outside points.

## 3. Transferring to uniform subsets without losing the variance

Set $k_0=32$. For each $b$, start $p_b(0)=0$ and successively set
$$
 p_b(i)=\max\left(0,\frac{33 f_b(i)-i p_b(i-1)}{33-i}\right),
 \qquad 1\le i\le32.
$$
Raise $p_b(32)$ to at least $f_b(33)$. Only feasible occupancies
will be used. On a uniform 32-subset $A$ put
$F(A)=\sum_L p_b(|L\cap A|)$. Averaging over the 33 omissions
of a selector dominates $S(T)$ by the recurrence. Occupied
shadows have density $33M/\binom{254}{32}>1/8.765$.
Conditioning on occupancy and applying Cauchy to the centered
indicator gives
$$
 \mathbb E_T S(T)\le\mathbb EF+\sqrt{7.765\operatorname{Var} F}. \tag{4}
$$

For a single line define $h_j(b)$ as the expectation of
$\Delta^j p_b(X_j)$ where $\Delta f(x)=f(x+1)-f(x)$ and $X_j$
counts successes in $32-j$ draws without replacement among
$254-2j$ labels with $b-j$ successes. Use $0\le j\le\min(b,32)$.
Put
$$
 K_b=\frac{P}{b(b-1)},\quad m_b=K_b h_0(b),\quad
 v_b=\frac{253 h_1(b)}{b-1},\quad
 r_b=K_b\sum_{j=2}^{\min(b,32)}
 \binom bj\frac{\binom{254-2j}{32-j}}{\binom{254}{32}}h_j(b)^2 .
$$
For every real $v$ we claim
$$
 \mathbb EF=\mathbb E_b m_b,\qquad
 \operatorname{Var} F\le\mathbb E_b\left[14.1(v_b-v)^2+r_b\right].
 \tag{5}
$$

### Proof of the decomposition used in (5)

Use ordinary Euclidean inner products on functions of subsets
of a fixed size. For each $j$ let $U_j$ send a function on
$j$-subsets to the sum of its entries over the $j$-subsets of
a 32-set. Let $H_j$ consist of those functions whose sum on
all supersets of each $(j-1)$-subset is zero. Take $H_0$ to
be the constants. For $f\in H_j$ the sum on supersets of any
smaller set also vanishes, by summation downwards.

For a fixed subset $B'$ and a function of $|J\cap B'|$, expand
that function in the binomial basis $\binom{|J\cap B'|}a$ for
$0\le a\le j$. Its inner product in the $j$-set variable $J$
with $f\in H_j$ only sees $a=j$. The coefficient there is the
$j$th forward difference at zero, and the remaining sum is
$\sum_{J\subseteq B'}f(J)$. For $|B'|<j$ the inner product is
zero by the same reasoning on the shorter range.

For $B'$ of size $j$, the kernel of $U_j^*U_j$ is
$\binom{254-2j+i}{32-2j+i}$ with $i=|J\cap B'|$, counting
common 32-supersets. Its $j$th difference is
$D_j=\binom{254-2j}{32-j}$ by Pascal's identity. Thus $U_j$
scales squared norms on $H_j$ by $D_j$ and its image there is
orthogonal to every earlier level by the smaller-set argument.
The dimensions of the $H_j$ are at least
$\binom{254}j-\binom{254}{j-1}$ by the number of equations,
so the orthogonal images exhaust the space by telescoping.

For $B'=L$, summing $p_b(|A\cap L|)$ over $A\supseteq J$ gives
a function of $i=|J\cap L|$ whose $j$th difference is
$D_j h_j(b)$. To see it, choose $j$ disjoint pairs, each with
one point on $L$ and one outside. Form $J$ by taking one point
per pair. Sum over the $2^j$ choices with alternating signs,
positive for the all-inside choice. A 32-superset containing
both points of any pair cancels. For one choice from each pair
the other $32-j$ points are chosen away from all pairs. The sum
over signs is exactly the forward difference on the number of
remaining points in $L$. This proves the formula. For $b<j$
there is no contribution.

Consequently the level-$j$ component of $F$ equals $U_j$ applied
to the orthogonal projection onto $H_j$ of the vector
$$
 J\longmapsto \sum_{L\supseteq J}h_j(|L|).
$$
The mean is immediate. For $j\ge2$, distinct lines have disjoint
supports in this vector. Projection cannot increase norm. Dividing
the squared norm after applying $U_j$ by $\binom{254}{32}$ gives
exactly the upper bound whose sum over these levels is
$\mathbb E_b r_b$.

For $j=1$ the vector at each label is the mean of $v_b$ on
pairs from that label. Center the pair function by subtracting
its global mean. Write $g_i$ for the resulting vertex means and
$Y_{ij}$ for the centered pair function. For uniform ordered
distinct $i,j$,
$$
 2\mathbb E g_i^2=\mathbb E[Y_{ij}(g_i+g_j)],\qquad
 \mathbb E(g_i+g_j)^2=\frac{2\cdot252}{253}\mathbb E g_i^2 .
$$
Cauchy bounds $\mathbb E g_i^2$ by
$(252/506)\mathbb E_b(v_b-v)^2$ for any $v$. Summing the centered
vertex means over a random 32-set contributes variance
$(32\cdot222/253)\mathbb E g_i^2$, by expanding the square.
The product of the two factors is below 14.1, proving (5).

## 4. A rational certificate using two inequalities

Use the three intervals $[l,r]=[2,66],[67,79],[80,87]$ for
$\ell$. For $i=0,\ldots,31$ put $a=i/2$ and suppose
$a\le c\le a+1/2$. Define
$$
 W_b=\frac{P(b-a-1/2)_+^2}{b(b-1)^2}-254+a^2,\qquad
 D_b=\frac{l(254-l)}{P}-\frac1b .
$$
Equations (2) and (3) give $\mathbb E_b W_b,\mathbb E_b D_b\le0$.
Use $t=430,v=46$ with the following exceptions for $[2,66]$.

| $i$ | $t$ | $v$ |
|---|---:|---:|
| 18 | 300 | 52 |
| 19 through 24 | 205 | 65 |
| 25 through 31 | 190 | 67 |

For each of these 96 cases the [exact replay](../../../scripts/probes/probe_list_block_pencils.py)
constructs nonnegative rational $z,y$ satisfying simultaneously
for every $2\le b\le r$
$$
 m_b+\frac{t+7.765[14.1(v_b-v)^2+r_b]/t}{2}
 \le1699+zW_b+yD_b .
$$
It finds them by comparing every lower bound on $z$ to every
upper bound on $z$ and intersecting the resulting intervals for
$y$, then checks the original inequalities at the rational point.
Average over $b$ and apply $\sqrt x\le(t+x/t)/2$ in (4) with (5).
This gives $\mathbb E_T S(T)\le1699$, contradicting (1).

## 5. What a large pencil implies outside itself

It remains to treat a line of size $\ell\ge88$. Use the actual
blocks on it. Two span a pencil with parameter $R=A/D$ of degree
$m$, choosing its coordinate finite on the grid. The blocks on
this line are complete fibres, since their coprime vanishers are
linear combinations of $A,D$. On each outside block $j$ write $d_j$
for the number of distinct parameter values. We have $d_j\ge2$,
since $d_j=1$ would put that block on the line.

Write $\tau=m/h$ and $s$ for the order of the rotation and reflection
group fixing $R$, divided by $h$. Then $1<\tau<32/31$ and $s\le1/32$
because the order is dyadic and divides $m$. Use the
[Wronskian collision bound](list-fibre-clocks.md#1-collisions-outside-the-symmetry-group),
which remains valid up to $\tau=32/31$ by the same independence and
characteristic estimates. Each complete fibre supplies at least
$m(m-sh)$ ordered pairs outside the group, so
$$
 \ell\le 512/(7\tau)+34(1-s/\tau)<108.
$$
Each outside block contributes at least $m^2/d_j$ ordered
collisions including group pairs, by Cauchy. Hence
$$
 \ell+\sum_{j\text{ outside}}\frac1{d_j}
 \le\frac{256s+512(\tau-s)/7+34(\tau-s)^2}{\tau^2}<111 .
$$
For $N=254$, use $223m\le224h+1$ and dyadic divisibility to
get $s\le1/256$ and replace 111 by 108. These rational estimates
use that the displayed function increases in $s$ and decreases in
$\tau$ on this range. Write $W=108$ at $N=254$ and $W=111$
otherwise. In the latter case pad to $N=253$ with dummy outside
labels never selected and with $1/d_j=0$ for counting.

### One projection for many choices of the inside blocks

Fix a layer having $a$ inside and $b=33-a$ outside labels per
selector, initially $a,b>0$. Fix $b-1$ outside labels $C$ and
consider the messages using all of them. Subtract one such message
and divide by $\prod_{j\in C}P_j$. The new degree is at most
$(a-1)m$, and on the other blocks there is still one received
word. Group the differences by their image modulo
$$
 U=D^{a-1}\langle1,R,\ldots,R^{a-1}\rangle.
$$
For a group let $J$ be the **union** of all its selected inside
labels, of size $a+v$.

Distinct groups have disjoint $(a-1)$-shadows of their unions.
Indeed on each label in a union, the discrepancy of any member
from the data is a scalar times $D^{a-1}$ throughout the block.
This follows by comparing to a member selecting that label.
If $a-1$ labels belong to two unions, interpolate these scalar
differences on their distinct parameter values. After subtracting
an element of $U$, the difference vanishes on the $a-1$ complete
blocks. It is therefore a scalar multiple of their product, itself
in $U$. This proves the assertion, including $a=1$ where all
residuals are constants.

The group has size at most $\binom{a+v}a$, since $a$ inside labels
and $C$ determine a message. Fixing the last outside label $j$
gives at least $s_j=\min(a,d_j)$ additional interpolation values
for differences within $U$, all distinct from the inside labels.
Thus the number with final label $j$ is at most
$$
 \binom{a+v}{a-s_j}/\binom a{s_j}
 =\binom{a+v}a/\binom{v+s_j}{s_j}.
$$

### Weighting the last outside label

Put $o=N-\ell$, $u=o-b+1$. For any $1\le t\le10$ with
$t\binom{t+a}a\ge(t+1)u$ set
$$
 w(j)=\min\left(1,\frac{t\binom{t+j}j}{(t+1)u}\right)
 \quad\text{and give label }j\text{ weight }w(s_j).
$$
In particular $w(a)=1$. The sum of these weights on the group
is at most $t\binom{a+v}{a-1}/a$. For $v<t$ use the whole group
bound. Otherwise apply the individual bound and use the fact that
$(v+1)/\binom{v+s}s$ is nonincreasing in $v$ for $s\ge1$, then
sum over the $u$ outside choices. Summing over the disjoint shadows
therefore gives at most $t\binom{\ell}{a-1}/a$ for each $C$.

Distribute the unit count of each message over its $b$ omissions
from the outside labels proportionally to their weights. For each
$C$ the denominator is at least the sum of weights on $C$ plus
$\delta=w(\min(2,a))$. The sum of the deficits from weight one
over all $o$ labels is at most
$$
 E=\min\left(o,\left\lceil(W-\ell)
 \max_{2\le j<a}j(1-w(j))\right\rceil\right)
$$
using zero for the empty maximum. This follows by the reciprocal
collision estimate. To maximize the sum over $C$ of the reciprocal
denominators, one may increase the total deficit to $E$ and
concentrate it into $E$ entries of size one. The function is convex
and symmetric in the deficits, so moving two fractional entries
to an endpoint at fixed sum attains at least the original value.
The resulting layer bound is
$$
 \frac{t\binom\ell{a-1}}a
 \sum_i\frac{\binom Ei\binom{o-E}{b-1-i}}{b-1-i+\delta}.
$$
Take the minimum over applicable $t$ and the elementary bound
$\binom\ell a\binom ob$ divided by the largest applicable one
of $\ell-a+1$ when $a>0$ and $o-b+1$ when $b>0$. The latter
bound counts the shadows obtained by one inside or one outside
deletion, and covers the endpoint layers too.

Summing over $a$ and checking $88\le\ell\le107$ gives the
following strict upper bounds. Both maxima occur at $\ell=88$.

| Labels used for the count | Upper bound divided by $B$ |
|---|---:|
| 253 | 0.987679 |
| 254 | 0.998103 |

This contradicts overflow and finishes the written proof.

## 6. What persists with misses and extra degree?

There is a second proof which gives a stronger inverse statement.
The conclusion is now a pencil **with polynomial coefficients**.
As before use arbitrary positive width, by scalar projection.
Let $N\le254$, and allow $m,g$ with
$$
 s=32h-1-g-31m\ge0,\qquad D=s+3r,\qquad 253D<m .
$$
Each message marks 33 blocks and has at most $r$ misses across
their union with the $g$ common sites. There is no assumption
that the missed sites are shared. The $N$ blocks and the common
set remain disjoint.

**Inverse theorem.** If $M\ge B$, there is a set of at least **118**
blocks, with two distinct anchors $a,b$ among them, such that
$$
 \Delta P_i=A_iP_a+B_iP_b
$$
for every block in this set, with common $\Delta\ne0$ and all
coefficients of degree at most $252D$. For $s=0$ and $m>h$ the
hypothesis allows at least 5,526 misses. For $s=1,r=0,m=h+1$ this
is a constraint at exactly $34h$ selected hits per message.

### One projective space for all the exchanges

Work over $K(X)$. In the vector space freely generated by the
$N$ labels, take the quotient by the linear span of **all** relations
$\sum_i c_i P_i=0$ with polynomial coefficients of degrees at most
$D$. Denote the images of the labels by $v_i$. No image vanishes,
since evaluation on the $P_i$ factors through the quotient.

No two images are proportional. Indeed if a two-term relation
belonged to the span of the short rows, take a basis of $d$ such
rows, $d\le N-1$. On deleting the two columns the rank would drop
to $d-1$, since neither single column can have a relation on its
own. Use $d-1$ independent remaining columns and take signed minors
to annihilate them. This gives a nonzero two-term polynomial
relation of degrees at most $dD<m$, contradicting coprimality.

Again no two selectors can share 32 blocks, since
$g+32m-2r>32h-1$. Use the same deletion graphs as in Section 1.
Suppose $ij,ik$ are two edges for exterior label $x$ and selector
$T$. Take the three messages including the original one. Multiply
their three cyclic differences by the vanisher of the union of
their marked misses, of degree at most $3r$. All differences now
vanish on the common set and the 30 shared blocks
$T-\{i,j,k\}$. After division by their vanishers the three results
are nonzero multiples of $P_k,P_x,P_j$ respectively, with factors
of degrees at most $D$. Their sum vanishes. Thus $v_j,v_k,v_x$
are collinear.

It follows that all neighbors of a given vertex lie in one class
of directions through $v_x$. Split each class according to the
target class of its vertices. The parts with edges pair up,
since an edge from class $A$ to class $B$ joins precisely the
parts with targets $B$ and $A$. Isolated vertices may be charged
separately. The paired charge from Section 1 applies to the parts.
Merging them only lowers the bound because $u/(1+u)$ is subadditive
on nonnegative inputs. This proves (1) on the quotient points,
after generic padding as before. In particular a line of size
at least 88 is necessary by Sections 2 to 4.

### Subtracting a pair function that is invisible at vertices

Fix a largest line of size $88\le\ell\le117$ and put $o=254-\ell$.
The symmetric function $H$ on distinct pairs has values
$$
 H_{\rm in}=o/(\ell-1),\qquad H_{\rm cross}=-1,\qquad
 H_{\rm out}=\ell/(o-1)
$$
according as both, one or neither of the labels are on this line.
Every row sum is zero. In (5) we can therefore replace $(v_b-v)^2$
by $(v_b-43-45H)^2$ and average over pairs. This makes no change
to the centered vertex means used to prove (5). It removes an
apparent fluctuation of the pair statistic which contributes
nothing at level one.

Put $A=\ell(\ell-1)/P$, the probability of the largest line.
For each remaining line let $j=0,1$ indicate whether it meets
the largest and $t=b-j$. Use $\mathbb E'$ for the pair law
conditional on a remaining line. Counting ordered crossing pairs,
$$
 \mathbb E' D'=0,\qquad D'=(1-A)2j/b-2\ell o/P.
$$
Intersect each remaining line with the outside labels and discard
sets of size below two. These intersections partition the outside
pairs and meet one another in at most one point. Apply (2) on the
outside to find $0\le c\le\sqrt o$. For $a\le c\le a+1/2$ set
$$
 W'=a^2-o+\frac{(1-A)P(t-a-1/2)_+^2}{b(b-1)(t-1)}
$$
with zero fraction if $t=1$. Then $\mathbb E' W'\le0$.

Write
$$
 G(b,H)=m_b+110+\frac{7.765}{440}
 [14.1(v_b-43-45H)^2+r_b] .
$$
This is the tangent of (4) at 220 with the new bound on variance.
Use $G_* = G(\ell,H_{\rm in})$ and
$G'=(2j/b)G(b,-1)+(1-2j/b)G(b,H_{\rm out})$.
For each of the 752 half-unit intervals covering the possible
$c$ for these 30 values of $\ell$, the function `split_line`
in the [replay](../../../scripts/probes/probe_list_block_pencils.py)
checks that some $z\ge0$ and unrestricted $y$ give
$$
 A G_*+(1-A)G'\le1701+zW'+yD'
$$
for every remaining type $2\le b\le\ell$, $j\in\{0,1\}$.
It eliminates $y$ by comparing all upper and lower bounds and
tests the least candidate $z$ directly. Taking expectations
contradicts (1).

Thus a line has at least 118 points, all genuine. Extend any two
on it to a basis of the quotient. The complementary columns in
a basis of short rows form an invertible square matrix of size
$d\le N-2$. Solving for the complementary coordinates by Cramer's
rule gives the claimed common determinant and coefficients, since
each minor has degree at most $dD$. Evaluating on the $P_i$ proves
the inverse theorem. When $D=0$ the bound of 107 in Section 5 now
suffices by itself.

### Why a moving pencil is different

Take $m=h+1$, $g=h-34$, $s=2$ and no misses. Choose 254 power
fibres and append a distinct point $b_i$ from the two unused
fibres to each. The common sites can be chosen in the remaining
space. With $Y=X^h$ these block polynomials are
$$
 P_i=(Y-a_i)(X-b_i).
$$
Any three $Y-a_i$ satisfy a constant relation with nonzero
coefficients. Multiplying by the three linear factors gives a
relation on the corresponding $P_i$ with coefficients of degree
two. Thus all 254 points lie on the quotient line, whereas no
three $P_i$ are on a constant line. For the latter assertion,
a relation would have to annihilate all four coordinate rows
$1,a_i,b_i,a_i b_i$. The first three rows force the three $b_i$
to be affine in $a_i$ with nonzero slope. Then the fourth row
gives a nonzero Vandermonde determinant with the first two.
This example concerns the block polynomials alone. It gives no
overflow. It prevents deducing a constant line solely from the
conclusion of the inverse theorem.

## 7. Detecting the blocks from only seven intersections

Take $0\le g<m$ and mark sets of $g+33m$ actual hits per
message. Suppose that for any nonempty selection of at most
**seven** messages, the size of the intersection of their
marked sets is congruent to $g$ modulo $m$. Then the sets
consist of $g$ common sites and 33 blocks each, from a single
collection of disjoint blocks of size $m$.

Here is why a local test works. Suppose $r\ge8$ sets give a
smallest failure. Inside the first set test membership in the
next $r-2$ sets, in every possible pattern of yes and no.
The size in each of the $2^{r-2}$ cells is zero modulo $m$,
except in the all-yes cell where it is $g$ modulo $m$.
Indeed each no condition subtracts an intersection, so
inclusion-exclusion cancels the common residue. Now further
intersect each cell with the final set. The term involving all
$r$ sets occurs once, with coefficient $1$ or $-1$. Therefore
every cell gives the wrong residue after this last intersection.
In particular all cells other than the all-yes cell were nonempty,
so the first set has at least $(2^{r-2}-1)m+g$ sites. This
contradicts its size. Thus every intersection has the required
residue. The same inclusion-exclusion argument on all membership
patterns gives the asserted partition. Ignore sites belonging to
none of the marked sets.

For $g=32h-1-31m$ as at the start of the note, this test by
itself excludes overflow. Two cases exactly at the desired
threshold help illustrate the limitation.

* If all marked sets have size $34h$ and intersections of up
  to seven have size divisible by $h$, take $g=0$ and 34 blocks
  instead of 33. The argument still works since $34<63$.
  There are at most 256 blocks. No two messages share 32 of
  them, so their number is at most
  $\binom{256}{32}/\binom{34}{32}<0.674 B$.
* If $m=h+1$ and $g=h-33$, the test gives 33 blocks per
  message and $s=1$. Since $g+255m>256h$, there are at most 254
  labels. Section 6 forces the moving pencil under overflow.
  A [rotation test](list-moving-rotations.md) in fact forces
  at least eleven targets to move after three are fixed. No rotation
  of order at least 65,536 can nearly permute three of the 118
  blocks.

Six tests would not suffice for the partition statement even
for sets of size $34h$. On seven binary coordinates place mass
one at every odd-parity vertex and mass $h-1$ at every even-parity
vertex. Treat coordinates as tests on the resulting distinct
sites. Every intersection involving one through six coordinates
has size divisible by $h$, and each coordinate has mass $32h$.
Add $2h$ private sites per coordinate. The sevenfold intersection
still has size one. This example concerns set systems only.

## 8. A large collection close to known fibres

Now take $m>h$, $s=32h-1-g-31m\ge0$, $g\ge0$ and
$s\le2(m-h)-1$. Thus $g+33m\ge34h$ and $N\le254$ by the
physical site count. Require complete agreement on the common
sites and the selected blocks. The following condition suffices
to exclude overflow throughout this range of $s$, without
requiring $253s<m$.

**Theorem.** Suppose 136 of the blocks each contain more than
$(m+h+s)/3$ sites of a corresponding complete fibre of one
degree-$h$ rational map. The 136 fibres must be distinct. Then
$M<0.998291 B$ for arbitrary data on all blocks.

Choose the map coordinate so the fibres are given by $A-a_iD$
with coprime $A,D$ and degree exactly $h$ for each such polynomial.
For the 136 marked labels write
$$
 P_i=E_i(A-a_iD)/D_i
$$
absorbing constants in $E_i$. Here $D_i$ vanishes on the
$r_i$ omitted sites of that full fibre and $\deg E_i=m-h+r_i$.
No three marked labels have a nonzero polynomial relation
$\sum H_iP_i=0$ with coefficient degrees at most $s$. Indeed
after clearing their three denominators the coefficients of $A,D$
have degree at most $s+m-h+\sum r_i<h$. Hence both vanish by
coprimality. The three $H_iE_i/D_i$ must then be nonzero constant
multiples of one another, since the columns $(1,a_i)$ are
pairwise independent. The reduced common expression is a
polynomial by coprimality of the $D_i$. Moreover $D_i$ is coprime
to $E_i$, so each $E_i$ divides the common expression. The $E_i$
are pairwise coprime by disjointness of the blocks. This forces
$$
 \deg H_i\ge2(m-h)+\sum r_j>s ,
$$
a contradiction.

Pad the block labels to 254. In any 33-set $U$ that is not a
selector, at most two marked labels $i$ can have the shadow
$U-i$ occupied. Otherwise three such messages share the other
30 labels and each hits two of the three distinguished blocks.
Their cyclic differences divided by the common vanisher and
the 30 retained factors give precisely the forbidden relation.

Weight the occurrences from Section 1 gaining a marked label by
$1/(137-a)$, with $a$ the number of marked labels in $U$. A selector
having $b$ marked labels contributes
$$
 (136-b)\left(\frac b{137-b}+\frac{33-b}{136-b}\right)
 =33-\frac b{137-b}\ge33-33/104 .
$$
On the other hand summing the weighted upper bound of two per set
gives at most
$$
 2\sum_a\binom{136}a\binom{118}{33-a}/(137-a)
 =\frac2{137}\binom{255}{33}
$$
by Vandermonde's identity. Division gives the stated bound.
In particular this excludes appending one extra distinct point
to each full power fibre at $m=h+1,s=1$ as a way to overflow.
The same conclusion holds for unrelated blocks so long as the
136 stated overlaps are present.

## Verification boundary

Run `python3 -B scripts/probes/probe_list_block_pencils.py`.
The program verifies the arithmetic for both ranges with integer
and rational operations. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListBlockPencils.lean)
treats the reciprocal comparison, weighted incidence identity,
the disjointness of higher-level supports, the tangent estimate
and final budget arithmetic. The reduction to pencils, decomposition
and projection are written proofs. The moving case in Section 6 is
also a written proof with the rational inequalities replayed.
The [sevenfold test](../../../ArkLib/Research/ProximityGap/Frontier/ListSevenIntersections.lean)
includes the exponential lower bound for a minimal failure and
the implication from local to arbitrary intersections. The final
membership partition and Section 8 are written arguments.
