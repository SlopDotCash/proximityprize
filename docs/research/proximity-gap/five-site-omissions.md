# Five omitted sites force at least 161 active values

Let $n=2^{30}$, $D=536870911$, $A=549453955$ and
$B=154095187621958656428822154526901524485$. Take a smooth multiplicative
grid of length $n$ over a field of characteristic zero or $p>100n^2$.
Suppose $M>B$ distinct messages of degree at most $D$ agree with one
word on at least $A$ sites each, at any positive finite interleaving
width. Mark exactly $A$ hits per message, and let $r,s$ be the affine
dimensions of the messages and their monic complementary locators.

**Theorem.** At $r+s=134$ there must be at least **161 active values**
on the common parameter line, for every such marking. More precisely,
with intrinsic message and locator degrees $d=r-1+k$ and $c=s+w$,
$$
                            k+w\ge24 .
$$
This strengthens the [160-site result](dual-shift-growth.md).
The proof uses the earlier [shift bounds](shift-growth-budget.md)
directly. It does not require a classification of relation degrees
after repeated cuts. The unrestricted case and the prize thresholds
remain open.

## 1. The two types of labels

By [field rigidity](pp26-fieldrigidity.md), the
[Schwarzian bound](schwarzian-fibres.md#6-application-to-the-list-predecessor)
and [common-agreement descent](common-agreement-quotient.md), we can
work with translated scalar messages $p_i$ spanning a base-point-free
$U\subset P_d$ of dimension $r$, and locators $Q_i$ spanning a space
of dimension $s+1$ in $P_c$. Here $P_j$ consists of polynomials of degree
at most $j$. Packing preserves the dimension sum by
[dual support](pp26-dual-support.md). Work in an affine chart containing
the finite grid, extending constants as necessary.

We have $55\le r,s\le79$, and at least $d+c+4=137+k+w$ active
values. Keep that many. There is a word $y$ such that $p_i=y$
wherever $Q_i\ne0$. Choose $d+4$ such sites $H_i$ per label.
From the [shift count](shift-growth-budget.md#1-one-quotient-word-and-the-first-count)
we have $w\ge13$ and $k\ge K(r)\ge7$, where
$$
 K(r)=\min\{j\ge0:\binom{140+j}{s}> B\binom{s+3}{3}\}.
$$
Assume $k+w\le23$. Thus $7\le k\le10$.

Write $W=U^\perp\subset P_d^*$, of dimension $k$. Let $E(T)$ be
the span of point evaluations on $P_d$ for a set $T$. Set
$$
             b=\lfloor(r+k)/2\rfloor,\qquad
             h=r+k+2-b.
$$
Call a label exceptional if some $T\subseteq H_i$ with $|T|\le b$
satisfies $\dim(W\cap E(T))\ge k-1$. Let $M_0$ be their number.
The choice of $b$ ensures that any two such supports together have
independent evaluation vectors on $P_d$.

## 2. All exceptional labels are covered using a single support

For any specified $z$ sites with $0\le z\le b$, the population hitting
all of them is at most
$$
                  P(z)=\binom{140+k-z}{s}\Big/\binom{s+3}{3}.        \tag{1}
$$
Indeed message differences in that population are multiples of the
fixed vanisher times $P_{d-z}$. The cubic multiples of the error rows
therefore have ambient dimension at most $d-z+4+4$, including four
multiples of one reference error. Each error row times $P_3$ has
dimension four and every nonzero such product crosses every other
locator line. There are at least four disagreement sites on the
other label's $H_i$ by the degree bound. Thus
[subspace separation](shared-locator-rank.md#restriction-to-whole-subspaces)
in degree $s$ proves (1) for populations of size at least two.
The right side is at least one, covering the other cases.

If there is an exceptional label, fix one witnessing set $T_0$ and
a $(k-1)$-dimensional subspace $W_0\subset W\cap E(T_0)$. In the
evaluation basis of $E(T_0)$, discard coordinates vanishing identically
on $W_0$. Write $S$ for the remaining support, $x=|S|$. Partition $S$
into classes $C$ according to proportionality of the nonzero coordinate
functionals on $W_0$.

For any other witness $T$ the intersection $W_0\cap E(T)$ has
dimension at least $k-2$. By independence on $T_0\cup T$ it is
supported on $S\cap T$. Consequently all coordinates of $S$ missing
from $T$ lie in a single class. Indeed their functionals vanish on a
subspace of codimension at most one. If none is missing, any class
works. Thus every exceptional label hits all of $S\setminus C$ for
some class $C$.

For each class of size $a$ put $z=x-a$. The kernel of one of its
coordinate functionals on $W_0$ has dimension $k-2$ and is supported
on $S\setminus C$. Hence $z\ge k-1$. Equality $z=k-2$ in the elementary
dimension bound would put every evaluation of that nonempty complement
in $W$, contradicting base-point-freeness of $U$.

The function $(z+1)P(z)$ is nonincreasing for $k-1\le z\le b$,
by consecutive binomial ratios using $s\ge55$ and $z\ge6$.
Since $x=z+a\le a(z+1)$, we get $xP(z)\le akP(k-1)$.
Summing over the disjoint classes gives the first population bound
$$
                   M_0\binom{s+3}{3}\le k\binom{141}{s}.            \tag{2}
$$
This charges the complement of each class only once, even when many
different witnesses lead to that class.

## 3. Independent omissions on the other labels

For each remaining label form a matrix $D_i$ whose rows span the
orthogonal complement of evaluation of $U$ on $H_i$. Every three
columns are independent. A dependence would give a nonzero polynomial
of $U$ supported at most three times on $d+4$ sites, which is impossible.
For $F\subseteq H_i$ with complement $T$ of size at most $d+1$,
$$
     \operatorname{rank}D_i[F]=k+3-\dim(W\cap E(T)).
$$
In fact $\operatorname{rank}D_i=k+3$, and its row combinations
vanishing on $F$ are exactly the evaluation dependencies on $T$.
Independence of evaluation on $P_d$ there identifies these with
$W\cap E(T)$. Thus every set of rank at most four has size at most
$h$, since a larger set would leave $|T|\le b$ and put the label in (2).

Choose $r$ sites $R\subset H_i$ giving an evaluation basis of $U$.
We count the independent subsets of $D_i[R]$ of size at most five.
Each contributes one dimension to the space of homogeneous forms of
degree $r$ on $P_{c+5}$, simultaneously over all remaining labels.
Here is the [triangular evaluation](cubic-locator-quotient.md#2-a-family-of-products-distinguished-by-omitted-positions).
For an independent omission $S\subseteq R$, the sites outside $S$ in
$H_i$ still span on $U$. Extend $R\setminus S$ to an evaluation basis
$B_S$ there. The product of evaluations at $B_S$ vanishes identically on
$Q_j P_5$ for $j\ne i$, because a basis detects $p_j-p_i$. On $Q_i P_5$
test it at $Q_i$ times the vanisher of $S$. Its value is nonzero while
the product for any $S'$ not containing $S$ vanishes. This proves
independence by descending size. Consequently if the uniform count is
at least $J$, then
$$
                      (M-M_0)J\le\binom{139+w}{r}.                 \tag{3}
$$

## 4. Count five-sets through a largest rank-three flat

Consider the $r$ columns at $R$. Let $F$ be a largest set of rank
three, of size $f$. We have $3\le f<h<r$ since adjoining any point
outside $F$ gives a set of rank four. Put $m=r-f,\ v=h-f$.
The numbers of independent four-sets on all the points and on
the outside points alone are at least
$$
       G=\left\lfloor\binom r3(r-f)/4\right\rfloor,\qquad
       Q=\left\lfloor\binom m3(m-f)_+/4\right\rfloor .
$$
Indeed every triple is independent, and at most $f$ columns are in
its span. Greedy extension to five gives at least
$\lfloor G(r-h)/5\rfloor$ independent five-sets.

There is a second bound. Modulo the span of $F$ the outside columns
are nonzero and their proportionality classes have size at most $v$.
The following bound the numbers of pairs, triples and independent
four-sets outside $F$ that have rank at least two **in the quotient**.
Independence of the four-sets is required in the original space.
$$
 X_2=\lfloor m(m-v)/2\rfloor,\qquad
 X_3=\binom m3-\left\lfloor m\binom{v-1}2/3\right\rfloor,\qquad
 X_4=\left(Q-\left\lfloor m\binom{v-1}3/4\right\rfloor\right)_+ .
$$
For pairs count choices in different classes. For the other sizes,
single-class sets can be counted by distinguishing one of their members.
The number of independent five-sets is therefore at least
$$
        L=\binom f3 X_2+\binom{f-1}2 X_3+(f-2)X_4+
                                 \lfloor Q(m-h)_+/5\rfloor.       \tag{4}
$$

* An outside pair of quotient rank two permits any three sites of $F$.
* An outside triple as counted above spans a space meeting the span of
  $F$ in at most a line. At least $\binom{f-1}2$ pairs in $F$ avoid
  any given line in their span. If a point of $F$ lies on it, use all
  pairs of the others by triple independence. Otherwise the forbidden
  pairs are disjoint, since two sharing a point would put three points
  of $F$ in one plane.
* An outside independent four-set of quotient rank at least two meets
  the span of $F$ in dimension at most two. At most two columns of $F$
  are in that intersection.
* The last term counts entirely outside five-sets by one further extension.

The four terms count disjoint cases. Thus (3) holds with the minimum over
$3\le f<h$ of
$$
       J_f=\sum_{j=0}^3\binom rj+G+\max\{\lfloor G(r-h)/5\rfloor,L\}.
$$

## 5. Certificate and scope

Using $w\le23-k$ in (3) and adding (2), the maximum over all allowed
$r,k,f$ of
$$
 \left\lfloor k\binom{141}s\Big/\binom{s+3}3\right\rfloor+
 \left\lfloor\binom{162-k}r\Big/J_f\right\rfloor
$$
is **134898841801341036202578605942041306932** at $(r,k,f)=(69,8,6)$,
where $J_f=5553363$. This is strictly below $B$, contradicting the
hypothesis and proving the theorem. The maximum prices a hypothetical
case of the argument. It makes no assertion of realizability.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/FiveSiteOmissions.lean)
checks the support charge, all the numerical comparisons and the
161-site implication from the two population inequalities. The
geometric and combinatorial derivations of those inequalities are
written. The [integer replay](../../../scripts/probes/probe_five_site_omissions.py)
checks 1,971 comparisons across 56 pairs $(r,k)$, 65,519 ordered
partitions of supports, and both five-set estimates against the exact
counts on every one of the 60,229 spanning subsets of the sixteen
binary affine four-space points in homogeneous coordinates.
