# The cost of keeping locators apart

## Two ranks of the same family

Use the notation of the [physical relation test](list-relation-degrees.md).
For a family of $m\ge2$ chosen $t$-sets realizable by distinct
messages of degree below $k$, put $d=t-k>0$, $D=d+1$. There are
two natural ranks. Let $r$ be the dimension over $K$ of the span
of the complementary locators $P_i$. Let $q$ be the rank over
$K(X)$ of the columns of the matrix $C$ in Section 5 of that note.
All the columns are nonzero and no two are proportional.

The positive relation degrees, in increasing order in each group,
are
$$
 1\le s_1\le\cdots\le s_e\le d<\ell_1\le\cdots\le\ell_{q-1}.
$$
Here $e=r-q$, since the other $m-r$ degrees are zero. Write
$S_i=\sum_{j=1}^i s_j$, $L_i=\sum_{j=1}^i\ell_j$, with empty sums
zero, and $A=S_e$. Put $g(x)=1+t/x$. Then
$$
 \boxed{m\le
 \prod_{j=2}^{q-1}g(L_j+A)\prod_{i=0}^e g(\ell_1+S_i).} \tag{1}
$$

Why use both ranks? Missing one chosen site always eliminates
one degree of freedom over the constant field. Over the rational
function field an entire basis might miss that site. This is
possible only because some short relations need nonconstant
coefficients. The amount those relations save in degree controls
the possible gain in list size.

Here are necessary conditions on an overflow at the indicated
levels for the prize primes. We use the minimum budget
$B=154095187621958656428822154526901524485$ and $n=2^{30}$.

| Rate | $t$ | $r$ at least | $e$ at least | $e-A/d$ strictly greater than | $A$ at least |
|---:|---:|---:|---:|---:|---:|
| $1/2$ | 549453858 | 25 | 9 | 8.16 | 18 |
| $1/4$ | 278921216 | 28 | 10 | 9.53 | 30 |
| $1/8$ | 142606336 | 32 | 14 | 13.86 | 96 |
| $1/16$ | 71303168 | 32 | 10 | 9.58 | 57 |

For instance at eighth rate, 14 positive short relations are
insufficient unless their degrees sum to less than $0.14d$.
Relations of degree exactly $d$ contribute nothing to the weighted
sum $e-A/d=\sum_{j=1}^e (1-s_j/d)$. In contrast the last column
excludes families whose short relations have very small total
degree, even if there are many of them.

## 1. What a restriction costs

Fix a nonempty subfamily $J$ of rational rank $b$ and constant
rank $b+i$. Use the original $C$ to measure $b$, even on the
smaller family. Its union has size $u_J$. We claim
$$
 u_J-t\ge L_{b-1}+S_i . \tag{2}
$$
Divide the restricted locators by their common gcd, the vanisher
of the sites outside the smaller union. The polynomial relations
are unchanged and extend by zero to relations of the original
family. In a reduced basis for the smaller family the degrees
sum to $u_J-t$ and precisely $b+i-1$ rows have positive degree.

Map its rational space of relations to the quotient of the global
relation space by the short rows. The image has dimension $b-1$.
Indeed the domain has dimension $|J|-1$ and the kernel is the
space of rational dependencies of the columns of $C$ in $J$, of
dimension $|J|-b$. Choose $b-1$ reduced basis rows with independent
images. In increasing order their degrees are at least
$\ell_1,\ldots,\ell_{b-1}$. By the degree property a relation
of degree $a$ uses only rows of degree at most $a$, even after
extension by zero. The remaining $i$ positive rows are independent
modulo the global constant relations and their rational span.
Indeed all constant relations supported on $J$ are in the span of
its degree-zero rows, and intersecting a constant space with a
coordinate subspace commutes with extension of scalars. Their
degrees in increasing order are therefore at least $s_1,\ldots,s_i$.
Summation proves (2).

Suppose $|J|>1$, so $b\ge2$. Among the occupied sites choose one
missed by at least the mean number of members and retain all
members missing it. This keeps at least a fraction
$(u_J-t)/u_J$ of the population, so the cost is at most
$g(L_{b-1}+S_i)$. The constant rank strictly decreases, since
evaluation at the chosen site kills the survivors and was nonzero
on some member. The rational rank cannot increase. Neither can
$i$. To see the latter, constant relations on $P$ are precisely
constant relations on the columns of $C$, by the short-row
annihilator and $P=LC$ in the column notation. Upon adding back
one column the rational rank can grow only when the constant rank
grows too.

Follow this procedure to a singleton, whose ranks are both one.
Decompose a simultaneous drop into unit steps, retaining rational
rank at least two until the last step. This only inserts extra
factors greater than one. In the resulting path, decreasing $b$
before $i$ gives the larger product whenever the two steps can
be exchanged. Removing an active degree decreases the intermediate
denominator more than removing a short one. The largest product
therefore drops to rank two first, then drops $i$ to zero, then
takes the final step. This proves (1).

## 2. A sharp case and the weighted bound

In particular, with $B_b=\prod_{j=1}^{b-1}g(jD)$,
$$
 m\le g(D)^e B_q\le g(D)^{r-1}. \tag{3}
$$
At $e=0$, equality is possible. Take all unions of $s$ among
$s+q-1$ disjoint size-$D$ fibres of $X^D$ over a field with such
fibres. Put $t=sD$ and $k=t-D+1$. In the variable $Y=X^D$ the
complementary locators have degree $q-1$. They span this full
space by taking the products omitting one of $q$ fixed labels.
These are independent by evaluation. After constant changes of
basis the nonzero part of the locator vector is
$(1,X^D,\ldots,X^{(q-1)D})$. Its adjacent relations have degrees
$D$ with independent leading vectors and generate the relations
by successively eliminating the last entry. The degree-zero
relations suffice to express the other locators in this basis.
Any two distinct monic locators are nonproportional, so the pair
test passes. Over a sufficiently large field simultaneous
separation follows. The size is exactly
$\binom{s+q-1}{s}=B_q$.

For a stronger estimate let $a=\lfloor A/d\rfloor$,
$\theta=A/d-a$, and $G_j=\prod_{i=1}^{j-1}g(id)$. Replace each
active degree in (1) by $d$ and each short prefix by its lower
bound $\max(0,A-(e-i)d)$. At $A=ad$ this gives
$g(d)^{e-a}G_{q+a}$. Between adjacent multiples of $d$ every
argument of $g$ in this relaxed estimate is affine in $A$.
The function $\log g$ is convex, since its derivative is
$-t/(x(x+t))$. Interpolating between the two endpoints gives
$$
 m\le g(d)^{e-A/d}G_{q+a}^{1-\theta}G_{q+a+1}^{\theta}
 \le g(d)^{e-A/d}G_{1+\lceil(n-t)/d\rceil}. \tag{4}
$$
If $a=e$ only the integer endpoint is needed. The last inequality
uses $A+(q-1)d\le n-t$, with no rounding loss in the integral
case. The weighted column of the table follows on raising (4)
to the hundredth power and comparing integers.

## 3. Counting simultaneous misses

Here is a different way to use $A$. In any subfamily $J$ of
rational rank $b$, each basis of $b$ members misses at most $A$
sites of the union of $J$. Choose a nonzero $b$-row minor of
these columns. At a missed site all basis columns are killed by
$L(x)$, yet some other column in $J$ is not. If the chosen minor
were nonzero there, those columns would span the entire specialized
family, since specialization cannot raise its rank. Thus the minor
vanishes. Its degree is at most $A$.

Put
$$
 F_b=(t+(b-1)D)\left(\frac{(b-1)D}{t+(b-1)D}\right)^b.
$$
If $A<F_j$ for $2\le j\le b$, every subfamily of rank $b$ has
size at most
$$
 M_b=B_b\prod_{j=2}^b(1-A/F_j)^{-1}. \tag{5}
$$
Prove this by induction from $M_1=1$. Put $L=M_{b-1}/B_{b-1}$,
and suppose $v=|J|>LB_b$. Select basis columns successively
and uniformly among those outside the current span. After $j$
choices, the span contains at most $LB_j$ of the $v$ columns
by induction, for $1\le j<b$.

It would be wrong to assume that the mean missing fraction
$\delta=1-t/u_J$ still describes the uncovered sites. For example,
take a disjoint pair and all ten pairs on five other sites.
Selecting the disjoint pair first leaves a missing fraction of
$3/5$ on the remaining sites for each remaining pair, below even
$(11\delta-1)/10$ with $\delta=5/7$.

Instead fix a site $x$ and write $z_x$ for the fraction of all
$v$ columns missing it. Given any history up to step $j$, with
$c$ columns in the current span, at least $(vz_x-c)_+$ eligible
columns miss it. Dividing by $v-c$ and using $c\le LB_j$ gives
the following lower bound on its survival probability through
all $b$ steps,
$$
 \Psi(z_x)=z_x\prod_{j=1}^{b-1}\frac{(vz_x-LB_j)_+}{v-LB_j}.
$$
The function on $[0,1]$ is convex as a product of nonnegative
nondecreasing convex functions. The expected number of common
misses is thus at least $u_J\Psi(\delta)$ by Jensen.

By (2), $\delta\ge(b-1)D/(t+(b-1)D)$, so
$\delta B_{j+1}\ge B_j$ for $1\le j<b$. Consequently
$$
 \frac{v\delta-LB_j}{v-LB_j}
 \ge\delta\frac{v-LB_{j+1}}{v-LB_j}.
$$
Telescope to obtain
$$
 A\ge u_J\Psi(\delta)
 \ge u_J\delta^b\frac{v-LB_b}{v-L}
 \ge F_b(1-LB_b/v).
$$
This proves (5).

Given a cutoff $c$, use the restriction procedure of Section 1
until the rational rank drops to $c$ or below, then apply (5).
Above $c$ each rank decrease costs at most its corresponding
factor in $B_q$. Steps preserving rank cost at most $g(cD)$,
and there are at most $e\le A$ such steps. Jumps over ranks
merely omit factors, all of which are at least one. This gives
$$
 m\le B_{1+\lfloor(n-t)/D\rfloor}g(cD)^A
       \prod_{j=2}^c(1-A/F_j)^{-1}.
$$
The last column in the table uses $c=9,15,44,36$ respectively
and monotonicity in $A$.

## 4. Checks and limitations

The [integer and fraction replay](../../../scripts/probes/probe_list_locator_rank.py)
checks all four rows, four equality examples over $\mathbb F_{257}$
and the nonuniformity example. The
[Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListLocatorRank.lean)
proves the supporting-line and averaging inequalities for products
of positive parts, the telescoping step, and the last incidence
inequality for [differential closure](list-moving-sites.md).
The polynomial rank arguments and the sampling induction are
written proofs.

Large numbers of very small positive degrees can still make (1)
enormous. The bounds use no arithmetic of the particular evaluation
grid. The [binary example](list-binary-hyperplanes.md) explains
why this matters even with exact relation degrees.
