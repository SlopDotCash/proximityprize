# What must move when a product is fixed?

## The test

The [rational-centre proof](list-reciprocal-matching.md) asks what
happens when a message loses two of its 33 agreements. There is a
particularly simple answer for the known Laurent construction. The
two replacements have the same product as the two losses. Could a
large list be made of small pieces of that construction, perhaps
with different Laurent functions on every piece?

The following obstruction applies to **arbitrary scalar data** in
the [palette problem](list-structure.md#5-the-remaining-mathematical-question).
It counts actual exchanges, so a replacement must give another
message in the list, including its prediction at the query site.

Use the BLS scalar field, any 254 labels $S$ in $\mu_{256}$, and
a missing label $b$. Set $B=\lfloor p/2^{128}\rfloor$. Take distinct
degree-at-most-31 polynomials agreeing with a given word $w$ on at
least 33 labels of $S$, whose values at $b$ belong to one set of
size at most $2^{22}$. Choose any 33 agreements $T$ per message.
Form the multigraph on $S\setminus T$ with edge $E$ labelled by
$Q\subset T$ if $T-Q+E$ is another chosen selector, where $E,Q$
are pairs. Keep only edges with **nonantipodal $Q$ and different
products for $Q$ and $E$**. Call them ordinary exchanges here.

**Theorem.** If the population $M$ is at least $B$, these multigraphs
have **more than 809 edges on average**. On average there are more
than 57 linearly independent cycles of length at most six in their
binary cycle spaces, allowing parallel-edge cycles. Each such cycle
gives an exact identity of integer chord paths. Section 5 sharpens
the mean to **more than 2172 ordinary exchanges**, with more than
1086 distinct ordinary edges. Section 6 compares the values that
different exchanges force at the same sites.

In particular, even assembling many local families whose exchanges
all preserve the product cannot suffice. The result leaves open the
existence of graphs with all the required identities. It is a written
necessary condition for a scalar problem, not a production pin.
The [replay](../../../scripts/probes/probe_list_exchange_cycles.py)
checks the constants, ranks and generating functions. The
[BLS chord certificate](list-bls-chords.md) is an additional input.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListExchangeCycles.lean)
addresses the final weighted counting inequalities.

## 1. Why the product multiplicity matters

Put $L_T(Y)=\prod_{x\in T}(Y-x)$. For each message $f$ define
$$
 U(x)=x(w(x)-f(x))/L_T(x),\qquad x\in S\setminus T.
$$
Let $\ell_i$ be the sizes of its nonzero level sets, in decreasing
order. Write $N_T=\sum_i\binom{\ell_i}2$. Extra agreements simply
have value zero. Put $t_a=\#\{Q\subset T:\prod Q=a,\ |Q|=2\}$ and
let $m_Q$ be the number of selectors extending $T\setminus Q$,
including $T$ itself.

For an exchange with $E=\{x,y\}$, interpolation on the common
31 sites gives
$$
 Q(x)U(x)/x=Q(y)U(y)/y\ne0,
$$
where $Q$ denotes its monic locator. Thus $U(x)=U(y)$ exactly when
$xy=\prod Q$. There may be many old pairs with this product. If
each of them is weighted by $1/t_{xy}$, their total contribution
for this $E$ is at most one.

Write $\mathbb E$ for the uniform average over messages. The three
estimates we need are
$$
 \mathbb E\sum_a\sqrt{t_a}>301.9,\qquad
 \mathbb E\,\#\{\text{antipodal pairs in }T\}<6.3,\qquad
 \mathbb E N_T<1040. \tag{1}
$$

Sum only over nonantipodal $Q$ in the next display. By the
[reciprocal charge](list-reciprocal-matching.md#1-what-does-an-exchange-cost)
and Cauchy–Schwarz, if $D_T$ counts ordinary exchanges,
$$
 \begin{aligned}
 295.6^2
 &<\left(\mathbb E\sum_Q t_{\prod Q}^{-1/2}\right)^2\\
 &\le \left(\mathbb E\sum_Q 1/m_Q\right)
       \left(\mathbb E\sum_Q m_Q/t_{\prod Q}\right)\\
 &\le \frac{\binom{254}{31}}B(256+\mathbb E N_T+\mathbb E D_T).
 \end{aligned}
$$
The 256 pays for $T$ itself, once per product. The first strict
inequality drops at most a unit per antipodal pair. Since the
binomial ratio is below 41.504, this proves $\mathbb E D_T>809$.

## 2. A second moment on the 32-subsets

All $33M$ marked 32-subsets are different, since a message is
determined by 32 values. Under uniform sampling of a 32-subset of
the full 256-grid this event has reciprocal probability at most
$q=\binom{256}{32}/(33B)$. A statistic of mean $\mu$ and variance
$\sigma^2$ therefore has conditional mean at most
$\mu+\sqrt{(q-1)\sigma^2}$ by Cauchy–Schwarz with the centered
indicator. For counts of patterns on $j$ sites, multiply by
$33/(33-j)$ to pass back to the mean in $T$.

Take $p_j=\binom{32}j/\binom{256}j$. For antipodal pairs the first
two raw moments are $128p_2$ and $128p_2+128\cdot127p_4$, proving
the second bound in (1).

Next count unordered pairs of distinct pairs of the same product.
They are disjoint. Regard each as a marked four-set. The full grid
contains $n=128(\binom{127}2+\binom{128}2)$ marks. To compute
the second moment let $v_i$ count ordered pairs of marks whose
supports intersect in exactly $i$ sites. The numbers
$u_j=\sum_i\binom ij v_i$ are sums of squared degrees of $j$-sets.

* $u_0=n^2$ and $u_1=256(4n/256)^2$ by transitivity.
* For two sites with exponent difference $d\ne0$, the same-pair
  count is $126+(d\bmod2)$. In different pairs, choosing the partner
  of the first site determines the partner of the second. Three
  choices are forbidden, or two if $d=128$. Thus
  $u_2=128\sum_{d=1}^{255}(126+(d\bmod2)+253+[d=128])^2$.
* A triple admits three completions, except for the $256\cdot127$
  triples with a midpoint, which admit two. There is at most one
  midpoint because 3 is invertible modulo 256.
* A support with two markings consists of two antipodal pairs,
  by subtracting the product equations in the exponent group.
  Such a support has exactly two markings. Hence
  $u_4=n+2\binom{128}2$.

Triangular inversion gives the second moment $\sum_i v_i p_{8-i}$
and the first is $np_4$. The conditional estimate bounds the mean
number of marks in $T$ by 543.1. Thus
$\mathbb E\sum_a t_a^2<528+2\cdot543.1$. Interpolating the moments
of orders $1/2,1,2$ gives
$$
 528^3\le(\mathbb E\sum_a\sqrt{t_a})^2\,\mathbb E\sum_a t_a^2.
$$
This proves the first inequality of (1).

## 3. A level determines a reference

Every nonzero level of size $\ell$ and value $c$ gives a Laurent
function $V=f+cL_T/Y$ with agreement set $S_V$ of size $m=33+\ell$.
It agrees exactly on $T$ and this level. Distinct references share
at most 33 agreements, since multiplication by $Y$ gives degree at
most 33. In particular every 34-set belongs to at most one reference.
For a fixed reference its leading and pole coefficients determine
$c$ and $\prod T$. A selector determines the message, so counting
selectors through references counts message-level incidences.

We need to limit one very large level and also many levels of
intermediate size. The first calculation uses the palette at $b$.
The second tests one level against another, using sites where the
first reference fails. Both use the integer path matrix $P$ in the
[chord proof](list-bls-chords.md). Its columns on nonidentity labels
are equal on inverse pairs. Write $C$ for their reduction modulo two.

### One large level

For fixed $V$ each value of $f(b)$ prescribes $L_T(b)\ne0$. After
rotating $b$ to 1 the chord certificate fixes the path vector of
$T$. In particular the indicator of $T$ belongs to one coset of
the kernel of $C$ restricted to $S_V$. Append a row of ones for
the cardinality parity. Let $A_i(S_V)$ be the number of kernel
vectors of weight $i$ and $F(z)=\sum A_i(S_V)z^i$.

For $0<z\le1$ a coset has weighted sum at most $F(z)$ by character
orthogonality. In fact the kernel sum is the average over the dual
code of $(1+z)^{m-j}(1-z)^j$ for dual weights $j$. A coset just
inserts signs. Logarithmic differentiation term by term gives
$zF'(z)\le mzF(z)/(1+z)$, with the endpoint by continuity.
Only even weights occur. For $53\le m\le91$ take
$z=\min(1,33/(m-33))$. Then
$$
 (36-mz/(1+z)) F(z)
 \le\sum_{i=0,2,\ldots,34}(36-i) A_i(S_V)z^i.
$$
This controls even dependencies longer than a determining 34-set.
The number of selectors is at most $2^{22}z^{-33} F(z)$.

For all 255 nonquery labels, the kernel counts $A_i$ for even $i$
are the coefficients of $(1+t)a$ obtained by starting with
$(a,d)=(1,0)$ and iterating seven times
$$
 (a,d)\gets((1+t^2)a^2+2td^2,\ (1+t^2)d^2+2ta^2).
$$
Indeed $a,d$ count path targets constant zero or one in a subtree.
The parent pair contributes even parity with polynomial $1+t^2$,
odd parity with $2t$. The singleton at exponent 128 has zero
binary column. Counting extensions of dependencies to 34-sets gives
$$
 \sum_V A_i(S_V)\binom{m_V-i}{34-i}\le A_i\binom{255-i}{34-i}.
$$

Define $g(l)=\max(0,(l(l-8)-19\cdot11)/2)$. In the bound for a
reference multiply by $g(m-33)$ and maximize the coefficient of
each $A_i(S_V)\binom{m-i}{34-i}$ separately over $53\le m\le91$.
For $m\ge92$, counting pairs of references meeting at a site
gives at most $\lfloor254(92-33)/(92^2-254\cdot33)\rfloor=182$
references. Indeed one can trim each agreement set to 92 sites and
compare the second moment of the site degrees with the intersection
cap 33. Each costs at most $2^{22}C'_{33}$ selectors by the
[two-level chord bound](list-bls-chords.md#a-larger-miss-allowance-at-eighth-rate).
Use $g(l)\le\binom{221}2$ on this tail. The exact replay gives
$$
 \mathbb E\sum_i g(\ell_i)<31. \tag{2}
$$

### One level tested against another

Fix a reference $V$ from level $i$. A pair $x,y$ in a different
level lies off $S_V$ and satisfies
$$
 \frac{L_T(x)}{L_T(y)}
 =\frac{x(w(x)-V(x))}{y(w(y)-V(y))}.
$$
In particular the ratio is fixed. Write $x=\zeta^u,y=\zeta^v$ for
a generator $\zeta$ of the grid. Give exponent $r$ the binary column
$C(r-u)+C(r-v)$. For two selectors satisfying the same ratio and
differing by at most 17 replacements, their sums of these columns
are equal. Indeed divide through by the endpoint powers, square and
use the inverse-pair chord identity. The phases cancel because each
selector occurs once at each endpoint on opposite sides. The signed
difference in chord occupancies has absolute sum at most $4\cdot17$
and maximum absolute coordinate at most four. Its squared norm is
at most 272, so the path certificate gives equality even before
reduction modulo two.

For a 34-set $J\subset S_V$, write $K(J)$ for the size of the
binary kernel on $J$ with these columns. Put $j=\min(\ell_i,17)$.
Fixing the selector outside $J$ and requiring exactly $j$ omissions
in $J$ leaves at most $K(J)$ choices. Count these markings in both
orders. Every selector has $\binom{33}{34-j}\binom{\ell_i}j$ markings,
and for each $J$ there are $\binom{m-34}{j-1}$ possible outside
parts. Hence the number of selectors satisfying the ratio is at most
$$
 \frac{\binom m{33}}{\binom{34}j}
       \operatorname{avg}_{J\subset S_V,\ |J|=34}K(J).
$$
Multiplication by $h(\ell_i)=\ell_i\binom{34}j/34$ cancels the
normalization entirely. The result is bounded by $\sum_J K(J)$.

It remains to average over $J$ in the 254 labels other than the two
anchors. Retain anchor pairs whose exponent difference is not divisible
by 64. Rotation and odd powering reduce the pair to $0,d$ for
$d=1,2,4,8,16,32$. These permutations preserve binary dependencies
because odd powering permutes inverse pairs compatibly with squaring,
and hence permutes leaf coordinates. There are $16384/d$ anchor
pairs of each type.

The involution $r\mapsto d-r$ duplicates columns. Take one representative
of each nonfixed orbit. The replay extracts two disjoint linearly
independent sets of representatives by binary elimination, then uses
both copies of each set. The choices of order only help find the sets.
The pivot tests verify independence.

| $d$ | Total representatives used | Bound on mean $K$ |
|---:|---:|---:|
| 1 | 126 | 223 |
| 2 | 122 | 437 |
| 4 | 121 | 517 |
| 8 | 121 | 517 |
| 16 | 120 | 612 |
| 32 | 112 | 2353 |

To verify the last column, write $q$ for twice the middle entry.
The binary kernel weight enumerator on the full 254 columns is
bounded at $z=1057/10000$ by
$$
 (1+6z^2+z^4)^{q/4}(1+z)^{254-q}.
$$
Indeed average the product of factors $1+z(-1)^{\langle a,C_r\rangle}$
over the binary dual variable $a$, using the two-anchor columns
$C_r$. Bound unused factors by $1+z$ and use four-factor Hölder.
Within each independent set the signs are independent and uniform,
so each fourth moment is $1+6z^2+z^4$. Multiply the result by
$\max_{0\le i\le34}\binom{34}i/(\binom{254}i z^i)$ to bound mean
$K$, since each kernel support of size $i$ lies inside a random
34-set with probability $\binom{34}i/\binom{254}i$.

A level of size $l$ contains at least
$e(l)=\binom l2-6\lfloor l/4\rfloor-\binom{l\bmod4}2$
retained pairs by filling the residue classes modulo 64 to capacity.
Summing over anchor pairs and using uniqueness of a reference through
a 34-set yields
$$
 \mathbb E\sum_i h(\ell_i)\sum_{j\ne i}e(\ell_j)
 \le K_* = 12\,241\,408\binom{254}{34}/B. \tag{3}
$$

### Why a collection of medium levels costs more

Sort the sizes with zero padding. For $i\ge2$ we have
$\ell_i\le221/i$. Both $h$ and $e$ are nondecreasing. The two
orders of comparison with the $i-1$ earlier levels therefore spend
at least $2(i-1)h(\ell_i)e(\ell_i)$ in (3).

Split $\binom l2=7l/2+l(l-8)/2$. Charge the first part to the
221 exterior sites and use (2) for the largest level. Subtract
$60/K_*$ times the preceding lower bound for each later level
and pay back at most 60 on average. Precisely,
$$
 \mathbb E N_T \le
 \frac{221\cdot7+19\cdot11}2+31+60+
 \sum_{i=2}^{221}\max_{0\le l\le\lfloor221/i\rfloor}
 \left(\frac{l(l-8)}2-\frac{120(i-1)h(l)e(l)}{K_*}\right)<1040.
$$
This completes (1).

## 4. What the ordinary exchanges force

Repeatedly remove one edge from a cycle of length at most six,
including a parallel pair as a cycle of length two. The chosen cycles
are independent over $\mathbb F_2$, since each has an edge absent
from all later cycles. The remaining graph is simple and has fewer
than 752 edges.

For the last assertion, a graph with at least 752 edges on at most
221 vertices has average degree $d\ge6.8$. Deleting vertices of
degree at most one preserves that lower bound. In the remaining
graph of minimum degree two, an oriented middle edge $uv$ extends to
$(d_u-1)(d_v-1)$ nonbacktracking walks of length three. The geometric
mean of these quantities is at least $(d-1)^2$ for the new average
degree $d$. This follows from convexity of $x\log(x-1)$ on $x\ge2$
and the degree-biased distribution of each endpoint. In girth above
six there is at most one such walk for each ordered pair of distinct
endpoints, giving $d(d-1)^2\le220$, impossible. The mean number of
removed edges thus exceeds $809-752=57$.

Finally orient a cycle. Its edge $x\to y$ with label $Q$ records
the two inverse-pair chord indices of $Q$ viewed from $x$, minus
the two viewed from $y$, as an integer vector. The exchange equations
telescope around the cycle. The powers of the endpoints cancel,
and the squared identity gives a path vector in the chord lattice.
Each edge has squared norm at most eight, and at most six unless
$y=-x$, since two coincident indices at both ends would require
$\prod Q=x^2=y^2$. For a simple six-cycle at most three edges can
be antipodal. Cauchy bounds the squared norm of the sum by
$6(3\cdot8+3\cdot6)=252$. Shorter cycles cost at most $5^2\cdot8$.
The certificate forces the path sum to vanish in every case.

Cycle independence refers to the edge space. The resulting chord
identities might repeat or be tautological. Excluding that possibility
in the required volume, or exploiting the joint constraints from
different messages, is a separate step.

Run the finite checks with the following command.

~~~sh
python3 scripts/probes/probe_list_exchange_cycles.py
~~~

## 5. Keeping the full distribution of product counts

A stronger version gives **more than 2172 ordinary labelled exchanges
and more than 1086 distinct ordinary edges on average**. This leaves
more than 334 independent short cycles even after merging parallel
ordinary edges. Counting all distinct gained pairs from nonantipodal
deletions, including product exchanges, gives **more than 2123**.
These improvements are written deductions with exact numerical checks.
The Lean file covers the simpler estimate of Section 1.

To see where the saving comes from, distinguish a product that
occurs once from one that occurs three times. Both have a limited
supply of equal-level pairs. Putting all the weight on the first
can make *ordinary* exchanges look three times as useful as they
really are. Cap the weight and choose a separate lower bound on
credit for each multiplicity.

Set $\beta=7/20$, $\lambda=34/5$ and
$$
 w_t=\min(\beta,1/t),\qquad
 h_t=\min_{1\le j\le111}\{\lambda^2/j+(j-1)w_t\}.
$$
Here $j=m_Q$ is at most 111 since the extensions of a core are
disjoint pairs among 223 sites. Write $H(T)=\sum_{a:t_a>0}t_a h_{t_a}$.
Define $g_0=0$ and
$$
 g_t=(33t h_t-2t g_{t-1})/(33-2t)\quad(1\le t\le16).
$$
Removing one uniform site destroys exactly one pair of product $a$
with probability $2t_a/33$. Thus $H(T)$ is the uniform mean of
$G(J)=\sum_a g_{t_J(a)}$ on the 32-subsets of $T$.

Here is a small way to compute the first two moments of $G$ over
the full grid without visiting its 32-subsets. Work with additive
exponents. The pairs of sum $a$ are the matching of the involution
$r\mapsto a-r$, ignoring fixed points. For distinct $a,b$ the two
matchings form alternating paths and cycles. Read each component in
order, recording how many sites have been taken and how many edges
of each colour have both endpoints taken. Retain the occupancy of
the last site, and on a cycle the first site as well. At each step
either skip the next site or take it, charging the edge just passed
if both endpoints are taken. On a cycle charge the closing edge
once. Discard states of size above 32 and extract those of size 32
at the end.

Odd multiplication and translation reduce $(a,b)$ to
$(a',a'+d)$ with $a'=0,1$ and $d=1,2,4,\ldots,128$. Indeed odd
multiplication can normalize the difference, and translation changes
the first sum by an arbitrary even amount. Each representative has
$128(128/d)$ ordered preimages. Summing the joint tables gives
the off-diagonal contributions. Divide the first marginal by 255
to recover single counts, and insert the diagonal. The
[check](../../../scripts/probes/probe_list_exchange_cycles.py)
verifies the total, symmetry and moment bounds
$$
 \mu_G>3837.504,\quad \sigma_G^2<691.235,\quad
 \sqrt{(q-1)\sigma_G^2}<85.007.
$$
The same disjoint-shadow argument as in Section 2, with the lower
sign, gives $\mathbb E H>3837.504-85.007$.

For $a$ antipodal pairs in $T$, $a\le4+\binom a4/5$. Each choice of
four pairs belongs to 25 marked shadows of that selector, so
$$
 \mathbb E a\le4+\frac{\binom{127}4\binom{246}{24}}{5\cdot25B}<4.655.
$$
Here the available sites are the 254 data labels. The 256-site
population was used only to make the moment computation symmetric.

Let $P_T$ count distinct product gains from nonantipodal deletions.
Summing the price inequality defining $h_t$ gives
$$
 \beta\mathbb E D_T+\mathbb E P_T
 >3837.504-85.007-4.655h_1-\lambda^2(41.504)>1797.32 .
$$
Indeed an ordinary exchange costs at most $\beta$ and each product
gain at most one across all its colours. We used $h_t\le h_1$.
Section 3's replay gives the slightly tighter $\mathbb E N_T<1037$,
and $P_T\le N_T$. This proves the labelled bound. Each ordinary
gain has at most two nonantipodal colours by the
[pair calculation](list-reciprocal-matching.md#3-read-1-backwards).
For the total number $S_T$ of distinct gained pairs, therefore,
$$
 \mathbb E S_T\ \ge\ \mathbb E(P_T+D_T/2)
 > 1037+(1797.32-1037)/(2\beta)>2123.
$$
The expression is minimized at the upper endpoint for the average
product count since $2\beta<1$.

## 6. When two messages see the same exterior pair

A consequence of the stronger estimate is that the exterior graphs
of different messages must interact. Fix a gained pair $F=\{x,y\}$
of $T$. For a pair $A\subset T$ put $I=T\setminus A$, choose one
interpolant $g_I$ of degree at most 31 through $I$, and put
$z=(w-g_I)/L_I$ off $I$. Count the choice if $z(x)\ne z(y)$.

Equality would put $A$ in the very bucket of $F$ for this message.
An ordinary $F$ therefore has at least 526 counted choices, a
product $F$ at least 512. Each cell $(I,F)$ occupied only once costs
at most one choice. There are at most $\binom{254}{31}\binom{223}2$
cells. If $r_F$ counts choices for which the cell also contains
another message, then
$$
 \mathbb E\sum_F r_F\ge526\,\mathbb E S_T-14\cdot1037-
 \binom{254}{31}\binom{223}2/B >74844 .
$$

Choose one such other message in each counted nonsingleton cell.
Write $T'=I\cup P$. For fixed $T,F,P$, possible $A$ form a matching
on $T$ by the disjoint 32-shadow. Hence $P$ occurs at most 16
times. Unordered pairs of choices with distinct $P$ number at
least $\sum_F(r_F^2-16r_F)/2$. Use $r^2\ge70r-1225$ and the
preceding bound before inserting $\mathbb E S_T>2123$. The
coefficient of $\mathbb E S_T$ is positive, giving more than
**720,000 comparisons per message on average**.

Here is what is compared. Write $f=g_I+cL_I$ and
$f'=g_I+c'L_I$ for the two messages. Let $Q,D$ be colours
of the shared gain $F$ at the two messages, respectively. Put
$$
 a=\frac{Q(y)A(x)}{Q(x)A(y)},\qquad
 b'=\frac{D(y)P(x)}{D(x)P(y)} .
$$
Then $z(x)-c=a(z(y)-c)$ and
$z(x)-c'=b'(z(y)-c')$. Since $c\ne c'$ and $z(x)\ne z(y)$,
the two ratios are different and neither is 1. For either $t\in P$,
$z(t)=c'$, giving
$$
 \frac{U(x)}{U(t)}
 =\frac{xA(t)}{tA(x)}\frac{a(1-b')}{a-b'} .
$$
Thus distinct choices determine relative values at their partner
sites via the same $U(x)$. This couples levels even across different
components of the original graph. The comparison count includes
repeated algebraic identities. The additive differences in the
formula also prevent simply applying the multiplicative chord
certificate. A proof of incompatibility at the required scale is
still missing.
