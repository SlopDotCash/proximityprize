# Many paths with one residue

## The discovery

A congruence can be accidental. Can many paths between the same two
points all give different answers before reduction? There is a way to
ask this question without guessing which paths should lift. Give each
edge a vector recording the sizes of its multiplier at the complex
embeddings and at 2. Then the *differences* between paths are expensive
if they have the same finite-field answer and different complex answers.
There is also an upper bound on that expense. A two-step walk through
a vertex subtracts two vectors from one collection, so the sum of its
squared lengths is controlled by a variance.

This is a second use of the idea of different estimates at different
places discussed in [the December comparison](list-local-heights.md).
There we could afford to lift **every** short equality. Here we can
choose which equalities to lift by counting them all at once.

### Result

Use the [scalar palette problem](list-structure.md#5-the-remaining-mathematical-question)
on any 254 power labels, at any eligible prime. The common word is
arbitrary. Suppose there are at least
$B=154095187621958656428822154526901524485$ distinct messages.
Keep one 33-set $T$ of agreements per message. For each $T$:

1. Group the exterior sites with nonzero error by the value
   $U_T(x)=x(w(x)-f_T(x))/L_T(x)$, where $L_T(X)=\prod_{z\in T}(X-z)$.
   Each **distinct value** is one vertex.
2. If $T-Q+E$ is another marked set, with $Q=\{r,s\}$ and $E=\{x,y\}$
   pairs of different products, join the values at $x,y$. Keep the
   labels, parallel edges and all antipodal pairs.
3. Orient the edge from the value at $x$ to the value at $y$ and
   attach the complex multiplier
   $R_e=y(x-r)(x-s)/(x(y-r)(y-s))$, lifting sites to the 256th
   roots via one fixed generator. Reverse orientation takes the reciprocal.

**Theorem.** The mean over messages of the number of independent
cycles of length at most four with complex multiplier product
**exactly one** is greater than 67. The joint estimate in
[§7](#7-removing-the-explanation-that-defeated-the-local-test)
raises this to **more than 105**, with **more than 22** remaining
even after suppressing repeated antipodal exchanges. Independence is over the binary
edge space. Length two is allowed for parallel edges.

For comparison, the [two-anchor sample](list-ratio-samples.md)
gave over 291 independent cycles of length at most six before grouping
the sites, without a general lifting conclusion for those cycles.
Grouping can join the end of one physical edge to the beginning of
another at a different site. The present result requires actual
multiplicative consistency in characteristic zero even across these
joins. There is no claim that the resulting polynomial equations are
independent.

## 1. A separation estimate

Subtracting the two messages on $T\setminus Q$ gives a nonzero
multiple of $L_{T\setminus Q}$. Both new sites have nonzero error
against the old message and
$$
 U_T(y)/U_T(x)=R_e\bmod p .
$$
The ratio equals one precisely when $xy=rs$, by expanding the
quadratics. Thus the graph has no loops. Each $R_e$ is real under
every embedding by conjugation of roots on the unit circle. It is
a product of roots of unity and ratios of chords, so its numerator
and denominator have norms supported at 2.

Write $X(R)=(\log|\sigma R|)_\sigma$ on the 64 conjugate pairs of
embeddings. Set $\mu(R)=\mathbb E_\sigma X(R)$ and give a multiplier
the additive vector with squared norm
$$
 C(R)=\mathbb E_\sigma X(R)^2+4.9\mu(R)^2 .
$$
Explicitly the vector has coordinates $X(R)/8$ and
$\sqrt{4.9}\,\mu(R)$. Products add these vectors.

If two path multipliers $R,S$ have equal reduction but $R\ne S$,
then
$$
 C(R/S)>25. \tag{1}
$$
To prove this clear denominators and use the two primes over $p$
and the common power of the uniformizer at 2 as in the
[finite norm argument](list-local-heights.md#4-a-finite-replacement-for-the-limit-over-primes).
The two primes apply since the ratio is real. Dividing out the
denominators again gives
$$
 \log(p)/64+\min(\mu(R),\mu(S))\le
 \mathbb E_\sigma\log|\sigma(R-S)|.
$$
Put $X=X(R/S)$, $\mu=\mu(R/S)$. By the triangle inequality,
$$
 2.76 < \log(p)/64 \le
 \mathbb E_\sigma\log(2\cosh(X/2))+|\mu|/2 .
$$
The first expression inside the mean is at most $1.172+0.0539 X^2$.
As a function of $X^2$ it is concave, since $\tanh(t)/t$ decreases
on $t>0$ by differentiation. Take its tangent at $|X|=4.55$.
The [replay](../../../scripts/probes/probe_list_lifted_paths.py)
bounds the slope and intercept by the exponential series through
degree 30 and a geometric remainder. Finally
$|\mu|/2\le0.95/4+\mu^2/(4\cdot0.95)$. The resulting upper bound
is below 2.76 if $C(R/S)\le25$.

## 2. Counting paths before choosing a cycle

For a message with $v$ vertices and $D$ edges let
$$
 w_e=\sqrt{\max(0,1-4C(R_e)/25)},\quad W=\sum_e w_e,
 \qquad F(v)=13v/4+v(v-1)/52.
$$
Delete one edge from each successive cycle of length at most four
whose lifted product is one, until none remain. Call the number
deleted $k$. Each chosen cycle has an edge missing from all later
ones. We claim
$$
 W-D/52\le F(v)+k. \tag{2}
$$

In the surviving graph suppress edges with $w_e=0$. Two remaining
parallel edges would have squared vector distance less than 25 since
each vector has length less than $5/2$. By (1) their lifts would
agree, giving a forbidden cycle of length two. Thus we have a simple
graph, say with $D'$ edges and total weight $W'$.

Between each ordered pair of distinct vertices take the paths of
length one or two. All multipliers agree upon reduction, by the
endpoint labels. Different paths have different lifts, since otherwise
they give a forbidden triangle or quadrilateral. For $q$ paths with
vectors $z_i$, summing (1) over ordered pairs gives
$$
 25q(q-1)\le\sum_{i,j}\|z_i-z_j\|^2
 =2q\sum_i\|z_i\|^2-2\left\|\sum_i z_i\right\|^2 .
$$
Hence $q-1\le (2/25)\sum_i\|z_i\|^2$, also when $q=0$.

At vertex $j$ write $d_j$ for degree and $A_j=\sum_{e\ni j} C(R_e)$.
The paths of length two through it have vectors which are differences
of its outgoing vectors. The same variance identity bounds their
total squared length by $2d_j A_j$. The paths of length one cost
$\sum_j A_j$. There are $\sum_j d_j^2$ paths in all since the
one-step paths replace the immediate reversals. Summing the last
inequality over endpoints gives
$$
 \sum_j d_j(d_j-4A_j/25) \le v(v-1)+(2/25)\sum_j A_j
 \le v(v-1)+D'.
$$
Cauchy bounds the squared sum of incident weights at each vertex
by its term on the left. Apply $26t\le t^2+169$ to these weight
sums. They sum to $2W'$, so $52 W'\le v(v-1)+D'+169v$.
Each deleted edge costs at most one in $W$. This proves (2).

## 3. Why count in both directions?

An edge with small $w_e$ might be almost free in (2). Viewed from
the other message, the very same exchange generally has **another**
multiplier. The four logarithms of chord lengths are the same, but
their signs are grouped the other way. Denote the reverse-exchange
weight by $w_e^*$, distinct from reversing the orientation in one
graph. Put $\bar w_e=(w_e+w_e^*)/2$. Over all messages the sum of
these averages is the sum of the original weights.

For $Q$ a pair in $T$, write $t$ for the number of pairs in $T$
with its product. Put
$$
 \beta_t=\min(0.43,1/t),\qquad
 (b_1,b_2,b_3,b_4,b_{\ge5})=(0.44,0.44,0.18,0.013,0).
$$
For fixed $T,Q$, the other selectors through $I=T\setminus Q$
extend it by disjoint pairs, since 32 common sites determine the
message. We have the following finite estimate on **any** matching
of gained pairs of product different from that of $Q$:
$$
 \sum_E(\beta_t+1/48-\bar w_e)_+\le b_t. \tag{3}
$$
Here are details of the verification. Rotate $Q$ to include one and
apply an odd power to make the exponent of the other site one of
$1,2,4,\ldots,128$. This just permutes embeddings. For every possible
$E$ round $\bar w$ down, then assign a nonnegative number to each of
the 254 possible sites. The two endpoint numbers must sum to at least
the deficit in (3). The verifier checks the inequalities and that the
total of the numbers is at most $b_t$. Matchings spend each number at
most once. For $t\ge5$ the test at 5 suffices.

For clarity, let the exponents of $Q$ be $0,d$ and of $E$ be $r,s$.
The four log vectors in the calculation have indices
$r,r-d,s,s-d$. Use signs $(+,+,-,-)$ and $(+,-,+,-)$ respectively.
The root-of-unity factors have absolute value one. The log enclosure
from the [uniform anchor proof](list-uniform-anchor.md) rounds each
coordinate in units of $2^{-30}$ with error less than one unit.
Both the true and rounded signed sums have magnitude at most 16.
Their squares, including the squared means, have errors at most
$128\cdot2^{-30}$. The replay adds $760\cdot2^{-30}$ to the combined
cost and rounds each weight down to a millionth. Pairs with lower
bound at least $1/2$ have zero deficit.

Write $N_0=\sum_i\binom{\ell_i}2$ for all pairs within the levels
of sizes $\ell_i$. Let $m_I$ be the number of selectors extending
$I$. For a given $Q$ apply
$$
 h_t=\min_{1\le m\le111}
 \left\{7.2^2/m+(m-1)\beta_t\right\}-b_t
$$
at $m=m_I$, using (3) for changes of product. A fixed product-preserving
gain costs at most one over all deletions of that product, since
$t\beta_t\le1$. Every such gain lies in a level. Thus summing over
$Q$ and averaging over messages gives
$$
 \mathbb E\sum_{Q\subset T,\ |Q|=2} h_{t(Q)}
 \le 7.2^2\binom{254}{31}/B+
 \mathbb E(N_0+W-D/48).
$$
The term on the left is bounded below by the
[32-subset calculation](list-exchange-cycles.md#5-keeping-the-full-distribution-of-product-counts)
with the displayed $h_t$. Explicitly use $g_0=0$ and
$(33-2t)g_t=33t h_t-2t g_{t-1}$, then sum $g_t$ once per product
class on a uniform 32-set. Call the mean and variance $a,s^2$ over
the 256 sites. The marked shadows are disjoint and occupy fraction
at least $33B/\binom{256}{32}$. Conditioning costs at most
$s\sqrt{\binom{256}{32}/(33B)-1}$ by Cauchy. The recurrence recovers
the displayed left side because a uniform deletion destroys one of
$t$ pairs with probability $2t/33$. The replay evaluates the two
moments and gives
$$
 \mathbb E(N_0+W-D/48)>1888. \tag{4}
$$

## 4. Taking a smaller sample without losing the formula

We need a joint bound on $N_0$ and $v$. A few large levels cost
many pairs but use up sites that could have been separate vertices.
A size-sensitive version of the
[two-anchor sample](list-ratio-samples.md#4-comparing-the-levels-seen-by-one-message)
will retain this trade.

Fix two nonantipodal anchors $x,y$. A level of size $l$ and value
$\lambda$ gives a Laurent polynomial $V=f_T+\lambda L_T/Y$
agreeing with the data on $m=33+l$ sites. If $x,y$ lie in a
different level then both are outside the support of $V$, and
$$
 L_T(x)/L_T(y)=x(w(x)-V(x))/(y(w(y)-V(y))).
$$
As in the two-anchor proof write
$$
 h(l)=\frac l{34}\binom{34}{\min(l,17)},\quad
 C=14000\binom{254}2\binom{254}{34}/B.
$$
For a set $J$ of sites other than the anchors put
$$
 K(J)=\mathbb E_{\chi,\theta}\prod_{z\in J}
 |1+e^{i\theta}\chi((x-z)/(y-z))|.
$$
Here $\chi$ is a uniform multiplicative character and $\theta$ a
uniform independent angle. On a fixed support of $V$ the number
of eligible selectors times $h(l)$ is at most the sum of $K(J)$
over its 34-subsets. Indeed mark 34 sites with $\min(l,17)$ outside
the selector, prescribe the part of the selector off the marking,
then use character orthogonality to bound the number of choices
on the marking. The counting factors are given in the linked proof.

For $j<34$, average first over $j$-subsets of the marking. Each
omitted factor is at most two. Thus the sum for this support is
at most
$$
 2^{34-j}\frac{\binom m{34}}{\binom mj}
 \sum_{|I|=j,\ I\subset S_V}K(I).
$$
What if $I$ does not identify the formula? Put $n'=254-j$,
$u=33-j$, $a=m-j$. The residual supports of all the possible
formulas through $I$ intersect pairwise in at most $u$ sites,
since a difference times $Y$ has degree at most 33. For any $r>0$
their total charge, with individual charges
$$
 q_{j,r}(m)=\frac{(2ra-r^2-n'u)_+}{n'(a-u)},
$$
is at most one. In fact keep only positive numerators and weight
each residual support by $1/(a-u)$. Write $Z$ for total weight
and $A$ for the weighted sum of sizes. The squared site incidence
count gives $A^2\le n'(uZ^2+Z)$. Use $(A-rZ)^2\ge0$ and divide
by $Z$ if positive. This is the
[weighted intersection lemma](../../../ArkLib/Research/ProximityGap/Frontier/ListProductSamples.lean).

Over the full 254 sites other than the anchors the average of $K(I)$
is at most $14000^{j/34}$. Indeed the symmetric mean inequality first
bounds it by the $j$th moment of the mean single factor. The
[34th moment](list-ratio-samples.md#3-how-a-sixth-moment-controls-the-34th)
is at most 14000. Use Hölder. Since $2\cdot0.662\le14000^{1/34}$,
put
$$
 H_{j,r}(l)=h(l)\,q_{j,r}(m)
 \frac{\binom mj\binom{254}{34}}{\binom{254}j\binom m{34}}
 (0.662)^{34-j}.
$$
Multiplying the support estimate by the correction $H_{j,r}/h$,
summing first over formulas through each $I$, then over the anchors,
gives
$$
 \mathbb E\sum_i H_{j,r}(\ell_i)\sum_{a\ne i}
 \left(\binom{\ell_a}2-\lfloor\ell_a/2\rfloor\right)\le C.
 \tag{5}
$$
There is no claim that the possible formulas through a smaller sample
are unique. Their **weighted sum** is controlled.

## 5. Paying for the vertex count

Keep levels of size at most 33 and truncate their sizes to 25.
Replace each omitted level by one singleton and pad with singletons
to 221 sites. Denote the resulting sizes by $t_i$, their number by
$v'\ge v$, and put $N=\sum_i\binom{t_i}2$. For
$(j,r)=(32,18),(31,24),(30,28)$ the replay checks
$H_{j,r}(l)\ge H_{j,r}(25)$ on $26\le l\le33$.
Also $H_{j,r}(1)=0$. Thus (5) implies
$$
 \mathbb E\sum_i H_{j,r}(t_i)
 \left(N-110-\binom{t_i}2\right)_+\le C ,
$$
since at most 110 antipodal pairs occur inside the levels.

For the discarded pairs the [tail estimate](list-ratio-samples.md#5-the-cost-of-truncating-at-25)
applies with one change. In the charge $b_m$ there, subtract 300
only for $m\le66$ and charge all the pairs for larger sizes.
For $m\ge92$ the old bound already counts all pairs. This is
where the common palette enters, via the largest support estimate
at the missing site. The replay gives $\mathbb E(N_0-N)<66$.

Set $L=(31H_{32,18}+10H_{31,24}+8H_{30,28})/C$.
The remaining finite inequality is
$$
 N+F(v')-\sum_i L(t_i)
 \left(N-110-\binom{t_i}2\right)_+ < 1706. \tag{6}
$$
Here is an exact way to check it. Use a real mass $x_t$ of **sites**
in levels of size $t$. Fix $N$ so that the two constraints are
$\sum x_t=221$ and $\sum x_t(t-1)/2=N$. The last sum in (6) becomes
linear in $x_t$, and $v'=\sum x_t/t$. Thus the left side is convex
on this polytope. A maximum occurs with at most two positive masses,
since any three columns of the two constraints are dependent.
For sizes $i,j$ vary the first mass from 0 to 221 and give the rest
to the second. The objective is piecewise quadratic, with possible
breaks at $N=110+\binom t2$ for $t=i,j$. The replay tests both ends
and any interior quadratic maximum on each interval.

Averaging (6) and using (5) gives $\mathbb E(N+F(v))<1755$.
Together with (2) and (4) this proves
$$
 1888 < \mathbb E(N_0+W-D/48)
 \le \mathbb E(N+F(v))+\mathbb E(N_0-N)+\mathbb E k
 <1755+66+\mathbb E k.
$$
This proves the claim.

## Checks and limits

Run the [integer and rational replay](../../../scripts/probes/probe_list_lifted_paths.py)
from the repository root. Its inputs include the
[two-anchor inequalities](../../../scripts/probes/probe_list_ratio_samples.py)
and the [uniform anchor estimate](../../../scripts/probes/probe_list_uniform_anchor.py),
which have separate replays.

~~~sh
python3 -B scripts/probes/probe_list_lifted_paths.py
~~~

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListLiftedPaths.lean)
proves the final scalar separation inequality, the vector variance
and packing inequalities, the weighted degree step, the linear
bound on total weight and the final numerical implication.
The number field proof, graph construction, sampling reductions
and finite certificates are outside those Lean declarations.

An exact cycle can arise for purely geometric reasons. For example,
multiplying all four sites of an exchange by the same root of unity
keeps its multiplier unchanged. If the two physical endpoint pairs
belong to the same two levels, one gets an exact parallel cycle
without any new restriction on the values of those levels.
The problem is now to control simultaneous realizations by the
marked sets and the common prediction alphabet. The theorem is a
necessary condition for a scalar overflow. It leaves open both that
overflow and lists with no such scalar description.

## 6. A counterexample at one message

In fact, **81** independent exact cycles can coexist at a single
message with no level of size above two. The data need not come
from a rational formula even of pole degree 108. This refutes a
possible local inference from the theorem. The example has only
163 messages and makes no such assertion about their average.

Write $z$ for a primitive 256th root, $b=z^2$, and take as data
all sites except $b,-b$. Put $T=\mu_{32}\cup\{z\}$ and make the
zero polynomial agree precisely on $T$. At the remaining sites we
will prescribe $U(a)=a w(a)/L_T(a)$. Among these sites there are
110 intact antipodal pairs and a singleton. Choose 108 pairs and
divide them into 27 groups of four. Give both sites in each chosen
pair the same nonzero value, different across pairs. The five spare
sites will have different singleton values.

In a group write $\{\pm x\}$ for its first pair and $\{\pm y\}$
for a subsequent pair. Start with $U(\pm x)=1$. We will choose
a nonantipodal deletion $Q=\{r,s\}\subset\mu_{32}$ and set
$$
 A_Q(a)=(a-r)(a-s)/a,\qquad
 U(\pm y)=A_Q(x)/A_Q(y).
$$
Add the two messages
$$
 A_Q(x)L_{T\setminus Q},\qquad -A_Q(x)L_{T\setminus(-Q)} .
$$
On the exterior their required $U(a)$ values are respectively
$A_Q(x)/A_Q(a)$ and $A_Q(x)/A_Q(-a)$. Thus they gain $x,y$ and
$-x,-y$ respectively. We can arrange that these are all their
exterior agreements and that all 162 deletions are distinct.

Here is the choice argument. At two different sites $a,d$ outside
$\mu_{32}$, prescribing $A_Q(a)/A_Q(d)$ rules out at most 16
pairs for a single forbidden ratio. With $r$ fixed, the ratio
determines $s$ since $(a-s)/(d-s)$ is injective. Similarly a
prescribed product $rs$ forbids at most 16 pairs.

* Avoid $rs=-x^2,-y^2$ so that the new messages do not hit the
  other member of either of their pairs. Indeed $A_Q(a)=A_Q(d)$
  at distinct sites exactly when $ad=rs$.
* Avoid up to three earlier level values for $U(y)$.
* Avoid hits of earlier messages on $\pm y$. Each earlier leaf
  gives two forbidden values, since its two messages exchange
  roles under negation. This costs at most four ratio tests.
* Avoid hits of the new messages at the earlier leaves. Again
  there are at most four ratio tests.

There are $\binom{32}2-16=480$ available pairs before exclusions.
At most 160 are already used, including their negatives, and
$160+13\cdot16<480$. A pair and its negative are distinct by the
nonantipodal condition.

Scale the four level values and the six messages of this group by
one common nonzero scalar. Avoid old values and all unintended
agreements between groups in either direction. Each such exclusion
forbids one scalar, with fewer than $10^5$ exclusions in total.
At the end choose the five remaining singleton values avoiding
all previous values, zero and all possible extra hits.
The palette may consist of the evaluations of these 163 messages
at $b$. Each message has exactly 33 agreements. The two edges for
each leaf have the same complex multiplier by negating the four
sites. Their 81 parallel cycles have disjoint edge supports.

Finally suppose $w=A/D$ on the sites, with $D$ nonzero there,
$\deg D\le108$ and $\deg A\le139$. Since $L_T\mid A$, the
values $U$ come from a rational function with numerator
$X A/L_T$ of degree at most 107 and denominator of degree at most
108. Subtract its value at $-X$ and clear denominators. The result
has degree at most 215 and vanishes on 216 sites. It is zero. This
contradicts unequal singleton values at a remaining antipodal pair.

There is a larger finite example. At BLS the greedy choice succeeds
with **one group of 109 pairs** and three singleton sites. This
gives 108 independent exact cycles at zero, with 217 messages,
217 predictions and no rational model through pole degree 109
by the same root count at 218 sites. The greedy construction there
is certified by the explicit calculation, since the general 480-pair
argument was only for groups of four.

The [BLS construction](../../../scripts/probes/probe_list_antipodal_stars.py)
checks every agreement and every prediction in both examples.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListAntipodalStars.lean)
verifies the sign symmetry, the uniqueness of a partner, the
quadratic identity and the polynomial extension step.

## 7. Removing the explanation that defeated the local test

There is a strengthened result on the entire list. In each graph,
whenever two distinct exchanges have the form
$$
 (Q,E),\qquad (-Q,-E),
$$
**remove either one**. Do this for all such pairs, even when their
edges do not have the same endpoints in the graph of residual values.

**Theorem.** The original graphs have more than **105** independent
exact cycles of length at most four per message on average. Even
after the removals just specified, the mean exceeds **22**.

The reason the second conclusion is possible is that an exchange
cannot lose weight at both ends. Write $T'=T-Q+E$. Availability of
a second exchange at $T$ requires $-Q\subset T$ and $-E$ disjoint
from $T$. At $T'$ the reverse counterpart would require $-E\subset T'$
and $-Q$ disjoint from $T'$. Together these imply $-Q=Q$ and $-E=E$,
so there was no distinct second exchange. This argument allows one
of the two pairs to be fixed by negation.

### A joint estimate on the largest levels

First replace the 66 in §5 by **28**. In the
[tail calculation](list-ratio-samples.md#5-the-cost-of-truncating-at-25)
the fractions $p_m$ of 34-subsets covered by supports of exact size
$m$ were bounded separately. Instead, for the $q_{j,r}$ of §4,
put
$$
 D_{j,r}(m)=q_{j,r}(m)
 \frac{\binom mj\binom{254}{34}}{\binom{254}j\binom m{34}}.
$$
Summing the charge bound over all $j$-subsets gives
$\sum_m p_m D_{j,r}(m)\le1$. For $59\le m\le91$ the replay verifies
$$
 b_m\le \sum_{j,r} c_{j,r}D_{j,r}(m)/1000,\qquad b_m\le986
$$
for the charge $b_m=34(\binom{m-33}2-300[m\le66])/(m-33)$
and the following coefficients.

| $j$ | $r$ | $c_{j,r}$ |
|---:|---:|---:|
| 30 | 29 | 263 |
| 29 | 33 | 126 |
| 28 | 35 | 30 |
| 27 | 39 | 4 |
| 26 | 41 | 19 |
| 21 | 51 | 1 |

Consequently $\sum p_m b_m\le0.443$ and
$\sum p_m b_m^2\le986\cdot0.443$ in this range. Insert these in
the two moments of the tail calculation, with no change for larger
supports. This gives $\mathbb E(N_0-N)<28$, and the original
graph estimate now gives $1888-1755-28=105$.

### Charging a repeated exchange only once

Use $c=0.44$, $\beta=0.373$ and $\beta_t=\min(\beta,1/t)$.
For this part $D$ still counts all product-changing edges before
the removals. Let $\widetilde W$ be the sum of weights after them.
Because negation keeps the weight, this equals counting each member
of a repeated pair at half weight.

For a change of product let $x,y$ be the two lower bounds on its
weights from §3, in the present and reverse graphs. The lower bounds
can be used consistently in both graphs. Sign changes of the whole
log vector and permutation of embeddings do not change the rounded
quadratic cost. Write $h=c(x+y-1/24)$. In the absence of a repeated
pair allow each direction the amount $\min(\beta_t,h)$ with its
own multiplicity. The combined allowance is at most
$2c(x+y-1/26)$. Relative to the original $\beta_t$ the deficits
for any matching have sums at most
$$
 (b_1,b_2,b_3,b_4,b_{\ge5})=(0.322,0.322,0.238,0.071,0)
$$
by the same endpoint calculation as (3).

If the present end has the repeated pair, the joint allowance
must fit within $2c(x/2+y-1/26)$. Subtract, **only at this end**,
the additional deficit
$$
 g=\big(\min(\beta_t,h)+\min(\beta,h)-2c(x/2+y-1/26)\big)_+ .
$$
The reverse payment is at most $\min(\beta,h)$, so this works for
every reverse multiplicity. Summing the allowances over both ends
of every exchange now costs at most
$2c\sum_T(\widetilde W-D/52)$.
The product-preserving count is unchanged.

Here are the finite details bounding the loss from $g$. For a
deletion spacing normalized to $d=1,2,4,\ldots,128$ as in §3,
use the following nonnegative slope with the offsets ordered by $d$.
$$
 s=\max(0,\beta_t-\beta+o_d/1000),\quad
 (o_d)=(98,138,139,165,146,126,118,340).
$$
The gains need only be tested when no gained site is the negative
of a deleted site, since $-Q\subset T$. Assign nonnegative prices
to the gain sites covering $(g-s)_+$ on every tested pair. Let $a$
be their sum. For $m$ extensions including the original one, this
bounds the additional cost by $(m-1)s+a$. Put
$$
 J(u)=\min_{1\le m\le111}\{49/m+(m-1)u\}.
$$
The full loss in using $J(\beta_t)-b_t$ for this deletion is at
most $J(\beta_t)-J(\beta_t-s)+a$. The replay checks for all
multiplicities that this is at most 1.3 for $d=1$, 5.7 for
$d=128$, and 3.3 for every other $d$. No loss is needed unless
$-Q\subset T$.

### How often can all four sites be present?

Antipodal deletions have mean count below 4.655 by the
[marked shadow bound](list-exchange-cycles.md#5-keeping-the-full-distribution-of-product-counts),
so cost less than 27. All other deletions with $-Q\subset T$ use
two complete antipodal pairs. A 32-set with $i$ complete pairs,
of which $j$ have even exponents, has total possible cost at most
$$
 4\left(3.3\binom i2-2j(i-j)\right).
$$
Indeed a choice of orbits gives four deletions and opposite parity
means odd spacing. The full grid has exactly
$$
 \binom{64}j\binom{64}{i-j}\binom{128-i}{32-2i}2^{32-2i}
$$
such 32-sets. Take the largest $33B$ costs. Each four-site pattern
in a selector occurs in 29 of its 33 shadows. Since the marked
shadows are disjoint, the average selector cost is at most the sum
of the largest costs divided by $29B$, which is below 81. This is
valid also for a larger list by monotonicity of the upper-tail mean.

The §3 shadow calculation with $h_t=J(\beta_t)-b_t$ and $7^2$ in
place of $7.2^2$ gives a lower bound of 1779 before these losses.
The §5 envelope check with $0.88F$ in place of $F$ and coefficients
$(47,12,13)$ in place of $(31,10,8)$ gives
$\mathbb E(N+0.88F(v))<1623$. Consequently, with $k'$ counting
successive exact cycles in the graphs after the removals, (2) gives
$$
 \begin{aligned}
 1779 &< 81+27+\mathbb E[N_0+0.88(\widetilde W-D/52)]\\
      &< 81+27+28+1623+0.88\mathbb E k'.
 \end{aligned}
$$
In (2) using the original $D$ only weakens its upper bound.
Thus $\mathbb E k'>22$.

The [same replay](../../../scripts/probes/probe_list_lifted_paths.py)
checks all the additional inequalities. The
[antipodal Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListAntipodalStars.lean)
includes the reverse obstruction, the two-direction payment inequality
and the final numerical deduction. This rules out the particular
explanation in §6 for all the forced cycles together. Rotations of
other orders and identities among different chord products remain
possible.
