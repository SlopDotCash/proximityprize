# When the multiplier has to move

## A guess and an obstruction

At eighth rate there is a reason to expect one common multiplier.
Two messages agreeing on 31 complete fibres differ by the vanisher
of those fibres times a polynomial of degree below $h$. It is
tempting to allow a few missed sites and hope for the same answer
on a large subfamily. Even allowing just **two** such sites, there
is an example with more than $1.12B$ messages in which no two
members admit that answer. Section 5 gives the construction.

There is a different invariant. After applying a different linear
factor to each row, a large part of the list can move in one
constant direction. Undoing the factors makes this direction vary
with the label. Two rows that look independent in the original
coordinates can carry the same scalar polynomial. Each can lose
one site of information at a different place. This explains how
the example pays for two nearly complete fibres at once.

The question is how to find those two places. The measurements
on a row are missing at just one label. Look first at the messages
that do *not* select this label. Their projection on the row has
an extra agreement. If the projected data are hard to interpolate,
relatively few messages can do this. Testing a second row on the
remaining messages has an important advantage. They all selected
the first label, so every count of possible subsets can be made
with that label fixed. A third row is cheaper still. This gives
a test on the received word, independent of how the selectors
were found.

## 1. Statement

Use $h=2^{22}$, $Z=X^h$, $B=154095187621958656428822154526901524485$
and the eighth-rate setting of [common misses](list-common-misses.md)
over any eligible prime and at any positive width. For each of
$M\ge B$ distinct messages of degree below $32h$, choose a set $T$
of 34 labels in $\Lambda=\mu_{256}$. Assume all physical misses
across these chosen fibres, over the entire list, lie in a single
set $R$ of at most $h$ sites. The
[density argument](list-dense-checks.md#a-sharper-test-using-monomials)
gives this automatically if each message has at most 92182 misses
across its own chosen fibres.

Take $A_u(X)=(X^h-u^h)/(X-u)$ for $u\in R$. Extend these
independent polynomials to a basis of the space of polynomials of
degree below $h$. Write each message in this basis over the
polynomials in $Z$, and the interpolant of the received word in the
same basis on each fibre. Each message row has degree at most 31.
Every row agrees on $T$ except possibly the row at $u$ on its
own label $u^h$, called its hole. Stack all rows with hole $b$
to form one vector word $w_b$ on $\Lambda\setminus\{b\}$. Put
$$
 m_b=\max_{\deg P\le31}|\{a\ne b:w_b(a)=P(a)\}|.
$$
For an empty stack use $m_b=255$. The choice of supplementary basis
is fixed throughout.

**Theorem.**

1. At most two labels have $m_b\le218$.
2. If $m_b,m_c\le200$ with $b\ne c$, more than $0.493B$ selectors
   contain both labels. There is a sublist of more than $0.30B$
   such messages of the form
   $$
     F(X)=G(X)+H(X)g_F(X^h),\qquad \deg g_F\le30 ,
   $$
   where $G$ is one of the messages in the sublist and
   $$
    H(X)=(Z-c)\sum_{u^h=b}v_u A_u(X)
          +(Z-b)\sum_{u^h=c}v_u A_u(X). \tag{1}
   $$
   Both sums over $R$ are nonzero, with fixed vector coefficients.
   On some $A\subseteq\Lambda\setminus\{b,c\}$ of size at least
   244 the $g_F$ have exactly 32 agreements each with a single
   scalar word $\lambda$. These are $T\setminus\{b,c\}$.
3. If each member also has at least $34h$ physical hits, each
   $g_F$ must answer at least one additional prescribed scalar
   query. All the queries together are indexed by at most $11h$
   physical sites, even though the choice of query can depend on
   the message. Its label must be outside the 32 scalar agreements.

The [arithmetic replay](../../../scripts/probes/probe_list_hole_anchors.py)
uses the previous finite counts. The
[Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListHoleAnchors.lean)
separates the bookkeeping of the successive tests, the cancellation
of the two row factors, and the last query. The projection estimates,
patch counts and theorem as a whole are written mathematics.

## 2. Charging the first label that is absent

Multiply every row with hole $b$ by $Z-b$ on the messages and
on the data, setting the new datum at $b$ to zero in these rows.
Leave the complementary rows unchanged. The resulting vector
polynomials $\widetilde F$ are distinct, have degree at most 32
and agree with the modified word throughout $T$. Thus two
selectors never share 33 labels. Discard once the selectors
containing eleven pairs of a common product or eleven antipodal
pairs. As in the [matching count](list-common-misses.md#a-code-with-one-missing-label-per-row)
this costs at most $257\binom{128}{11}\binom{234}{11}/12
<0.000769B$.

Let $C$ consist of $j=0,1,2$ fixed labels. Consider the remaining
selectors containing $C$ and missing another fixed label $b$.
Project onto the entire original stack at $b$ and group by its
polynomial. An agreement set of such a class has size
$34\le m\le m_b$ on the 255 available labels and contains $C$.
Two different classes share at most 31 agreement labels.

### Bounds inside and between classes

Put $k_j=\binom{34-j}2$ and $b_j=\binom{34-j}3$. In one class of
size $L$, let $d_J,n_I$ count selectors through a 32-set $J$ or
31-set $I$, respectively, containing $C$. Then
$$
 \sum_J d_J^2\le L\left(k_j+10\binom{m-34}2\right).
$$
The diagonal counts $k_j$ choices. For a starting message and a pair
of gains, a distinct modified message through $J$ has difference a
constant vector times the vanisher of $J$. The ratio at the two gains
therefore fixes a quadratic ratio for the deleted pair, as in the
[within-class count](list-common-misses.md#a-second-moment-inside-a-class).
By the pair classification and matching discard there are at most
ten choices. Each fixes the other selector. For a given $I$,
$3n_I=\sum_{x\notin I}d_{I\cup\{x\}}$ within the $m$ sites. Each
$J$ occurs $32-j$ times in summing over $I$. Consequently
$$
 \sum_I n_I^2
 \le \frac{(32-j)(m-31)}9\sum_J d_J^2
 \le L b_j A_j(m),\qquad
 A_j(m)=\frac{m-31}3\left(1+\frac{10\binom{m-34}2}{k_j}\right).
$$

For neighbors in different classes compare the **original** stack.
Through $I$ their difference is a nonzero vector times the vanisher
of $I$. The two selectors cannot share any further site. All three
new labels are outside the first selector. A fixed deletion triple
and pair of gains determines at most one neighbor since these
specify 33 of its sites. Thus the
[cubic ratio count](list-physical-descent.md#counting-the-triples-in-a-ratio-bucket)
bounds the total number of such directed neighbors per starting
message by $188145/3$. Restricting the grid and requiring that the
deletion avoid $C$ only removes possibilities.

Give messages of a class weight $w_m=\min(1,d/A_j(m))$, with
$d=34,36,37$ respectively. Write $s$ for the sum of weights.
The sum of squared weighted counts on the 31-sets is bounded by
$(b_jd+188145/3)s$, since $w_m^2 A_j(m)\le d w_m$ and the
other class's weight is at most one. The counts sum to $b_j s$.
Cauchy–Schwarz gives
$$
 s\le\frac{\binom{255-j}{31-j}}{b_j}
       \left(d+\frac{188145}{3b_j}\right).
$$

### Restoring full weight

For a fixed $m\le143$, choose $j\le i\le31$. Among agreement
sets containing the same $i$-set including $C$, the remaining sets
have size $m-i$, length $255-i$ and intersections at most $31-i$.
Cauchy–Schwarz on the site degrees bounds their number by
$$
 J_i(m)=\left\lfloor\frac{(255-i)(m-31)}
 {(m-i)^2-(255-i)(31-i)}\right\rfloor
$$
when the denominator is positive. Double count the $i$-sets.
Each class has at most $\binom{m-j}{33-j}/(34-j)$ selectors by
disjointness of 33-subsets containing $C$. Thus $s$ plus the
cost of restoring weight on $m\le143$ is at most the preceding
bound for $s$ plus
$$
 \sum_{m=34}^{143}(1-w_m)
 \frac{\binom{m-j}{33-j}}{34-j}
 \min_i\frac{\binom{255-j}{i-j}J_i(m)}{\binom{m-j}{i-j}} .
$$
The minimum uses positive denominators only. At most one class can
have $m\ge144$, as $2\cdot144-255>31$. Charge its full shadow
bound at $m_b$ if present. The resulting upper bounds in units
of $B$, rounded up, are as follows.

| $j$ | Before the last class | $m_b\le218$ | $m_b\le200$ |
|---:|---:|---:|---:|
| 0 | 0.431946 | 0.685 | 0.443476 |
| 1 | 0.060491 | 0.100 | 0.062451 |
| 2 | 0.008264 | 0.015 | 0.008590 |

Order three labels meeting the 218 cutoff. Split the selectors by
the first absent label. All earlier labels are in $C$. Including
the one discard, more than $0.199B$ must contain all three. The
33-subsets containing them bound that population by
$\binom{253}{30}/31<0.164B$, a contradiction. With two labels
at cutoff 200 the same argument leaves more than $0.493B$
containing both after the discard.


## 3. Why two rows can carry just one scalar

On the retained selectors through $b,c$, interpolate the common
modified values there by a vector polynomial $P$ of degree at most
one. Subtract $P$ and divide by $(Z-b)(Z-c)$ on the messages and
on the remaining 254 labels of the word. We have distinct degree
at most 30 vector polynomials with at least 32 agreements. Every
degree-at-most-30 vector polynomial with $a$ hits here gives a
degree-at-most-31 fit on the stack at $b$ with at least $a+1$
hits. Undo the shortening on that stack and cancel $Z-b$, which
divides its component of $P$. The extra hit is $c$. In particular
$a\le199$.

A patch through a shortened message $f$ in direction $v$ consists
of the sites on which the received vector belongs to $f(x)+\langle
v\rangle$. Use maximal such supports and identify patches with
the same affine family $f+v g$ of polynomials. We count only
patches witnessed by an exactly-32 message and containing more
than its hits. A patch of size $m$ contains at most
$P_m=\lfloor\binom m{31}/32\rfloor$ such messages by their disjoint
31-subsets.

### Counting the exceptions

The following three bounds exclude fewer than $0.168B$ messages
in total.

* **33 or more hits.** Choose 33 hits. Through each 30-subset,
  differences of shortened messages have to be a vector multiple
  of its vanisher. Use the same deletion-triple charge as in
  Section 2, now with 221 exterior labels and 33 starting sites,
  so the same upper bound applies. Through a 30-subset two
  selectors cannot share another label. Each fixed pair of gains
  and deletion determines at most one neighbor. Cauchy–Schwarz
  on the $\binom{33}3=5456$ cores per message gives at most
  $$
    \frac{\binom{254}{30}}{5456}
     \left(1+\frac{188145}{3\cdot5456}\right)<0.0132B.
  $$
* **Exactly 32 hits and no exterior direction appearing more
  than 43 times.** Use 35-site windows with 32 hits and three
  errors. The [window proof](list-fibre-directions.md#2-price-of-a-triple-of-errors)
  applies with degree 30, since $30+3<34$. In each window put
  weight $1,2/11,0$ on messages with three, two, one distinct
  directions. In the two-direction case all the error triples
  contain the exceptional site. The other pairs are disjoint in
  a quadratic pencil. Four or more imply one special matching,
  and all the pairs other than the message's own pair lie among
  its 32 hits. At most ten of them are allowed after the discard.
  In the three-direction case the triples are disjoint, and any
  three locators form a pencil. The total allowance over windows
  is therefore $2\binom{254}{35}+2259114\binom{245}{26}$, by the
  [disjoint cubic count](list-fibre-directions.md#two-finite-consequences).
  The loss against full credit on the $\binom{222}3$ windows of
  an exactly-32 message is the sum over its direction sizes $i$ of
  $$
   D(i)=\binom i3+\frac9{11}\binom i2(222-i).
  $$
  The first differences increase through 43, so the loss is at most
  $5D(43)+D(7)$ by moving units into larger classes. This leaves
  more than $0.596$ of full credit and bounds the count by
  $0.1495B$.
* **A patch between 76 and 152 sites.** Use the
  [line incidence estimate](list-coupled-directions.md#5-count-directions-by-following-a-line-of-words).
  The same generic projection works since each patch has a
  witnessing polynomial matching 32 sites and failing at some
  further site along its direction. Interpolation on those 32
  sites makes the first projection nonpolynomial over the support.
  In formula (5) there take $N=254-j,K=30-j,\tau=m-j$.
  Write $Q_j(m)$ for the least bound over the allowed multiplicities
  from 1 through 64, omitting inadmissible choices. Counting
  shortened pairs through $j$ sites in each support bounds the
  total incidence by
  $$
   \sum_{m=76}^{152} P_m
     \min_{0\le j\le29}\left\lfloor
        Q_j(m)\binom{254}j/\binom mj\right\rfloor <0.005B.
  $$

Every remaining message lies in a patch of at least 153 sites.
Indeed a direction with 44 or more exterior sites gives at least
76 sites, and the intermediate sizes were already counted. More
than $0.325B$ messages remain.

### A single large patch

Suppose no patch on 244 or more sites accounts for more than
$0.30B$ of the given exactly-32 messages. Since $P_{243}<0.301B$,
use $p_m=\min(P_m,\lfloor0.301B\rfloor)$ at every size.

Here are details of the last estimate, adapting the
[patch intersection argument](list-coupled-directions.md#7-the-larger-patches).
Distinct patches meeting in at least 31 sites have distinct
directions. Modulo the sum of their two directions, the two
representatives agree on those sites and hence identically.
Resolving the difference in those two directions gives a unique
common polynomial in their two affine families. Its hit set is
exactly the intersection. Conversely any polynomial having 31
hits on a given patch belongs to that family by interpolation
modulo the direction.

If no degree-at-most-30 polynomial has 143 hits, treat intervals
$[l,u]$ with
$$
 (l,u,z)=(153,158,90),(159,166,96),(167,175,105),(176,181,117).
$$
Use $J(n,z,t)=\lfloor n(t-z)/(t^2-nz)\rfloor$ for the bound
on the number of sets of size at least $t$ with intersections at
most $z$, by trimming and Cauchy–Schwarz. Patches through no
polynomial with more than $z$ hits have intersections at most $z$.
The others pass through one of at most $J(254,30,z+1)$ polynomials.
Through a polynomial with $a\le142$ hits they need disjoint groups
of at least $l-a$ additional sites. Thus the population cost of
each interval is at most
$$
 P_u\left[J(254,z,l)+J(254,30,z+1)
               \left\lfloor\frac{112}{l-142}\right\rfloor\right].
$$
Any three supports of size at least 182 meet on at least 31 sites.
Their three pairwise common polynomials must then coincide. Their
union would require at least $3\cdot182-2\cdot142>254$ sites.
There are at most two, of total size at most $254+142$ if two.
Adding the maximum cost of one or two such patches to the four
intervals gives less than $0.302B$.

Otherwise there is a polynomial with $143\le a\le199$ hits.
Every support of size at least 153 contains at least 31 of
these hits, so every such patch goes through this polynomial.
The extra sets are disjoint. An exactly-32 witness distinct from
the polynomial uses at least two extra sites since it can share
at most 30 hits with it. For a given $a$, put $R_0=0$ and
$$
 R_i=\max\left(\{R_{i-1}\}\cup
  \{R_{i-d}+p_{a+d}:2\le d\le i,\ a+d\ge153\}\right).
$$
The largest $R_{254-a}$ over the indicated range of $a$ is below
$0.304B$. Either bound contradicts the $0.325B$ already found.
This proves the existence of one patch as claimed.

## 4. Undo the changes of coordinates

Subtract one of the recovered messages. In the shortened
coordinates the other differences are $v g_F$ with $v$ constant
and $\deg g_F\le30$. On the patch $A$ the residual from that
reference is $v\lambda$, so the 32 shortened hits are precisely
the equalities $g_F=\lambda$ there.

If $v$ has a nonzero coordinate with hole $z\notin\{b,c\}$, then
$g_F(z)=0$ for all members. Indeed before shortening the modified
difference was divisible by $Z-z$. Divide $g_F$ by $Z-z$ and
remove $z$ from the 254 labels. On the other 253 labels the
quotient of degree at most 29 has at least 31 hits. Disjointness
of the 30-subsets bounds the population by
$\binom{253}{30}/31<0.164B$. Here and below scalar data may be
extended arbitrarily off the patch. A nonzero complementary
coordinate forces $\deg g_F\le29$ by the original degree 31, so
the bound is $\binom{254}{30}/\binom{32}{30}<0.012B$.
Both possibilities are excluded. A zero stack in $v$ at $b$
or at $c$ would give a single original row polynomial fitting the
whole corresponding stack throughout $A$, contradicting its
cutoff. Cancelling the two hole factors now gives exactly (1).

On $a\in A$, the original interpolant differs from the reference
plus $H\lambda(a)$ only in rows with hole $a$. Physically those
atoms vanish at every point of that fibre except their own sites.
Thus off $R$ the equality holds at every site of such a fibre.
The 32 scalar hits account for at most $32h$ physical hits and
the nonzero vector polynomial $H$ of degree below $2h$ has at
most $2h-1$ common zeros. To reach $34h$, another hit is needed
where $H(u)\ne0$. On the rest of $A$ this is possible only at a
site of $R$. On $b,c$ formula (1) also vanishes off $R$. The
remaining possibilities are the $(254-|A|)h$ sites outside these
labels. At each candidate site the equation
$$
 H(u)g_F(u^h)=W(u)-G(u)
$$
specifies at most one scalar value. There are at most
$|R|+(254-|A|)h\le11h$ such queries as asserted.


## 5. The example and what the extra hit destroys

Take two physical sites $u,v$ over distinct labels $b,c$. Among
the 34-subsets $T$ containing $b,c$, choose a common product
$\gamma$ with at least $\binom{254}{32}/256>1.12B$ occurrences.
On the two atom coordinates with holes $a=b,c$ respectively, put
$$
 w_a(Z)=Z^{32}-\frac{\gamma}{aZ},\qquad
 f_{a,T}(Z)=w_a(Z)-\frac{L_T(Z)}{Z(Z-a)} .
$$
Indeed $L_T/(Z-a)$ is monic of degree 33 with constant coefficient
$-\gamma/a$, so $f_{a,T}$ is polynomial of degree at most 31.
The physical message $A_u f_{b,T}+A_v f_{c,T}$ agrees on the
chosen fibres with $A_u w_b+A_v w_c$, except possibly at $u,v$,
where the received symbols can be assigned arbitrarily. The
messages are distinct since the first row determines $T$. Each
stack has $m_a\le33$ by multiplying a proposed fit by $Z$ and
counting roots.

Differences are multiples over the scalar polynomials in $Z$ of
$(Z-c)A_u+(Z-b)A_v$. Indeed $L_{T'}-L_T$ vanishes at $0,b,c$.
On dividing it by $Z(Z-b)(Z-c)$ one obtains a nonzero polynomial
of degree at most 30. The two row differences have nonconstant
ratio $(Z-c)/(Z-b)$, which is impossible with any common physical
multiplier of degree below $h$. This proves the obstruction even
for a pair of messages.

At a site $x$ outside the selected fibres the residual is
$$
 \frac{L_T(x^h)}{x^h}\left(\frac1{x-u}+\frac1{x-v}\right).
$$
It vanishes only at the possible site $(u+v)/2$. Thus every member
reaching $34h$ physical hits repairs at least one of the two holes.
Fix one hole and complete the corresponding row at its missing label
using the physical symbol there. The other row's value there is
fixed for the whole family. Members repairing this hole have 34
agreements in a degree-at-most-31 row. Count their disjoint
32-subsets containing $b,c$. There are at most $\binom{254}{30}/496$
members per hole, hence fewer than $0.024B$ in all.

There is a stronger test even if we change every physical symbol.
The scalar polynomials for the example, up to a common translation,
are
$$
 p_S(Z)=\frac{Z^{32}+\gamma/(bc)-L_S(Z)}{Z},
 \qquad S=T\setminus\{b,c\}.
$$
For any common additive message and any nonzero common multiplier
of degree below $2h$, each success at $34h$ needs a hit away from
$S$ where the multiplier is nonzero. At that site both the product
of $S$ and the value of $L_S$ are fixed. By the
[uniform anchor theorem](list-uniform-anchor.md#theorem), after
rotating the query label to 1, at most
$U=498754188099841970138760754$ choices are possible. Even using
all $256h$ sites costs less than $0.003476B$. This argument allows
arbitrary common product and arbitrary 32-subsets.

## 6. Excluding a nearby Laurent explanation

For the recovered family in Sections 3 and 4, now assume $34h$
physical hits per member. The scalar data $\lambda$ on $A$ must
differ at **at least eight labels** from every word
$$
 V(Z)=P(Z)+\alpha Z^{31}+\beta/Z,\qquad \deg P\le30 .
$$
Indeed suppose there are at most seven defects. Call a site's
scalar agreement with $\lambda$ good if it is outside the defects.
Write $D_g=Z(V-g)$, of degree at most 32 with fixed leading and
constant coefficients $\alpha,\beta$. At most one $g$ has
$D_g=0$.

If all 32 hits are good and $D_g\ne0$, then $D_g=\alpha L_S$
with $\alpha\ne0$ and product of $S$ fixed. The extra query from
Section 4 determines $L_S$ at a label outside $S$. This case
costs at most $11hU$.

For one defect hit at $x$, let $I$ be the 31 good hits. Write
$D_g=L_I(\alpha Z+t)$. For fixed product of $I$, the constant
coefficient $\beta$ fixes $t$. As $x$ is a defect, $D_g(x)$ is
known and nonzero and fixes $L_I(x)$. The bound for 31 labels
with product and query fixed is at most $255U/224$. To see this,
adjoin any of the 224 labels outside $I$ and the query. Each of
the 255 possible added labels gives a prescribed product and value
for the new 32-set. Counting the extensions proves the bound.
There are at most 256 products and seven choices of $x$.

Finally if at least two defects are hit, at least 30 of the 31-subsets
of the hits still contain at least two. Pad the defects to seven
among 254 sites. Their 31-subsets are disjoint across messages, so
this case costs at most
$$
 \frac1{30}\sum_{i=2}^7\binom7i\binom{247}{31-i}<0.284B .
$$
All cases together cost less than $0.285B$, contradicting the
size of the family. This last test uses the physical requirement,
which was absent from the construction of the moving direction.

## 7. How much freedom remains at the query?

At least **148 distinct label-value pairs** are required for
the sublist of more than $0.30B$ members. To see this, fix one
query $(x,e)$ and retain just the members answering it outside
their 32 scalar hits. Subtract $e$ and divide by $Z-x$ on the
other labels of the word and the messages. The resulting degree
at most 29 polynomials have 32 hits on at most 254 labels. Use
the same triple-deletion argument as in Section 3 on 29-subsets.
With $K=\binom{32}3$ and at most 222 exterior labels the population
per query is at most
$$
 \frac{\binom{254}{29}}{K^2}
 \left[K+\frac{5\binom{222}2+222+29\cdot111+111\binom{32}2}3\right]
 <0.002035B .
$$
Here the ordinary cubic buckets cost five, plus one at order-four
separation, and we allow 34 at antipodes. Each special deleted
pair costs one per gain pair of its product. Multiplying by 147
gives less than $0.30B$.

Conversely the moving multiplier by itself permits nearly arbitrary
exterior prediction sets. Let $A$ omit $b,c$ and some label $d$.
Choose physical sites $u,v,w$ over $b,c,d$, respectively. Use
$$
 H=(u-w)(Z-c)A_u+(w-v)(Z-b)A_v
   =(u-v)\frac{(Z-b)(Z-c)(X-w)}{(X-u)(X-v)}.
$$
Its degree is $2h-1$ and its zeros are the two punctured fibres
and $w$. For any scalar word $\lambda$ on $A$ use $H\lambda$
there, and prescribe zero at the roots of $H$. At each remaining
label outside $A,b,c$ use any alphabet of at most $h$ values
(at most $h-1$ at $d$), assigning them injectively to sites with
nonzero multiplier and multiplying each by $H$ there. Complete
all remaining symbols arbitrarily. A degree-at-most-30 scalar
polynomial with 32 hits on $A$ answering any one such query
now gives a physical message $Hg$ with at least
$32h+(2h-1)+1=34h$ hits and only two possible misses on its
34-selector. This construction need not have the two hard stacks
from Section 1 or give a population at the threshold. It shows
why restricting the form of the multiplier alone cannot restrict
the external data to a particular arithmetic family.

## Checks and scope

Run `python3 scripts/probes/probe_list_hole_anchors.py` from the
checkout. The count uses the cubic pencil enumeration, quadratic
and cubic ratio classification, line interpolation bound and uniform
anchor bound from the linked proofs. The two hard labels are a
hypothesis for extracting the scalar family. The result about at
most two such labels allows zero or one. In the two-label case a
scalar word far from all the displayed Laurent words and an arbitrary
set of possible query values still have to be treated. The argument
also leaves open physical lists without concentrated misses.
