# What a third message can repair

## The idea

Suppose two messages share 32 nearly complete fibres. Dividing their
difference by the vanisher of those fibres should leave no polynomial
at all, since the vanisher already has the full degree budget. Instead
we get a proper rational function. Its poles are exactly where a
physical disagreement interrupted the division.

One option is to find a common denominator for the entire list. It
is enough in some settings to clear the poles for **three comparisons
at a time**. The reason is more interesting than a reduction in the
number of poles. At two new fibres we can see two different linear
combinations of the comparisons. A vanishing determinant turns those
two observations into a polynomial identity. It then holds away from
both fibres, even at sites that were erased to prove it.

Now use the identity to revisit the erasures. At any site where two
members of the family are regular, those two determine the rest.
Only a site where *all but at most one* member can have a pole
needs to stay in the denominator. This second pass is what allows
the cost of the errors to approach half a fibre. The cost is counted
in physical sites and there is no requirement that the locations
of the errors be consistent from one message to the next.

## 1. Result and scope

Use $h=2^{22}$, the $256h$ roots of unity over any eligible prize
prime, any positive width and a completely arbitrary physical word
$W$. A smooth multiplicative coset is reduced to this one by scaling.
The messages are distinct polynomials of degree below $32h$. The
fibres are those of $Y=X^h$. Write
$B=154095187621958656428822154526901524485$.

**Theorem.** Choose for each message a set of 35 labels. If the
number of missed physical sites across its 35 fibres is at most
$d=\lfloor rh/(2r+1)\rfloor$, the list has the following bounds.

| $r$ | Maximum total misses per message | List size below |
|---:|---:|---:|
| 1 | 1,398,101 | $0.480B$ |
| 2 | 1,677,721 | $0.585B$ |
| 3 | 1,797,558 | $0.702B$ |
| 4 | 1,864,135 | $0.827B$ |
| 5 | 1,906,501 | $0.959B$ |

The choices of the 35 labels may differ arbitrarily. Even the first
row allows every fibre of every message to have misses. A hypothetical
list of size $B$ at $34h$ hits needs more than $0.041B$ messages
whose 35 best fibres have more misses than in the last row. This is a
restriction on the distribution of hits. The total $34h$ alone would
allow $h$ misses even if all hits were inside 35 fibres.

The proof is written with a
[finite verification](../../../scripts/probes/probe_list_two_fibre_recovery.py).
The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListTwoFibreRecovery.lean)
treats the two interpolation steps, recovery in a plane, multiplicity
costs and final inequalities separately. The physical factorization,
application to all comparisons and cubic counts are outside that
formalization.

## 2. Dividing on the shared fibres

For the proof we can use scalar polynomials over an extension field.
Take the linear combination of the components with independent
indeterminates as coefficients. It preserves all hits, misses and
inequalities of polynomials. All equalities of locator ratios below
involve only the base field.

Write $T$ for the chosen 35 labels of $f$ and $U_f$ for its missed
sites there. Two messages cannot share 33 chosen labels. They
would agree on at least $33h-2d>32h$ sites. For each neighbor $g$
sharing 32 labels, write
$$
 I=T\cap T_g,\qquad Q=T\setminus I,\qquad E_g=T_g\setminus I.
$$
Both $Q$ and $E_g$ are triples. Fix two exterior labels $x,y$ and
consider only $g$ with $\{x,y\}\subset E_g$. Set
$L_I(Y)=\prod_{a\in I}(Y-a)$, and likewise for other label sets.
Define
$$
 R_g(X)=\frac{g(X)-f(X)}{L_I(X^h)L_Q(x)},\qquad
 \alpha_g=\frac{L_Q(y)}{L_Q(x)}.
$$
Every $R_g$ is proper, nonzero, with at most simple poles, all
in $U_f\cup U_g$. Both new fibres are pole free. For a site $u$
on either one put $c_u=(W(u)-f(u))/L_T(u^h)$. The identity
$L_I L_Q=L_T$ gives
$$
 R_g(u)=
 \begin{cases}
 c_u&u^h=x,\\
 \alpha_g c_u&u^h=y
 \end{cases}
 \qquad\text{if }u\notin U_g. \tag{1}
$$

**Claim.** At most $r$ different values of $\alpha_g$ occur for
this fixed $f,x,y$.

Assume there are $r+1$ and choose one neighbor per value. For any
three of them with ratios $a,b,c$, use the linear form
$$
 P(t_1,t_2,t_3)=(b-c)t_1+(c-a)t_2+(a-b)t_3.
$$
It kills both $(1,1,1)$ and $(a,b,c)$. Let $D$ be the product of
$X-u$ over the union of the misses of $f$ and these three neighbors.
The polynomial $D P(R_1,R_2,R_3)$ has degree strictly below
$\deg D\le4d<2h$ if nonzero. On the two new fibres it vanishes.
At an erased point the $R_i$ are regular so the factor $D$ suffices.
At any other point use (1). Hence this is the zero polynomial.
Cancel $D$ as a rational function. The relation now holds everywhere.

Consequently every two of the chosen functions determine all the
others by constant linear combinations. At any point where two are
regular so is the rest, and any two correct values in (1) force
all the others to be correct. For $r=1$ these statements hold
immediately since there are only two functions.

### A smaller denominator

Let $U$ consist of $U_f$ and all sites missed in at least $r$ of
the $r+1$ chosen neighbors' selectors. Counting memberships gives
$$
 |U|\le d+(r+1)d/r\le h .
$$
At a site outside $U$ at least two functions are regular, so all
are regular. Thus with $D_*=\prod_{u\in U}(X-u)$, the polynomials
$D_*R_i$ have degree below $h$ by properness. On the first new
fibre they are all equal. On the second they become equal after
dividing each by its ratio. This follows from (1) and recovery
off $U$ and from the common zero of $D_*$ on $U$. Each comparison
now holds as a polynomial identity by interpolation on just one
fibre. Two different ratios force both polynomials to be zero, a
contradiction. This proves the claim.

This is a local choice of presentation in the sense discussed in
the [December reading note](list-local-heights.md). The denominator
used to prove the relation can depend on the three chosen neighbors.
The relation survives the choice and then justifies deleting factors
from a different denominator. No assertion about a limiting family
of primes is needed.

## 3. What several ratios cost

For fixed $f,x,y$, distinct neighbors have distinct $Q$ and cannot
even share a pair of deleted labels. In fact, if two deletion
triples share two labels, the two neighbors share 31 labels of
$T$ and both new labels, already impossible.

For the count use the reciprocal ratio $L_Q(x)/L_Q(y)$. Call a
deletion triple special if it contains a pair of product $xy$, and
ordinary otherwise. Write $t_v$ for the number of pairs of product
$v$ inside $T$. With $x,y$ nonantipodal we use the following
bounds on the full grid avoiding $x,y$.

* At most 5300 unordered triples of distinct ordinary deletion
  triples have equal ratio.
* At most 514 choices of ordinary $Q$ and label $u\ne x,y$
  satisfy
  $L_Q(x)/L_Q(y)=(x/y)(x-u)/(y-u)$.

Indeed these are the two counts added to the
[cubic ratio enumeration](../../../scripts/probes/probe_list_triple_ratios.cpp).
After rotation and a common odd powering the two exponents are
$0,v$ for $v=1,2,4,8,16,32,64$. The
[cubic transfer](list-ratio-height.md) permits counting after
reduction at 998244353. For the second count, the right side is
the ratio of a triple consisting of $u$ and any pair of product
$xy$ avoiding the three specified labels. Such a pair exists
because the matching has size at least 127. Also $u\notin Q$,
since cancellation would make the other two roots have product
$xy$. A bucket of $j$ ordinary triples costs $\binom j3$ in the
first test. In the second, sum its size for each $u$ giving its
ratio. The respective maxima in the replay are 5286 and 514.

At each exterior pair let $H_6,H_4$ count these configurations
with all their roots and auxiliary labels in $T$. Three distinct
triples of the same ratio use at least six sites. No two share
two sites since one more root is determined by the ratio. This
explains the subscript 6. The second test involves four sites.

For a nonantipodal pair the number of neighbors is at most
$$
 2r+H_6+(t_{xy}-2)_++H_4. \tag{2}
$$
In each occupied bucket without special triples allow two ordinary
members, paying the rest by $H_6$ since $j\le2+\binom j3$.
In a bucket with a special triple its third label $u$ supplies
the second test for every ordinary member. Use $H_4$ on these.
Across all buckets with special triples, at least two units of
the $2r$ allowance remain available if there is any such bucket.
All the special triples together use at most $t_{xy}$ places
since they cannot reuse the same deleted pair. This proves (2).

For antipodal $x,y$, in a bucket of one ratio fix the first
deleted label. This determines the ratio required of the
remaining pair. By the [pair classification](list-reciprocal-matching.md#3-read-1-backwards)
there are at most two remaining pairs except at the ratios
$1,x/y$, where at most 17 disjoint pairs are available.
At most two first labels give an exceptional ratio by injectivity
of the fractional linear map. Thus at most
$(2\cdot17+33\cdot2)/3<34$ triples occur per bucket. Use $34r$
for the pair.

## 4. Count a repeated configuration only where it can occur

It suffices to consider $M\le B$, since we can first retain $B$
members of a larger list. The $\binom{35}2 M=595M$ sets of size 33
in the selectors, called their shadows, are all distinct. They
let us pay for the exceptional terms of (2) across the list.

For each of the first kind of configurations fix six sites in
its union, independently of $T$. A selector charged for this
configuration has $\binom{29}2$ shadows containing all six and
avoiding $x,y$. At most $\binom{248}{27}$ shadows are available.
For the second kind fix all four sites. Summing over the exterior
pair and then over all starting messages gives
$$
 \sum H_6\le\binom{256}2\frac{5300\binom{248}{27}}{\binom{29}2},
 \qquad
 \sum H_4\le\binom{256}2\frac{514\binom{250}{29}}{\binom{31}2}.
$$

For the remaining term note $3(t-2)_+\le\binom t2$ for all
nonnegative integers $t$, and there are at most 110 exterior pairs
of a given product. We claim
$$
 \sum_T \sum_v\binom{t_v}2<659B .
$$
Here is the second moment calculation, with sizes adjusted from the
[32-subset version](list-exchange-cycles.md#2-a-second-moment-on-the-32-subsets).
On a uniform 33-subset of the grid count marked partitions of
four sites into two pairs of the same product. Put
$p_i=\binom{33}i/\binom{256}i$. Its mean is
$\mu=128(\binom{127}2+\binom{128}2)p_4$. Its second moment is
$\nu=\sum_{i=0}^4 v_i p_{8-i}$, where the numbers of ordered
pairs of marks meeting in $i$ sites are
$$
 (v_i)=(4000500032256,257051966976,4639332096,16386048,2080768).
$$
The replay checks these counts by the incidence calculation in the
linked proof. Enlarge our shadows to any $595B$ distinct 33-sets.
Write $q=\binom{256}{33}/(595B)$. By Cauchy–Schwarz applied to
the centered count and the centered indicator of this event, the
conditional mean is at most $\mu+\sqrt{(q-1)(\nu-\mu^2)}$.
Each mark in a selector occurs in $\binom{31}2$ of its shadows.
Multiplying the conditional bound by $595B/\binom{31}2$ proves
the claim.

The two displayed configuration allowances plus $110\cdot659B/3$
are strictly below $43738B$. Let $D$ count ordered pairs of
messages whose selectors share 32 labels. Each such pair was
counted at all three pairs of gains. There are 221 exterior labels
for each starting message and at most 110 antipodal pairs, so
$$
 3D\le r\left(2\binom{221}2+110(34-2)\right) M+43738B
     =52140rM+43738B.
$$
Write $K=\binom{35}3=6545$. Counting the multiplicities of the
32-subsets and applying Cauchy–Schwarz gives
$$
 (KM)^2\le\binom{256}{32}(KM+D).
$$
With $z=M/B$ we have proved
$$
 3K^2 Bz^2\le \binom{256}{32}\big((3K+52140r)z+43738\big).
$$
There is one positive root of the corresponding equality. At each
ceiling in the table the left side strictly exceeds the right.
This also excludes the trimmed case $M=B$.

As a check, there is a shorter proof for $r=2$. Use the
[ordinary bucket maxima](list-physical-descent.md#counting-the-triples-in-a-ratio-bucket)
of five, or six at separation of order four. There are at most
221 pairs of order-four separation. Charge every special triple
to its deleted pair once per exterior pair. This gives
$$
 3D\le\left[2\left(5\binom{221}2+221+29\cdot110\right)
            +110\binom{35}2\right]M=315372M .
$$
This already gives $M<0.986B$ without the moment calculation.

## 5. When the exceptional sites really are shared

A different bound applies when all misses in the chosen fibres
are in a single set of at most $h$ physical sites, with no cap
on the number missed by a single message. Use the
[one-hole coordinates](list-common-misses.md#a-code-with-one-missing-label-per-row).
Each row is a degree-at-most-31 polynomial and agrees on its
selector except at one possible label. Different rows can have
different holes. The following statement handles rows that
identify many messages.

**Packing lemma.** On $N$ sites let each message mark at least
$t$ sites. Suppose each pair of distinct messages is separated
by some projection. Each such projection has at most $e\le t$
exceptional sites common to the list. Away from those exceptions,
each projected value has a set covering the marks of every message
of that value, and two distinct values have no common $k$-subset
of their covering sets. Then
$$
 M\binom{t-e}k\le\binom{N-e}k .
$$

For a singleton the result follows from $t\le N$. Otherwise choose
a projection separating two members, pad its exceptions to $e$
sites, and partition the list by the value of the projection.
Each class has a domain consisting of the $e$ exceptions and the
$m$ other sites covered by that value. By induction on the number
of messages it costs at most $\binom mk$ on the left. The $k$-sets
used in these costs are disjoint in the complement of the exceptions.
This proves the bound, even when the next projection is chosen
separately in each class. This entire abstract lemma is
[formalized in Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListSelectivePacking.lean).

Use a distinguishing row as projection and its full polynomial
as projected value. By interpolation $k=32$ works. For $t=35$ and
$e=1$ the resulting bound is
$$
 M\le\left\lfloor\frac{\binom{255}{32}}{\binom{34}{32}}\right\rfloor
 =90844955036678987796263426513917997625<0.590B .
$$
For instance, with 32 full fibres and three more each missing
at most 18641 sites, the common set follows by taking the divided
differences on the 32 full fibres together with each additional
one in turn, as in the
[union argument](list-common-misses.md#1-an-error-visible-in-a-divided-difference).
This last example also falls under Section 1. The packing lemma
allows many more errors when their union is independently known.

### Local common misses

There is also a version allowing some common and some private
erasures. Fix $r$ from the table. In every subfamily of at most
$r+2$ messages suppose there is a set of at most $c$ physical
sites outside which each member has at most $e$ selected misses,
with $rc+(2r+1)e\le rh$. The same population bound holds.
For two messages $c+2e\le h$ suffices to exclude a common
33-set, since nonzero differences have degree strictly below
$32h$. For the $r+2$ messages in Section 2 the initial union
costs at most $c+4e\le2h$ for any three comparisons. For the
second pass keep the common sites plus the starting and repeated
private misses, at cost at most $c+e+(r+1)e/r\le h$. Identical
interpolation works at equality since the functions are proper.
For instance at $r=5$ one may take $c=h/2$ and $e=953250$,
allowing up to $3050402$ misses in such a configuration.

## 6. What replaces the contradiction on 34 fibres?

The 35th label was significant. When an exchange of three labels
leaves only 31 common labels, division by their vanisher can leave
a polynomial of degree below $h$ as well as the poles. Nevertheless
two different ratios solve for the entire residual on a new fibre.
The next result does not assume any shared set of missed sites.

For $M\ge B$ messages choose **34** labels each with at most
$d$ misses per selector, where $6d\le h$. Say an exterior label
$x$ has a short expansion for $f$ if the polynomial of degree
below $h$ interpolating $W-f$ on $x$ is a combination of at most
$3d$ atoms $A_u=(X^h-u^h)/(X-u)$, at most $2d$ of which have
$u^h=x$. Coefficients can be vectors. More than $0.083B$
messages have at least **23** exterior labels with short expansions.
For the positive tolerances in this table we can require in addition
that **each counted label has at most $3d-1$ hits** for the message
when $d>0$.

| $d$ at most | Number of such labels at least | Number of messages |
|---:|---:|---:|
| 466033 | 16 | $>0.020B$ |
| 559240 | 13 | $>0.045B$ |
| 599186 | 10 | $>0.027B$ |
| 621378 | 4 | $>0.012B$ |

### A pair of ratios solves two equations

Write $P_x$ for the fibre interpolant of $W-f$ and use the
[divided difference on 33 labels](list-common-misses.md#1-an-error-visible-in-a-divided-difference).
If a neighbor $g$ shares 32 labels with $f$ and gains $x$, apply
this difference to the common 32 and $x$. Computing with $g$ gives
a sum on its missed sites. Computing with $f$ gives a sum on the
starting misses and a nonzero multiple of $P_x$. This puts $P_x$
on at most $2d$ atoms, at most $d$ from $x$ itself.

If instead $g$ shares 31 labels $I$ and gains $x,y$ among three
gains, the same argument on $I\cup\{x,y\}$ expresses
$$
 \frac{P_x}{(x-y)L_I(x)}+\frac{P_y}{(y-x)L_I(y)}
$$
on the misses of $f,g$. For a second such neighbor the linear
system is invertible precisely when the ratios $L_Q(x)/L_Q(y)$
differ, with $Q=T\setminus I$, since $L_Q L_I=L_T$. In that
case $P_x,P_y$ both have short expansions on the union of the
three miss sets. In particular, if either label has no short
expansion the cubic ratio for this pair is unique.

### Count messages with at most $l$ short expansions

First discard selectors containing eleven pairs of one product
or eleven antipodal pairs. This costs less than $0.000769B$ by
[the matching count](list-common-misses.md#a-code-with-one-missing-label-per-row).
Consider only the remaining messages having at most $l$ short
expansions each. For a fixed starting message count other messages
through its $K=\binom{34}3$ cores of size 31, with multiplicity.

* An exact 31-overlap with at least one gain without a short
  expansion supplies at least two pairs having this property.
  By uniqueness of the ratio and the [cubic count](list-physical-descent.md#counting-the-triples-in-a-ratio-bucket)
  this costs at most $188145/2$ neighbors. For fixed deletion
  and pair there is at most one neighbor by 33-subset disjointness.
* Let $A$ count exact 31-overlaps in which all gains have short
  expansions, and $D$ count 32-overlaps. Each 32-overlap contributes
  through 32 different cores. Both its exterior labels have short
  expansions. At any one core a pair of exterior labels determines
  the neighbor, again by 33-subset disjointness. Consequently
  $3A+32D\le K\binom l2$.
* Also $D\le10\binom l2$. Indeed for 32-overlaps the proof of
  Section 2 with two neighbors applies unchanged to the deletion
  of **two** labels, since the common part still has size 32 and
  $3d\le h$. This gives just one ratio per gained pair. The
  quadratic classification and discard bound its multiplicity
  by ten.

Combining the latter two bounds yields
$A+32D\le(K+640)\binom l2/3$. By Cauchy–Schwarz on 31-subset
counts, the original population with at most $l$ expansions,
including possible discards, is bounded above by
$$
 L(l)=0.000769B+\frac{\binom{256}{31}}{K^2}
       \left(K+\frac{188145}2+\frac{K+640}3\binom l2\right).
$$
In particular $L(22)<0.917B$.

### The physical alternative

In a short expansion, if all atoms come from $x$ itself, there
are at most $2d$ misses on $x$. Otherwise on the fibre outside
those on-site atoms the residual is
$$
 \sum_{u^h\ne x}\frac{(x-u^h)v_u}{X-u}
$$
with at most $3d$ terms. If there are $e$ nonzero terms, clearing
the denominator gives a nonzero vector polynomial of degree at
most $e-1$, as evaluation at any one of the poles shows. Adding
back the on-site atoms gives at most $3d-1$ hits.

In the first alternative the message now has a 35-selector with
at most $3d$ misses. In each row of the table take $r=1,2,3,4$
respectively. The choice $3(2r+1)d\le rh$ allows us to remove
those messages by Section 1. Subtract also $L(l)$ for
$l=15,12,9,3$ respectively. The stated populations remain.
For $d=0$ only the first alternative can occur. Already
$L(15)+0.480B<B$, so there is no such list in this case. The force
of the table for positive $d$ is that it identifies many residuals
by relatively few physical sites, even when those sites vary
between labels and messages.

## Replay and boundary

Run `python3 scripts/probes/probe_list_two_fibre_recovery.py`
from the checkout. This compiles the cubic enumeration in a temporary
directory and checks the rational inequalities including the shadow
moment. The height bound allowing that enumeration at one small
prime is an input from the linked work. The two Lean modules have
separate statements. In particular, the five-ratio numerical lemma
assumes the two final incidence inequalities. The result does not
decide the first error count at any prize rate.
