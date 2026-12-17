# How much does a moving pole cost?

The [projective descent theorem](list-projective-descent.md)
distinguishes an affine description of a list from one allowing
fractional linear transformations. This note strengthens that theorem
by counting all the different positions of the pole simultaneously.
It gives a restriction even when the ordinary ratios generate the
whole rational function field.

Use the same notation, including $u=D/d$, $c=C/d$, the physical
degree bound $D$, the parameter $Y=R(X)$ of degree $d<p$, the
normalization $F_i=A(X)z_i(Y)$ and the pole $P=A^{-1}\infty$.
Write
$$
 m=[K(R,P):K(R)] .
$$
There are $m$ different poles on a generic fibre of size $d$.
If $m=1$ the affine conclusion holds already.

## The results

At eighth rate, on any $256h$ distinct field elements with $h=2^{22}$,
take $M>2^{126}$ distinct scalar messages of degree at most
$D=32h-1$ with $34h$ hits each. Whenever all their cross-ratios
are in $K(R)$ and $m>1$,
$$
 \boxed{dm<10630000,\qquad
 d<\begin{cases}2130441&m=2,\\1630175&m\ge3.\end{cases}}
$$
For $M$ at least the minimum production budget, replace the latter
cutoff by $1617082$ for $m\ge3$.

In particular the affine implication now holds for $d\ge2130441$.
If the ratios of differences generate all $K(X)$ then $m=d$, so
the cross-ratio field has index **at most 3260**. Indeed adjoining
the pole to $K(R)$ recovers every ratio of differences by sending
it to infinity. Conversely the pole is recovered by normalizing
the three affine anchors, so for $K(R)$ the full cross-ratio
field, $K(R,P)$ is exactly the ordinary ratio field.

We prove the product estimate and the cutoff for three or more
poles using the same local observation. The two-pole case has a
separate polynomial explanation related to choosing signs of roots.

## 1. Common tests and the contacts of pole conjugates

Take the local tests $v$ of [Section 3](list-projective-descent.md#3-balancing-and-counting-local-conditions)
in any frames. Use weights $\mu_v=s_v/d$, **without** a factor two,
and put $b=d/m$. We prove
$$
 \sum_v\mu_v^2\le c-u+u/m,\qquad
 \sum_v(\mu_v-1/3)_+\le c-u\quad(m\ge3). \tag{1}
$$

In the ordered-pair calculation of the determinant cost, retain
the numerator orders. In local frames the lower-left entry of
$A_\alpha\operatorname{adj}(A_\beta)$ is, up to sign, the
determinant of the bottom rows. Thus the sum of the orders of
these row determinants over all places and ordered pairs with
different poles equals exactly
$$
 (d-b)(C-D).
$$
Orders here use the parameter uniformizer, allowing fractional
orders on a ramified physical branch. Each pole class among the
$d$ branches has size $b$ by transitivity.

For a test $v$ at depth $j$ and a real $\tau\in(j-1,j]$, count
the branches on which the primitive physical matrix applied to
the prescribed column vanishes to order at least $\tau$ in both
entries. Denote the count by $k_v(\tau)$. The choice of lift of
the prescribed column does not matter through that depth. Its
integral over this unit interval is $s_v$. Indeed each physical
point of index $e_x$ supplies $e_x$ branches, and each physical
order counted at this depth gives an interval of length $1/e_x$
on every one of them. Two different tests at the same place and
depth cannot use the same branch at the same $\tau$, by the
primitive row argument in the preceding note.

Any two branches counted at this test have bottom-row determinant
order at least $\tau$. Complete the prescribed primitive column
to a local basis to see this. Thus integrating the counts of
ordered pairs with different poles gives at most the displayed
total order. A pair is counted at most once for each $\tau>0$.
For $k=k_v(\tau)$ there are at least $k^2-bk$ such pairs. Integrating
and using Cauchy on each unit interval gives
$$
 \sum_v s_v^2\le(d-b)(C-D)+bC,
$$
proving the first inequality of (1).

For $m\ge4$ we also have
$k^2-bk\ge(d-b)(k-d/3)$ by completing the square and $b\le d/4$.
For $m=3$ and $b\le k\le2b$ the smallest cross-class count occurs
by filling one class and putting the rest in a second. This gives
$2b(k-b)=(d-b)(k-d/3)$. For $k\ge2b$ the original lower bound
suffices, and below $b$ use zero. In all cases $m\ge3$ we may
therefore integrate the lower bound $(d-b)(k-d/3)_+$ to get the
second assertion of (1).

## 2. A centered vector for every message

Use the original normalization sending three messages to the three
constant columns, with ordinary frames downstairs. Then $C\le3D$.
In fact the three pair contact counts $I_{ij}$ are zero, giving
$W_i=(C-D)/2$ for each of the three by the determinant formula.
At each physical point at most one of the three has positive
$w_{ix}$, so $3(C-D)/2\le C$.

Let $v_i$ be the binary incidence vector of tests passed by
message $i$. We may include further tests of the same form with
zero weight, without duplicating any test. For distinct $i,j$
the common tests at each place are bounded in number by their
local determinant order, since there is at most one matching test
per depth. Hence
$$
 v_i\cdot v_j\le(q_i+q_j)/2,\qquad
 v_i\cdot\mu=(q_i+c-u)/2 .
$$
By (1) this gives
$$
 \boxed{(v_i-\mu)\cdot(v_j-\mu)\le u/m.} \tag{2}
$$
The individual levels have disappeared. This is where every
conjugate of the pole contributes to the bound.

Include the physical hit tests. Each is a residue condition or its
complement, allowing trivial conditions. Indeed by integral row
and column operations the local matrix acts as
$(a,b')\mapsto(a,\pi_x^{c_x} b')$ on primitive coordinates, up to
changes preserving residue classes. At $c_x=0$ this is already
an invertible transformation of the projective residue line. For
$c_x>0$, reduction to $(1,0)$ is the
complement of the condition $a/b'\equiv0\bmod\pi_x^{c_x}$.
Any other reduction fixes $a/b'$ modulo $\pi_x^{c_x+1}$.
Pulling back to parameter columns gives a single residue class
if nonempty by the same ceiling-of-depth rule as before.
The row operations also change the desired output residue, which
is fixed at that site. These added binary coordinates distinguish
all nontrivial physical splits.

### How to force a joint change in the centered vectors

In a surviving set of $N\ge128$ messages write $p_x$ for the
fraction hitting at $x$. Each ordered pair of distinct messages
has at least $t-D$ hits of the first missed by the second.
Therefore
$$
 \sum_x p_x(1-p_x)\ge(1-1/N)(t-D).
$$
At some site both sides have fraction at least $1/128$, by the
eighth-rate constants. Take the smaller fraction $p$. Let $a$ be
the center for its binary indicator, using $1-\mu_v$ if the
coordinate is complemented. We can retain one side of relative
size $f$ with squared deviation at least
$$
 0.13\log_2(1/f).
$$
Here is a direct verification. For the consecutive endpoints
$1/128,1/96,1/64,1/32,1/16,1/8,1/4,1/2$, use cutoffs
$0.046,0.070,0.090,0.150,0.200,0.250,0.400$ on the seven intervals.
If $a$ is at most the cutoff, retain the smaller side and charge
$(1-a)^2$ using the left endpoint for $p$. Otherwise retain the
larger and charge $a^2$ using the right endpoint. The [replay](../../../scripts/probes/probe_list_projective_descent.py)
checks each comparison by raising rational numbers to integer powers.

Continue while $N\ge128\cdot2^{20}$. The final population has
$2^{20}\le N<2^{27}$. Each split fixes a different coordinate,
since a fixed coordinate cannot split again. Their contribution
to the average of (2) on distinct ordered pairs exceeds
$0.13(126-27)=12.87$.

For any remaining coordinate with center $a=\mu_v$ and $k$ ones
in the survivors, the sum over distinct pairs is
$$
 k(k-1)-2(N-1)ka+N(N-1)a^2\ge-2(N-1)a.
$$
For $k=0$ this is immediate. Otherwise add $2(N-1)a$ and minimize
the quadratic at $a=(k-1)/N$, where it is nonnegative. Thus the
total negative contribution to the average is at worst
$-2\sum_v\mu_v/N\ge-6D/(dN)$. We conclude
$$
 12.87<\frac{D}{dm}+\frac{6D}{d\,2^{20}}.
$$
If $d<3200$ then $dm\le d^2$ suffices. Otherwise substitution gives
$dm<10630000$ as claimed.

## 3. A smaller subset count for three or more poles

Now use the balanced frames again. In Section 4 of the projective
proof replace $2\mu_v$ by $3\mu_v$. Their sum is at most $3c$,
and by (1) their total excess above one is at most $3(c-u)$.
Truncate to one and then to total mass at most $3u$. The lost
incidences cost at most $3M(c-u)/2$ by balance. Because
$3\sum_i q_i/2=3M(u-c)/2+3\sum_v\mu_v n_v$, taking the most
followed $r=\lceil3u\rceil$ tests yields
$$
 M\le\sum_i(1+2k_i-3q_i).
$$
Pay for a message of level $q\ge0$ by all its $q$-subsets at price
$$
 A_q=\max_{q\le k\le r}\frac{(1+2k-3q)_+}{\binom kq}.
$$
Any given subset still receives at most $B_0$ charges. A negative
level costs at most $1+4r$ since its magnitude is at most $2u$.
Thus
$$
 M\le1+4r+B_0\max_{\epsilon=0,1}
   \sum_{\substack{0\le q\le r\\q\equiv\epsilon\bmod 2}}
        \binom rq A_q . \tag{3}
$$
One can always pad with unused tests to use a larger $r$.
With $B_0=127$ the exact replay gives a bound below $2^{126}$
at $r=247$ and below the minimum sponsor budget at $r=249$.
These yield the degree cutoffs stated above. At $d>32h/37$,
one may take $r=111$ and (3) is below $2^{62}$.

## 4. Two poles give a choice of signs

For $m=2$, choose a rational generator $U$ of $K(R,P)$, of
degree $d/2$ over the physical line. This uses the same
[one-variable field argument](list-projective-blocks.md) as before.
The nontrivial automorphism of $K(U)/K(R)$ is a fractional linear
transformation of order two. Conjugate it to $U\mapsto-U$ by
using its two eigenlines in odd characteristic.

All ratios of differences descend to $K(U)$. Clear denominators
of the resulting projective tuple of differences and cancel
common factors on the parameter line. Pulling back the resulting
coprime homogeneous forms introduces no common root, so their
common degree $q$ satisfies $qd/2\le D$. Absorbing a common
denominator into the multiplier gives
$$
 F_i=A_0(X)+C_0(X) f_i(U),\qquad \deg f_i\le q .
$$
The normalized triple also expresses the $f_i$ as the images of
the $z_i$ by a single matrix over $K(U)$, since the three images
determine it. Its pole is still $P$, since the last change was
affine. Thus all $f_i(-U)$ are obtained from $f_i(U)$ by the
same fractional linear map. That map is nonaffine because the
involution changes the pole. Clearing its lower-left coefficient
gives, for fixed rational functions $a,b,c'$,
$$
 f_i(U)f_i(-U)=a(U)f_i(U)+b(U)f_i(-U)+c'(U).
$$

Regard the coefficients $x_0,\ldots,x_q$ of a polynomial as
functions on this finite set of messages. Comparing coefficients of
$U^{2j}$, expanding the rational functions in Laurent series at zero
if necessary, expresses $x_j^2$ as an affine linear expression plus
a linear combination of $x_{j-s}x_{j+s}$ for $s>0$ in range.
Use these relations to remove squares in every monomial. Each
replacement lowers total degree, or at equal total degree strictly
increases the sum of the squared indices of the factors. This sum
is bounded at fixed degree, so squarefree monomials span all
polynomial functions on the list. They span all functions there,
since distinct coefficient vectors can be separated by a coordinate
and products of the resulting affine functions interpolate point
indicators. Hence
$$
 M\le2^{q+1}.
$$
If $d\ge2130441$, then $2D<126d$ and $q\le125$. This gives $M\le 2^{126}$ as required. The strict population
assumption at the start of this note matters in this comparison.
At $d>32h/37$ the same argument gives $M\le2^{74}$.

## 5. A comparison at all four rates

The same proofs give the following conditional bounds at the
indicated integer hit counts. Let the scalar list have at least
the minimum budget $154095187621958656428822154526901524485$
against one word on $2^{30}$ distinct sites. As above take
$D=k-1$. The two degree columns are **exclusive upper bounds**
on $d$ in the indicated nonaffine cases. The final column is an
inclusive bound on the index of the cross-ratio field if ordinary
ratios of differences generate the entire rational function field.

| Rate | Required hits | $m=2$ | $m\ge3$ | Upper bound on $dm$ for $m>1$ | Index if ordinary ratios generate $K(X)$ |
|---|---:|---:|---:|---:|---:|
| $1/2$ | 549,453,858 | 8,521,761 | 6,468,325 | 43,316,000 | 6,581 |
| $1/4$ | 278,921,216 | 4,260,881 | 3,234,163 | 21,418,000 | 4,627 |
| $1/8$ | 142,606,336 | 2,130,441 | 1,617,082 | 10,630,000 | 3,260 |
| $1/16$ | 71,303,168 | 1,065,221 | 815,088 | 6,039,000 | 2,457 |

These are tests of possible constructions, not first-failure
estimates. The replay uses $B_0=85,102,127,255$ respectively in
(3), with 249 tests in the first three rows and 247 in the last.
The two-pole computation uses $2D<126d$ at each cutoff.
For the product bound, in the first three rows $t-D>n/128$
so the physical split proof is unchanged. In the last row
$t-D>n/256$. Use $p\ge1/256$ and split until fewer than
$2^{28}$ remain. On $[1/256,1/128]$ use cutoff $0.04$ and the
smaller factor $0.115$ in place of $0.13$ throughout this row.
The corresponding lower bound is $0.115\cdot98$.
For the substitution into $D/(dm)+6D/(d\,2^{20})$ use lower
cutoffs $6458,4566,3200,2440$ on $d$. Below these cutoffs use
$dm\le d^2$ directly.

## 6. The field can be reconstructed at a single physical split

Here is a converse observation at eighth rate. It gives a way to
look for low index in an arbitrary list without trying special
parameters first. Call a site a split if at least $h$ members hit
and at least $h$ miss. There are more than $8h$ such sites.
Indeed the variance sum in Section 2 for the whole list exceeds
$2h+nh/M$. The sites failing this test contribute at most $nh/M$
in all, and the rest at most $1/4$ each.

Fix **any** such site $x$. Use quadruples of distinct messages
with two hits and two misses at $x$. In addition require that on
at least 65,000 sites one fixed pairing of the quadruple gives
the two hits versus the two misses, in either order. The pairing
at those sites need not be the pairing at $x$.
Orient each cross-ratio to vanish at $x$ by putting the within-side
differences in the numerator and the cross differences in the
denominator.

**Claim.** These cross-ratios generate the full cross-ratio field.
Consequently, unless the list has the degree-$h$ classification,
at each such $x$ one can find at most **eight** of these quadruples
whose cross-ratios jointly generate a field of index at most $32h/37$.

Fix two messages $a,b$ and a disjoint pool of size $L\ge h$.
Take $c,d$ independently and uniformly from the pool. At each site
assign weight $63/64$ to the partition $ab\mid cd$ and $1/128$ to
each other partition. Score the weight of the partition into hits
and misses when both sides have size two, zero otherwise. If $a,b$
differ in hit status, the expected score is $p(1-p)/64$ with $p$
the pool's hit fraction there. Otherwise it is at least
$63s^2/64$, $s=\min(p,1-p)$. Either is at least
$p(1-p)/64-1/16384$ by expanding $(8s-1/16)^2$. Sum over sites
and discard $c=d$, at cost at most $n/L$. By the variance sum
on the pool the remaining expectation exceeds 65,279. Thus more
than a fraction $279/n$ of the ordered pairs are distinct and
give some fixed partition occurring at least 65,000 times. Indeed
the weighted sum is a convex combination of the three counts and
is at most $n$.

Partition at $x$ into a smaller side and a larger side. Fix $a,b$
on the smaller side. Join two members of the larger side if they
give a qualifying quadruple with $a,b$. By the preceding estimate
some component has size more than $279M/(2n)>h$, by bounding the
sum of squared component sizes by the largest times the total.
Normalize $a,b$ to $0,\infty$ and one member of this component to
one. Along each edge the quotient of the two normalized coordinates
is a permutation of the available cross-ratio, hence a rational
function of it. Connectivity puts the entire component in the
generated field. For each remaining message on the smaller side,
pair it with $a$ and use the component as pool. The resulting
cross-ratio with three known coordinates recovers the fourth.
Use the now known smaller side as pool to recover the rest of
the larger side, pairing each with a known member of that side.
This proves generation.

Each available ratio is nonconstant since it vanishes at $x$
but its numerator is not identically zero. Its degree is at most
$2D$. Each strict enlargement by another ratio decreases the
index by a factor of at least two. Seven enlargements suffice
since $2D/128<2130441$, unless the whole field has been reached
earlier. In that case an index above $32h/37$ gives affine
descent by Sections 3 and 4 and the degree-$h$ classification by
the [clock proof](list-fibre-clocks.md). This proves the claim.
The observation leaves open how the resulting witnesses at the
different split sites constrain one another.

## Verification boundary

The bounds here are written proofs, with exact comparisons for the
subset and splitting counts in the accompanying program. The
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListProjectiveDescent.lean)
includes the scalar contact and off-diagonal inequalities and the
earlier subset comparisons. It does not formalize the full proof.
