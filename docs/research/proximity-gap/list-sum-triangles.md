# Can a different group law pay for the last hit?

Suppose that the rule for choosing 33 agreement labels is one
equation in a finite abelian group. This is a natural alternative to
prescribing their product. On a curve one can prescribe the class of
a sum of points. A group of order a few hundred charges about eight
bits for the constraint, leaving room for an enormous list. Might a
different law allow the last prediction to have fewer possible values?

There is a way of discovering the group on the labels using differences
of just three messages. Each difference remembers the two labels
shared by its endpoints outside a common core. The three differences
sum to zero. This turns a rule about *which sets are allowed* into
a fractional linear transformation on the actual field elements.
The permutations obtained this way need only be partially defined.
We recover the whole action from their overlaps.

## Results

Use a field of characteristic at least the BLS scalar prime and
work in its algebraic closure. Take at least 254 distinct labels $S$
from one of the following grids, in the indicated coordinates.

* The power labels are the 256th roots of unity.
* The reflection labels are $z+z^{-1}$ with $z^{512}=\epsilon$
  for one fixed $\epsilon\in\{1,-1\}$. There are 257 labels for
  $+1$ and 256 for $-1$. These are the
  [two reflection grids](list-projective-blocks.md) after scaling
  by a square root of the reflection constant.

Write $a_x$ for an injective labelling by a finite abelian group
$A$ of order $N\le379$. Fix $c\in A$. Suppose an arbitrary word
$w$ on $S$ admits **distinct** degree-at-most-31 polynomial messages
$f_T$ agreeing on every respective set
$$
 |T|=33,\qquad \sum_{x\in T} a_x=c. \tag{1}
$$

**Theorem.** The grid is the power grid, $N=256$, and for an
isomorphism $\chi:A\to\mu_{256}$ and a constant $b\in\mu_{256}$
we have $x=b\chi(a_x)$ on $S$. The word has the form
$$
 w(x)=g(x)+\lambda x^{32}+\nu/x,\qquad
 \deg g\le31,\qquad \lambda\nu\ne0.
$$
In particular at any missing power label, a palette of size $2^{22}$
can serve fewer than $B/10000$ degree-at-most-31 messages with 33
agreements on $S$, for every eligible prime. Here
$B=154095187621958656428822154526901524485$.

The classification of the labels uses much less than (1).
It suffices to have the triangles below for all but at most four
pair sums. The recovery of the word needs just **one connected
graph** of exchanges after the labels are identified. Over BLS
on 254 labels, the [ordinary-exchange theorem](list-exchange-cycles.md)
already excludes a palette overflow inside (1) with the triangle
hypothesis alone, even without the connected graph or a formula for
the word. The [overlapping sample proof](list-product-samples.md)
now gives that exclusion at **every eligible prime** for 254 or
255 labels under the same triangle hypothesis, since all these
selectors then have the same ordinary product.

This excludes a proposed construction. There is no inference here
that arbitrary lists admit such an abelian labelling.

## 1. Three sides give an involution

For $s\in A$ take the matching of unordered pairs $P=\{x,y\}$ of
distinct labels with $a_x+a_y=s$. The direction of a pair is the
point $(x+y,xy)$ in the affine plane. A triangle on three different
pairs $P,Q,R$ means that for some 29-set $I$ disjoint from them
we have three distinct messages for
$$
 I\cup P\cup Q,\qquad I\cup Q\cup R,\qquad I\cup R\cup P .
$$
Allow different cores for different triangles. The local hypothesis
for a sum is that there are two pairs $P,Q$ and every other pair
occurs in such a triangle with them. One may also grow the set of
pairs from those two by repeatedly adjoining the third vertex of
any triangle with two vertices already included.

To see why (1) supplies the hypothesis, put $r=|A[2]|$. The
doubling map has image size $N/r$. If this is at most four, discard
all sums in its image. For all other sums there are no fixed points
of $a\mapsto s-a$. Otherwise $r\le N/5$ and there are at least
$(508-N-r)/2\ge3$ pairs per sum by inclusion-exclusion.
Given any three pairs, choose 26 other labels. At least 222 remain
to give the last three labels of the core with the required sum.
In a subset of $m$ group elements there are at least $m(2m-N)$
ordered triples of any given sum. At most $3m$ have repetitions,
since specifying the repeated entry fixes the other one. This proves
existence even with the six forbidden labels.

In a triangle subtract successive messages cyclically and cancel
$L_I(Y)=\prod_{x\in I}(Y-x)$. Each difference before cancellation
uses its entire degree budget on the 31 shared labels. The three
quotients are nonzero multiples of the three monic quadratics
$$
 q_P(Y)=Y^2-(x+y)Y+xy .
$$
They sum to zero. Comparison of coefficients puts the three direction
points on a line. Two distinct pairs have distinct directions. Thus
every pair of the matching satisfies a common equation
$$
 Dxy+E(x+y)+F=0.
$$
Here $E^2-DF\ne0$. Indeed otherwise $(Dx+E)(Dy+E)=0$ and two
disjoint pairs would have to contain the same endpoint, with $D=0$
impossible since the line is nontrivial. Consequently
$$
 J_s(x)=\frac{-Ex-F}{Dx+E}
$$
is a projective involution realizing the matching. It is enough to
know this for pairs of distinct available labels.

## 2. Gluing the partial translations

Identify $S$ temporarily with its image in $A$ and denote the field
label of $a$ by $x_a$. For any $g\in A$, let
$D_g=\{a:a,a+g\in S\}$, of size at least $508-N\ge129$.
For sums $s$ where both maps exist, form
$J_{s+g}J_s$. Every input $a\in D_g$ has at least **244** choices
carrying $x_a$ to $x_{a+g}$. Choose $s$ so that $s-a\in S$,
excluding at most eight choices for missing maps and two for a
fixed point in either step.

For each such composition take its **full** domain of correctness
in $D_g$. If two domains have at least three common points, their
maps are identical and the domains coincide. Some domain $U$ has
at least 20 points by averaging. Fix any input $a\in D_g$. There
are at least $2\cdot244-379=109$ choices of $s$ correct both
there and at any particular point of $U$. Since $109|U|>2N$,
one choice correct at $a$ also works at three points of $U$.
Thus $a\in U$. We have obtained a single transformation $T_g$
on the projective line for every translation.

For $g,j\in A$, at least $3\cdot254-2N\ge4$ inputs have
$a,a+g,a+g+j$ all available. Therefore $T_jT_g=T_{g+j}$.
The action is faithful since a nonzero translation moves every
available pair of input and output labels.

For clarity, such an abelian subgroup of the projective linear group
must be cyclic at this size. Every nonidentity element is diagonalizable
with two distinct fixed points since its order is prime to the
characteristic. If one has order greater than two, commuting elements
preserve those points individually since swapping them inverts the
element. Thus the group acts by scalings in suitable coordinates.
A finite subgroup of the multiplicative group of a field is cyclic,
by counting the roots of the power equal to its exponent. If all
nonidentity elements have order two, the subgroup preserving the
two points individually has size at most two and index at most two,
impossible here.

It follows that $S$ lies on a projective image of $\mu_N$.
Indeed any one label lies off the fixed points because some
translation moves it. Its entire orbit has size $N$, and the
translations between available labels place all of them in this
orbit.

## 3. Distinguishing grids with missing labels

For a squarefree polynomial $P$ let its trace here mean
$P''(x)/P'(x)$ at a root. It equals twice the sum of $1/(x-u)$
over the other roots, by differentiating the product twice.

For the full power grid the trace is $255/x$. For the full reflection
grid, away from $\pm2$, it is
$$
 \epsilon\, x/(x^2-4).
$$
To check both signs directly set $x=z+z^{-1}$ and use
$z\partial_z$. Its square on functions of $x$ is
$(x^2-4)\partial_x^2+x\partial_x$. Write
$C(x)=z^{256}+z^{-256}$ and
$V(x)=(z^{256}-z^{-256})/(z-z^{-1})$. These are monic polynomials
of degrees 256 and 255 by the recurrence obtained by multiplying by
$x$. For the negative sign the vanisher is $C$, with
$(x^2-4)C''+xC'=256^2 C$. For the positive sign it is
$(x^2-4)V$. Differentiating the equation for $C$ and using
$C'=256V$ gives $(x^2-4)V''+3xV'=(256^2-1)V$.
Multiplication by $x^2-4$ adds $4x/(x^2-4)$ to the trace at
the ordinary roots. The listed roots are simple by counting the
inversion orbits on the two sets of 512 elements.

For the orbit above, the polynomial $Q$ with its finite roots is
proportional to $L_1^N-dL_2^N$ with independent linear forms and
$d\ne0$. These are affine expressions, so one can be constant.
At a finite root the trace is
$$
 (N-1)(L_1'/L_1+L_2'/L_2).
$$
Indeed after cancelling the equal values in the derivatives one
divides a difference of squares by a difference. The finite poles
are simple, with residue $N-1$, and lie outside the orbit. This
formula also covers an orbit containing infinity.

Let $P$ be the full grid vanisher and interpret both trace
expressions as rational functions $t_P,t_Q$. At the common
ordinary finite roots we have
$$
 t_P(x)-t_Q(x)
 =2\sum_{u\in Z(P)\setminus Z(Q)}\frac1{x-u}
 -2\sum_{u\in Z(Q)\setminus Z(P)}\frac1{x-u}.
$$
All root sets here are finite affine ones. There are at least 252
test points and at most $257+N-2\cdot254+4\le132$ possible poles.
The functions vanish at infinity, so after clearing the simple
poles we have a polynomial of degree at most 131. This proves an
identity. In the reflection case the residues $\epsilon/2$ at
the two ends cannot be obtained from integer residues of the
indicated sizes in this characteristic. On the power grid the
residue 255 at zero forces an orbit pole there. The orbit omits
zero, so there is no unmatched root there, and $N-1=255$. A
second finite orbit pole is impossible by the same comparison.
The action therefore fixes zero and infinity individually, proving
$x=b\chi(a_x)$ as asserted.

## 4. One connected set of exchanges recovers the word

The sum rule has become a fixed product $\prod T=d$.
For one available selector $T$ make a graph on $S\setminus T$.
Join $x,y$ if some deleted pair $P\subset T$ has product $xy$
and $T-P+\{x,y\}$ also occurs. As in the
[exchange argument](list-exchange-cycles.md#1-why-the-product-multiplicity-matters),
put
$$
 U(x)=x(w(x)-f_T(x))/L_T(x).
$$
The message difference is a nonzero multiple of $L_{T-P}$.
Writing $u$ for the sum of the two elements of $P$, division at
$x,y$ gives
$$
 (x+y-u)U(x)=(x+y-u)U(y)\ne0.
$$
The common factor cannot vanish since the new and old pairs are
disjoint and have equal product. Thus a connected graph forces
one nonzero value $\lambda$. The entire word, including $T$, is
then $f_T+\lambda L_T/Y$, proving the asserted formula with
$\nu=-\lambda d$.

Here is why the complete class always supplies such a selector.
Let $m=|S|\in\{254,255,256\}$. For any particular product at
least $q=m-129$ disjoint pairs are available, after losing at most
two fixed points and the missing labels. A uniform 30-set avoids
all these pairs with probability at most
$$
 \binom m{30}^{-1}\sum_{i=0}^{30}2^i\binom qi\binom{m-2q}{30-i}.
$$
It follows by summing the complementary probabilities that the
expected number of products seen exceeds 218. Choose a 30-set
with at least 219 products and extend it to the prescribed product
by three distinct remaining labels using the triple count of
Section 1. For each $x$ outside the resulting $T$ every one of
the 219 products supplies a different candidate neighbor. At most
$256-m+33+1$ are missing, in $T$, or equal to $x$. The remaining
degree exceeds half the number of vertices, so the graph is
connected.

Finally for **any** polynomial $f$ of degree at most 31 with
33 agreements, $Y(w-f)$ using the Laurent formula is $\lambda$
times a monic degree-33 locator. Its constant term fixes the
product. Each prediction at the missing label fixes one nonzero
locator value there. Rotation and the [uniform anchor theorem](list-uniform-anchor.md)
give at most
$$
 2^{22}U_{33}\le11526202168364231706787248338894848<B/10000
$$
such messages obeying the palette. In the BLS version without
connectivity, every exchange between selectors obeying (1)
preserves product once the action has been identified. This
contradicts the required positive mean of ordinary exchanges at
population $B$.

## Checks and limitations

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListSumTriangles.lean)
proves the coefficient relation, nonsingularity and partner
formula, the finite overlap lemma for partial translations and
the exchange cancellation. The [arithmetic replay](../../../scripts/probes/probe_list_sum_triangles.py)
checks the inequalities, product count and both signs of the trace
by independently summing reciprocal differences at BLS. The
field-independent trace proof and the assembly are written
arguments. Run the check with

~~~sh
python3 -B scripts/probes/probe_list_sum_triangles.py
~~~

The counting argument supplies a connected graph under a complete
sum rule. For an arbitrary subfamily one would need to prove
enough triangles or control the cost of avoiding them. Missing
labels and missing **selectors** have quite different effects.
