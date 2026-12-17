# A single received pair behind the labelled masks

A bad challenge has two requirements. Its folded word must be
interpolable on a large set, and the two rows must fail joint
interpolation there. Keeping the first condition leaves a vector
space of possible received pairs. The second removes subspaces
from it. If we force one more agreement, we might enter one of
those forbidden subspaces.

The central observation is that **a failed attempt itself
certifies how many opportunities the same label has elsewhere**.
When a label becomes joint, look at the sites still missing
from its enlarged mask. If too few remain, every message is
forced to be a fold of the same polynomial pair. Since every
site is used twice, both received rows are global codewords.
This is impossible along a genuinely independent pencil of
received pairs. And every remaining miss is an agreement gained
at another point of that pencil.

Using this count one can reduce the unrestricted BLS half-rate
MCA problem to families with a **unique compatible pair modulo
scaling and addition of codewords**, at the cost of changing the
objective to a weighted sum. The earlier [reciprocal score](mca-score-potential.md)
handles one new common zero. Here we combine *all* the
specializations in a projective line, and the price one must
recover depends on the agreement surplus alone. That is the
reason for the different objective. I do not know a priority
result for this combination.

## 1. What the reduction gives

Let $n=2^{30}$, $k=n/2$, $p$ the BLS scalar prime,
$M=\lfloor p/2^{128}\rfloor+1$, and $A$ either 553,650,579 or
553,650,580. Put $J=A-k$ and
$$
              r=1+1/J,\qquad w(s)=r^{s-A}.
$$
Use the Reed–Solomon code $C$ on any $n$ distinct elements of
$F=\mathbb F_p$. For a received pair $(u,v)$, distinct labels
$t_i$ and chosen messages $f_i\in C$, let
$$
  S_i=\{x:f_i(x)=u(x)+t_i v(x)\},\qquad s_i=|S_i|.
$$
Require $s_i\ge A$ and no pair of codewords fitting both rows
on $S_i$. Enlarging a genuine witness to its full mask respects
these requirements.

**Theorem.** Suppose $M$ such labels exist. There is a second
family, possibly with different received words and messages,
with the following properties.

* Its labels are a subset of the original ones. Each retained
  score is at least the original score. The sum of $w(s_i)$
  is at least the original sum, hence at least $M$.
* It has more than **700,432,074,390,313,974,382,113,372,370,313**
  labels. Each site lies in at least two masks.
* Define the compatibility space on the retained data by
  $$
     Y=\{(b,c)\in (F^G)^2 :
        (b+t_i c)|_{S_i}\in C|_{S_i}\ \text{for every }i\}.
  $$
  It satisfies
  $$
                     Y=C^2\oplus F(u,v).                         \tag{1}
  $$
  This tests all compatible pairs, including those which
  fail the nonjointness test on some or all masks. The masks
  and challenges are fixed when testing (1).
* The common homogeneous factor of the messages after subtracting
  a secant in the challenge variable is precisely the locator
  of the common agreements, up to a scalar.

One may also maximize the weight over arbitrary sets of at most
$M$ labels. Whenever the hypothesis holds, every such maximizer
satisfies the size and structural conclusions. This second
version admits the additional simultaneous projections in
Section 6.

Thus to prove safety it suffices to bound the weight strictly
below $M$ for families satisfying (1), the score lower bound,
the size interval and the other structural conclusions.
This is a one-way implication. The label count itself need not
be preserved. A single extra hit at the minimum score raises
the weight by less than $6\cdot10^{-8}$.

## 2. Preparing the masks

Choose a maximum of the stated weight over subsets of the
original labels with their original scores as individual
lower bounds. There are finitely many choices. Section 5 shows
that the weight forces the asserted population size, independently
of maximality. In particular there are more than $n$ labels.

We explain why every site is hit twice. At any site where all
the values $f_i(x)$ depend affinely on $t_i$, the full family
must agree with this affine record. This is exactly the
[exceptional zero argument](mca-orbit-swaps.md#4-removing-exceptional-zeros-with-a-secant)
at index one. Subtract an affine interpolation through two
messages and remove the homogeneous gcd. At every exceptional
zero replace its single possible beneficiary by a secant through
that label and another label, avoiding the unique slope which
might give a joint explanation there. The simultaneous multiplier
restores the physical degrees. The argument only improves scores
and so applies to this maximum. The entire tuple cannot have
been affine, since on a single affine line each genuine label
would require a separate site.

At all other sites the points $(t_i,f_i(x))$ are noncollinear.
At a site hit by exactly one label $i$, its other hits number
at least $k$, so at most one degree-below-$k$ slope interpolates
the direction row on those other hits. Choose a secant through
$i$ and a different point avoiding that slope at $x$. Use its
intercept and slope as the new record there. Label $i$ stays
genuine, the other point gains a hit, and there is no loss.
If no label hit the site, any secant adds two hits. Both
contradict maximality. At least one miss exists somewhere,
since two labels hitting the whole grid would interpolate
both rows globally.

## 3. The projective line argument

This part works for any linear code whose codewords are
determined by any $k$ coordinates. Suppose $(b,c)\in Y$ is
independent of $(u,v)$ modulo $C^2$. For each $i$ let $g_i$
be the unique codeword fitting $b+t_i c$ on $S_i$. Consider
the following received pairs and messages for $a\in F$.
$$
          (b+a u,c+a v),\qquad g_i+a f_i .
$$
None of the pairs lies in $C^2$. The omitted direction at
infinity is our starting example. Let $U_i(a)$ be the new
full hit set and $h_i(a)=|U_i(a)|-s_i$.

Every old hit remains a hit. At an old miss the new discrepancy
is affine in $a$ with nonzero slope. It vanishes exactly once.
Consequently
$$
                       \sum_a h_i(a)=n-s_i.                     \tag{2}
$$
At each $a$ discard exactly those labels admitting a joint fit
on the enlarged set $U_i(a)$. A label can be discarded at most
once. Indeed, subtracting two such explanations on $S_i$ and
dividing by the nonzero parameter difference would explain
$(u,v)$ jointly there.

**Payment for a deletion.** Suppose label $i$ is discarded at
$a$. Let $(P,Q)$ be the joint codeword pair on $U_i(a)$.
If its complement has size at most $J$, every other original
mask meets $U_i(a)$ in at least $A-J=k$ sites. Therefore
$$
                    g_l+a f_l=P+t_l Q
$$
globally for every $l$, by uniqueness. At every grid point
two distinct labels hit, so the two received values are
$P(x),Q(x)$ by solving two scalar equations. This contradicts
independence. We conclude from (2) that
$$
               \sum_{a'\ne a}h_i(a')=n-|U_i(a)|\ge J+1.         \tag{3}
$$
It is essential here to test jointness *after* adding the hits.

Keeping a label which gained $h$ hits increases its weight by
$w(s_i)(r^h-1)\ge w(s_i)h/J$, by Bernoulli's inequality.
Summed over the entire line, a label discarded once contributes
at least
$$
                  w(s_i)((J+1)/J-1)>0.
$$
A label never discarded contributes nonnegatively, strictly
if it had a miss. There is at least one miss. Interchanging
the sums now gives a parameter that strictly improves the
maximum. This proves (1).

The effect of changing the potential is visible in (3).
For a single new blank one can use the entire number of misses
to price a loss. Along a pencil many misses can lead to the
very point at which the label is discarded. The uniform lower
bound on the remaining number is $J+1$, independent of $s_i$.
A constant *relative* marginal price handles precisely this case.

## 4. Consequences for the message space

In particular, the only scalar rows independently interpolable
on every mask are global codewords. Otherwise put that row
in the first component and zero in the second. The second
received row cannot be a global codeword by nonjointness, so
this contradicts (1).

The [two-shift rank formula](mca-shift-rank.md#1-statement)
now has $y=1$. For $n=2k$, writing $L_i$ for the locator of
the missing sites, the simultaneous checks
$$
       (P,t_iP),\qquad P=X^jL_i,\quad 0\le j<s_i-k
$$
span a hyperplane of dimension $n-1$ in $F[X]_{<k}^2$.
This follows immediately by taking annihilators using the
usual Lagrange weights. Moreover for **every** choice of
polynomials $g_i$ of degree at most $k-1-j$, with
$0\le j\le k-1$, there are shifts $U,H$ of that same degree
bound such that all products $(g_i+U+t_iH)P$ span
$F[X]_{\le n-j-2}$. The generic rank formula applies since
$y-c\le1$ and $p>kn$.

For the gcd assertion, let $Z$ locate the common hits and write
the residual messages after subtracting the secant as $H q_i$.
All grid zeros of the homogeneous gcd $H$ are common hits by
Section 2. If $\deg H>\deg Z$, divide the residual rows on
regular sites by $H$ and remultiply the normalized data by
$Z$ or by $XZ$. Set both pairs to zero at common hits. The
two pairs are compatible, since $Zq_i$ and $XZq_i$ are within
the degree limit. Their classes modulo $C^2$ are independent.
Indeed if a nontrivial combination were global, the messages
in that combination would be affine in $t_i$ by uniqueness on
each mask. The two zero messages used to define the secant
force the whole affine family to be zero, impossible for a
nonzero $q_i$ times a nonzero polynomial. This contradicts (1).

## 5. Bounding the price of high scores

Here is a self-contained count apart from standard polynomial
interpolation and [plane Bézout](https://sites.lsa.umich.edu/idolga-new/wp-content/uploads/sites/1467/2024/08/631-2013.pdf#page=51).
It concerns *any* received pair on this grid. Set
$$
    T=760000000,\quad d=k-1,\quad m=295,\quad b=417,\quad H=41679.
$$
There are at most
$$
                   nH+(4k+1)H^2=3730522439072523105               \tag{4}
$$
distinct genuine challenges scoring at least $T$.

Take a nonzero polynomial $Q(X,t,Y)$ with monomials
$X^l t^aY^j$ satisfying $j\le b$, $a+j\le H$, $l+dj<mT$.
Impose at every site $x$ that
$$
            Q(x+Z,t,u(x)+tv(x)+ZW)=0\bmod Z^m
$$
as a polynomial identity in $t,W$. There are
$\sum_{j=0}^b(H+1-j)(mT-dj)$ coefficients and at most
$n\sum_{j=0}^{m-1}(H+1-j)(m-j)$ constraints, since $W^j$ first
occurs with $Z^j$ and has coefficient of degree at most $H-j$
in $t$. The difference is 29,185,267,615. Every message
of score at least $T$ therefore satisfies $Q(X,t_i,f_i(X))=0$
by multiplicities and degree.

Factor over $F(X)$ in $t,Y$. Consider an irreducible factor
$P$ of total degree $D$ containing some of the points
$(t_i,f_i(X))$. A factor in $t$ alone accounts for at most $D$
labels. Otherwise $P_Y\ne0$ since $D<p$. At most $D(D-1)$
points have $P_Y=0$ by Bézout. The coprime intersections here
remain proper over the algebraic closure. For example, a common
factor involving $Y$ would force the resultant in $Y$ to vanish
already over $F(X)$.

For the remaining points take the actual intersection of their
masks, of size $h$. If $h\ge k$, interpolate the two rows on
any $k$ of these sites. The messages lie on a single affine
line, so genuineness limits their number to $n$. If $h<k$,
interpolate on the $h$ common sites, subtract this affine pair
and divide by their locator. This leaves messages of degree
below $l=k-h$, at least $T-h$ hits each, and **no common hit**
on the $n-h$ remaining sites. The change in $Y$ is invertible
affine over $F(X)$, depending affinely on $t$. It preserves
irreducibility, total degree and the nonvanishing of the partial
in $Y$. Keep the notation $P$ in these new coordinates.

Differentiate with $t$ constant using the operator
$$
        \partial_X-\frac{P_X}{P_Y}\partial_Y .
$$
The $j$th derivative of a shortened message, $j\ge1$, is the
evaluation of $B_j/P_Y^{2j-1}$ where
$\deg_{t,Y} B_j\le(2j-1)D$. Start with $B_1=-P_X$.
Differentiating the fraction and clearing two more powers of
$P_Y$ increases the numerator degree by at most $2D$.
Expand at $X$ with increment $x-X$ through order $l-1$,
subtract the new affine record at $x$, and clear the common
denominator $P_Y^{\max(0,2l-3)}$. Since $p>k$, the Taylor
expansion is exact. Each hit is therefore tested by a polynomial
of degree at most $2lD$. At least one remaining label misses
this site, so the test is coprime to $P$. By Bézout at most
$2lD^2$ points hit. Counting incidences bounds the population
by
$$
        2D^2 \frac{(k-h)(n-h)}{T-h}
                \le 2D^2\frac{kn}{T}<4kD^2 .
$$
Here $(k-h)/(T-h)\le k/T$. Including the singular points and
summing over factors proves (4), since $\sum D\le H$.

Finally the smaller $A$ has $J=16,779,667$. For either score,
$$
 w(n)\le \exp((n-A)/J)<2^{45},\qquad
 w(T)\le \exp((T-A)/J)<220000.
$$
The exponents are at most $31$ and $123/10$ respectively.
Using $\exp(1)<2.718282$ suffices. So if $l_0$ retained labels
have score below $T$, then
$$
      M\le 3730522439072523105\cdot 2^{45}+220000\,l_0 .
$$
This gives the stated lower bound even on $l_0$ alone.

## 6. A geometric test when the labels may move

In the version maximizing over arbitrary labels let
$\mathcal X$ be the [space of rows](mca-moving-labels.md#1-what-is-being-maximized)
modulo $C$ which, on each mask modulo local codewords, lie in
the one-dimensional direction of the original rows. Write
$R=\dim\mathcal X$. The coefficient of this restriction is a
functional $c_i\in\mathcal X^*$, well-defined up to a nonzero
factor at each $i$. The $c_i$ span by scalar rigidity. Let
$V\subseteq F^I$ consist of $(c_i(b))_i$ as $b$ ranges over
$\mathcal X$. Thus $\dim V=R$.

For **every** $a,b\in V$ for which $[a_i:b_i]$ are all defined
and pairwise distinct, coordinatewise multiplication satisfies
$$
                      \dim(aV+bV)=2R-1.                         \tag{5}
$$
Indeed, after an invertible change of the pair assume all $b_i$
are nonzero. This is possible since there are fewer than $p$
points. The corresponding rows give a new pencil at labels
$-a_i/b_i$, genuine on the old masks. There can be no extra
hits by maximality, and this new family is itself a maximum.
Thus (1) applies. A relation $bc-ad=0$ for $c,d\in V$ is just
another compatible pencil. Its rows modulo codewords must
be a common scalar times the selected ones. The kernel has
dimension one, proving (5).

For example a rational normal curve of degree $R-1\ge2$ over
$F$ cannot carry all the label points. More generally suppose
the points are images of distinct parameters $z_i$ under a
base-point-free linear system $U$ of dimension $R$ on the
projective line of degree $e$. Take all $z_i$ finite by a change
of coordinate over $F$. Put
$$
                         B=\{P\in U:zP\in U\}
$$
in affine notation. Then $\dim B\ge 2R-e-2$ by intersecting
$U$ and $zU$ in degree at most $e+1$. If $e\le 2R-4$, some
selected parameter must be a common zero of $B$. Otherwise
choose $P\in B$ nonzero at all parameters by finite avoidance.
The rows $P,zP$ separate the points. Each $Q\in B$ gives a
relation by using $Q,zQ$ instead, contrary to (5). Evaluation
on the selected parameters is injective on $U$ since the
points span. The coordinate scalings of the $c_i$ cancel
from the relations. For the complete system there is no
common zero, giving the rational normal curve exclusion.

## 7. Verification and remaining problem

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaUniquePair.lean)
proves the pencil argument including the at-most-one loss, the
extension from double coverage, the partition of misses,
the weight inequality and the conclusion for compatible pairs
under the indicated maximality comparison. It checks the
interpolation dimension arithmetic and weight conversion.
The preparation of the extremum, the high-score curve count
and the geometric consequences are written arguments. The
[prior degree filtration](mca-label-filtration.md#where-the-idea-came-from)
explains the simultaneous interpolation motivation.

The theorem rules out any essential use of extra compatible
directions at a weighted maximum with fixed labelled masks.
It leaves the maximal weight of the families satisfying (1)
undetermined. In particular a single compatible direction
does not imply that the physical evaluation sites form groups,
or that the projected messages come from a power map.
