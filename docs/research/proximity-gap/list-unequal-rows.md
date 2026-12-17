# A stopping rule for arbitrary sizes of projective classes

## Statement

At eighth rate put $h=2^{22}$ and take a scalar list of at least
$$
 43\cdot10^{36}
$$
distinct messages of degree below $32h$ on an eligible coset
of size $256h$. Each agrees with one arbitrary word at
**at least $34h-1$ sites**. Scale to the multiplicative group
and work over the algebraic closure $K$.

Regard the predictions at a site as an ordered row, indexed by
the messages. Call two rows equivalent if applying a single
fractional linear transformation to every entry of one gives
the other. There is no condition on the received symbols.

**Theorem.** If the nonconstant rows occupy at most 256 equivalence
classes, then the entire list has a common representation
$$
 F=F_0+C(X)D(X)^q f_F(R(X)),\qquad
 \deg f_F\le q,\qquad \deg C+qh<32h,
$$
where $D$ is the denominator of $R$ and, in a suitable coordinate,
$$
 R=X^h\quad\text{or}\quad R=X^{h/2}+cX^{-h/2},
 \qquad c\in\mu_{512}.
$$
There is **no restriction on the sizes of the classes**. The same
statement applies to any sublist meeting the hypotheses, even if
all rows of the original list are inequivalent.

The price of dropping the size condition in the
[earlier theorem](list-mobius-rows.md) is that we assume exact
equivalence within the classes here. That theorem allows different
exception sets for different messages. Neither theorem establishes
a population bound on the resulting parameter lines. The
[three-outsider example](list-mobius-rows.md#6-three-extra-messages-can-destroy-the-pattern)
shows that the sublist qualification matters at this hit count.

## Why the second moment chooses when to stop

Fixing one hit fixes every prediction in its class. If all classes
had the same size we could count a fixed number of observations.
If the classes have different sizes the hits might be concentrated
in the small ones. Fixing a prescribed number of observations
then makes very little progress.

But the large classes we did not touch have a different use.
They provide many pairs of sites carrying the same configuration
of points of the projective line. The number of these pairs is
a sum of squares. An accidental coincidence between configurations
also has a quadratic cost, this time in the polynomial degree after
the fixed observations have been removed. **Stop when the pairs
outnumber the possible accidents.** The resulting family must
have a common rational parameter of high degree.

Two parts make this work numerically. A determinant counts the
accidents using every message simultaneously. Then one additional
local condition eliminates the multiplicity in a count of
nonaffine sections. To sum over all possible stopping times we
run exponential clocks backwards through the recursion. The
resulting estimate is a single integral with a product over the
classes. A bound on a function of one real variable handles all
partitions of the physical sites.

## 1. A small affine slice suffices

Suppose some sublist on an affine space of dimension $j$ contains
more than $2^j$ messages. Impose the relations defining the
original row equivalences on this space. The
[point at infinity argument](list-mobius-rows.md#3-returning-to-the-original-messages-through-one-direction)
gives a nonzero difference direction $H$ of degree below $32h$.
Indeed a finite intersection of quadrics in the space has at
most $2^j$ points. At infinity a genuinely nonaffine relation
between $x,y$ forces $H(x)H(y)=0$. Outside the zeros of $H$,
therefore, all the original rows are nonconstant and the
transformations are affine.

Here are the comparisons for the smaller population in this
note. There are at least $224h$ remaining sites and at most
256 affine directions. The [dimension and product argument](list-projective-blocks.md)
gives full affine dimension $r\ge29$. Otherwise writing
$a_i=(32\cdot256-224i)/(256-i)$, variable-site counting gives
$$
 M\le\prod_{i=0}^{27}\frac{256-a_i}{34-1/h-a_i}
 <43\cdot10^{36}.
$$
As in that argument, the formula bounds the common zero mass in
dimension $i+1$ by imposing $i$ more direction conditions. Sixfold
products give $r+5\min(q,2r-3)\le256$, hence $28\le q\le45$
for the degree on the primitive difference-ratio parameter line.
At most $q+1-r\le17$ excess parameter values can be identified
by the projection, since $2(q+2-r)\le q+1$. There are at most
273 parameter values.

Write $th$ for the parameter degree, $sh$ for its grid symmetry
order and $Lh$ for the retained site count. Then $L\ge224$,
$224/273\le t<32/28$, and
$$
 L^2/273\le Ls+W(t,s),\qquad
 W(t,s)=\frac{512}7(t-s)+34(t-s)^2. \tag{1}
$$
This is the [grid collision estimate](list-fibre-clocks.md#1-collisions-outside-the-symmetry-group).
Its proof still applies up to $t=32/28$, since the image degree
lower bound $256/(2t)$ exceeds five and the same characteristic
inequality holds. The normalized symmetry order is a power of two
and $t/s$ is an integer. For $s\le1/4$ compare at $L=224$,
$t=32/28$ and $s=0,1/4$ by convexity in $s$. Both comparisons
contradict (1), and increasing $L$ improves them. For $s=1/2$
only $t=1$ is possible and again (1) fails. Thus $s=t=1$.
The fixed field of the resulting group of rotations or of
rotations and reflections has the indicated generator, giving
the theorem by [parameter extraction](list-projective-blocks.md#2-find-the-hidden-parameter-and-count-its-distinct-values).

For the rest of the proof suppose the conclusion fails. Every
affine slice of dimension $j$ then contains at most $2^j$ members.

## 2. Five times the squared degree bounds accidental pairs

Consider any family of polynomials of degree at most $E$ with
nonconstant cross-ratio field $K(R_0)$. Subtract the first
polynomial and write the others as $f_i$. An equivalence of
two labelled rows at $x,y$ takes zero to zero, so
$$
 A f_i(x)+B f_i(y)+C f_i(x)f_i(y)=0\quad\text{for every }i,
 \qquad AB\ne0 .
$$
Conversely this equation with $AB\ne0$ gives such an equivalence.
If the denominator in the implied substitution vanished at an
entry, that entry would have to be zero and $B$ would vanish too.

**Pair bound.** At most $5E^2$ ordered pairs of distinct or
equal finite sites with an equivalence can lie off
$R_0(x)=R_0(y)$.

To see the degree directly write $v(x)=(1,x,\ldots,x^E)$.
Take the projective closure of the points
$$
 [A v(x),\ B v(y),\ C v(x)\otimes v(y)].
$$
Here $x,y$ are free and $[A:B:C]$ varies in the projective plane.
On the open set where the initial entries $A,B$ of the first
two blocks are nonzero, the point recovers both $x,y$ and
$[A:B:C]$. The displayed parametrization describes this open
set also in the closure, since its defining equalities hold after
inverting $AB$. Thus the dimension is four.

The Hilbert function in degree $l$ is
$$
 \sum_{a+b+c=l}(1+E(a+c))(1+E(b+c)).
$$
Indeed each summand uses the distinct monomial $A^aB^bC^c$,
and the full rectangle of powers of $x,y$ is attained independently.
The leading coefficient is $5E^2/24$, by summing the four
terms $ab,ac,bc,c^2$, giving projective degree $5E^2$.

The equations for the $f_i$ are linear sections of this variety.
The sum of degrees of the distinct irreducible components of
the section is at most $5E^2$. Intersect by one hyperplane at a
time, keeping any contained components and applying the degree
bound to the others. Every component meeting $AB\ne0$ on which
both $x,y$ vary has equal cross-ratios generically. Hence
$R_0(x)=R_0(y)$ identically there. A component on which just
one varies would identify a generic row of distinct entries
with a fixed row, forcing constant cross-ratios. Each remaining
component gives at most one pair, proving the bound. In particular,
a row with coincident anchors has not been discarded from the count.

## 3. The cost of a terminal family

Start by fixing all constant sites, then fix whole equivalence
classes in any order. A survivor is a member with the prescribed
values. The still available classes have masses $b_i$ in units
of $h$, with
$$
 \sum b_i=224+e,\qquad S=\sum b_i^2 .
$$
The fixed sites have mass $32-e$. If $e\le0$ there is at most
one survivor. Otherwise subtract one survivor and divide by
the fixed-site vanisher. The degree is at most $E=eh-1$ and
the required hit count is at least $(e+2)h-1$ on the remaining
sites. The transformations between remaining sites are still
fractional linear.

**Stopping rule.** Whenever
$$
 S\ge5e^2+112+e/2,\qquad e>0,
$$
the population is at most
$$
 K(e)=270+2\cdot4^e . \tag{2}
$$
We can assume at least four survivors and $E>0$, since at
degree zero at most 128 messages can qualify.

If the cross-ratio field is nonconstant, write $d=th$ for its
index. Suppose $t<1$. By Section 2 and (1), counting also
the diagonal, we would have
$$
 S\le5E^2/h^2+(224+e)s+W(t,s)<5e^2+112+e/2
$$
where the last strict inequality uses the degree slack.
Indeed $s=1/2$ forces $t=1/2$. For smaller $s$ one has
$s\le1/4$ and $t\le1-s$ by divisibility. Compare the convex
quadratic $(224+e)s+W(1-s,s)$ to $(224+e)/2$ at $s=0,1/4$
and $e=0$. Increasing $e$ only helps. Thus $d\ge h$.
If the field is constant we may simply take the parameter $X^h$.

Apply [projective descent](list-projective-descent.md) to
this parameter. If ordinary difference ratios descend as well,
the affine dimension is at most $1+\lfloor E/d\rfloor$ and
Section 1 suffices. If the moving pole has exactly two conjugates
then the [sign argument](list-pole-conjugates.md#4-two-poles-give-a-choice-of-signs)
bounds the size by $2^{1+\lfloor2E/d\rfloor}$.

For at least three conjugates use the
[weighted test count](list-pole-conjugates.md#3-a-smaller-subset-count-for-three-or-more-poles)
with $r=\lceil3e\rceil\le96$ tests, padding with unused tests.
The population is bounded by the sum of $1+2k_i-3q_i$,
where $q_i$ is the signed level and $k_i$ the number of tests
passed by member $i$. The levels have common parity and two
different members of level $q$ have total contact $q$.

Here is the extra saving. Use **$q+1$ tests** instead of $q$.
A subset of $q+1$ distinct tests can be passed by at most one
member of level $q$, since at any place the deepest shared test
costs at least one contact per shared test there. When $k\le q$
the payment $1+2k-3q$ is nonpositive except at $q=k=0$.
This exception costs at most 128 by the zero-level theorem
since $((224+e)h)/(2h)\le128$. One possible negative level
costs at most $1+4r$. Thus the total cost is at most
$$
 129+4r+
 \max_{\epsilon=0,1}
 \sum_{\substack{0\le q<r\\q\equiv\epsilon\bmod 2}}
 \binom r{q+1}\max_{q<k\le r}
 \frac{(1+2k-3q)_+}{\binom k{q+1}} . \tag{3}
$$
The [replay](../../../scripts/probes/probe_list_unequal_rows.py)
checks for each integer $1\le r\le96$ that this is at most
$270+2\cdot4^{(r-1)/3}$ by cubing after subtracting 270.
This proves (2).

## 4. Unrolling the count without choosing a fixed number of classes

Discard the constant classes from the start. Let $P$ be the set of
remaining classes, of size at most 256, and use masses $b_i>0$.
If the root of the recursion is terminal, (2) or the single
survivor bound already contradicts the population hypothesis.

At a node with remaining classes $J$ and residual mass
$e=\sum_{i\in J}b_i-224$, let $U(J)$ bound the population
uniformly over all fixed values. For nonterminal nodes take
$$
 U(J)=\frac{\sum_{i\in J} b_i U(J\setminus\{i\})}{e+2-1/h}.
$$
This works by counting hits. Each remaining physical site can
be hit by at most the child bound for its class, even when the
points of the class impose different predictions. At terminal
nodes we can use $K(e)$ also for $e\le0$.

Every nonterminal node satisfies
$$
 4< e\le32,\qquad S_J=\sum_{i\in J}b_i^2<T(e)=5e^2+112+e/2,
$$
since $256S_J\ge(224+e)^2$. Replacing the denominator of each
recursion step by $e+2$ costs at most the overall multiplicative
factor
$$
 \eta=(2h/(2h-1))^{256}
$$
on expanding the recursion, since the factors are nonnegative and
no path has more than 256 steps.

Group paths by their last nonterminal node $J$. Write $I=P\setminus J$.
For a fixed order of removing $I$, the factor through those
removals, **before the last step to a terminal child**, is the
product of the removed masses divided successively by $e+2$
plus the mass yet to be removed from $I$. Summed over all
orders it equals
$$
 (e+2)\int_0^\infty e^{-(e+2)t}
               \prod_{i\in I}(1-e^{-b_i t})\,dt .
$$
Indeed give each $i\in I$ an independent exponential time with
rate $b_i$, and one additional clock rate $e+2$. The product
for the order is the probability of that order followed by
the extra clock, by integration of exponential densities and
memorylessness. Conditioning instead on the time of that
clock gives the integral. Including orders that would have
stopped earlier only enlarges the answer.

The factor $e+2$ cancels the denominator of the last step.
Allow all remaining classes as possible last steps, each with
the **terminal price** whether or not it would actually stop.
The only genuine paths counted here are those stopping on that
step. Thus the last numerator is bounded by
$$
 \sum_{i\in J}b_iK(e-b_i)
 \le 256\cdot270+136\cdot4^e=:C(e),
$$
using $\sum b_i\le256$, $|J|\le256$ and
$\sup_{b\ge0}b4^{-b}=1/(\exp(1)\log4)$. We have proved
$$
 \frac M\eta\le\int_0^\infty
 \sum_{\substack{J\subseteq P,\ 4<e\le32\\ S_J<T(e)}}
 C(e)e^{-(e+2)t}\prod_{i\notin J}(1-e^{-b_i t})\,dt . \tag{4}
$$
The use of $e$ for residual mass in these formulas is separate
from the base of the exponential function.

## 5. One variable bounds the entire product

Split the residual mass into the intervals with endpoints
$$
 4,\ 5.5,\ 6.5,\ 7.5,\ 9,\ 10.5,\ 12,\ 14,\ 17,\ 21,\ 26,\ 32 .
$$
Counting a common endpoint twice is harmless. Fix one interval
$[l,r]$. To bound its integrand allow the exponential decay in
(4) to be evaluated at $t$ and the factors in the product at
$w\ge t$. Put $p_w(b)=1-\exp(-wb)$ and $p_\infty(b)=1$.

For arbitrary real $y$ and positive $z,u$ choose an upper bound
$$
 H\ge\sup_{b\ge0}\left[
 e^{-ub}p_w(b)+\exp((y-u)b-zb^2)\right].
$$
For each term multiply by
$$
 \exp\left(\sum_{i\in J}(yb_i-zb_i^2)
              -y(224+e)+zT(e)\right)\ge1.
$$
Take the maximum of the factors depending on $e$ outside the sum
and include all subsets in what remains. The sum is now the
product of $p_w(b_i)+\exp(yb_i-zb_i^2)$ over $i\in P$.
Since $H\ge1$ and $\sum_{i\in P}b_i\le256$, the result is bounded by
$$
 V(t,w)=H^{256}\max_{e\in\{l,r\}} C(e)
 \exp\left(256u-(e+2)t-y(224+e)+zT(e)\right). \tag{5}
$$
The two endpoints suffice because this is the sum of two
exponentials of convex quadratics as a function of $e$.

Here is how to integrate finitely many such bounds. Up through
time $0.80$ use the three rectangles with boundaries
$0,0.50,0.65,0.80$, taking $t$ at the left and $w$ at the right.
From time six onwards use $V(6,\infty)/(2+l)$ for the integral
by retaining exponential decay at rate at least $2+l$.
For intervening intervals $[a,b]$ the bound is
$$
 \frac{b-a}{2}\exp\left(32((b-a)/a)^2\right)
       [V(a,a)+V(b,b)] . \tag{6}
$$
Indeed each logarithm of a nonzero summand in (4) has second
derivative at least $-256/a^2$ there. For a single class of
mass $v>0$ the second derivative of its log arrival probability
is $-v^2/(4\sinh^2(vt/2))\ge-1/t^2$. Add a quadratic of
second derivative $256/a^2$, interpolate by the chord, and
subtract the quadratic again. The maximum excess over the
original chord is $32(b-a)^2/a^2$. Exponentiating and bounding
the weighted geometric mean by its arithmetic mean proves (6)
after summing and integrating. The endpoint certificates can
use different parameters, since this interpolation is applied
to the actual summands first.

## 6. Reproducible verification

The [parameter table](../../../scripts/probes/list_unequal_rows_dual.txt)
uses one block per residual interval in order. Each row gives
$10^7(y,z,u)$ as integers. Within each block the first three
lines are for the rectangles, then one for each time in the
following list divided by 100, then one for the infinite tail.
$$
 80,93,105,117,130,145,161,179,199,221,246,274,305,340,380,425,475,530,600.
$$
The parameters were found by numerical minimization of upper
bounds in (5) on a sampled grid. Optimality is unnecessary.
The [checker](../../../scripts/probes/probe_list_unequal_rows.py)
uses integer arithmetic and rational comparisons throughout.
It verifies the parameters against the entire continuous problem.

For clarity, write $P_*=\exp((y-u)_+^2/(4z))$. For $b\ge8/u$
use $e^{-8}+P_*$. Through $8/u$ evaluate on a mesh of size
$\Delta=1/160$, extending through the first point at or beyond
the endpoint. For the quantity defining $H$, a lower bound on
the second derivative is $-(u+w)^2-2zP_*$ for finite $w$ and
$-2zP_*$ for infinite $w$. This follows by differentiating the
two terms, discarding the positive part of each second derivative.
Add the magnitude of this bound times $\Delta^2/8$ to the mesh
maximum by the same chord estimate.

To evaluate exponentials the replay uses
$$
 (1+x/2^{80})^{2^{80}}\le\exp(x)
 \le(1-x/2^{80})^{-2^{80}}
$$
for $|x|<2^{80}$, rounding outwards in units of $10^{-45}$
at every squaring. For the upper bound on large negative
exponents use the reciprocal of a positive lower bound.
On the mesh the first two exponential sequences are geometric.
The quadratic exponential has successive ratios forming a
geometric sequence of ratio $\exp(-2z\Delta^2)$. The factor
subtracted from one uses a lower bound. All other factors in
these products use upper bounds.

The resulting bound on the integral in (4), with each interval
contribution rounded up, is
$$
 42866303347764600820541986488142603862 .
$$
Even after multiplying by $\eta$ this is below $43\cdot10^{36}$.
This contradiction proves the theorem.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListUnequalRows.lean)
checks finite subset packing and scalar inequalities used in the
argument. The geometric degree calculation, stopping-time identity
and analytic estimates are written proofs. The rational certificate
is checked by the program, outside Lean.

## 7. A test on 1,536 messages without a supplied partition

One can ask whether a particular small sample looks organized
without requiring any of its classes to work elsewhere. Let the
whole scalar list now have size $M$ at least the minimum budget
$B=154095187621958656428822154526901524485$. Keep the same
agreement threshold $34h-1$. Sample 1,536 distinct messages
uniformly without replacement. Write $P$ for the probability
that the **sample's** nonconstant rows occupy at most 256
equivalence classes. Let $\alpha$ be the largest fraction of
the original list on any one affine line over any of the 513
fields $K(R)$ in the theorem, viewing $K(X)$ as a vector space
over that field.

Then
$$
 P\le513\alpha^{1534}+2^{-202}.
$$
In particular
$$
 P\ge2^{-128}\quad\Longrightarrow\quad
 P\le\alpha^{1536}+2^{-201},\qquad \alpha>0.94387 .
$$
The test may use a different partition and different
transformations on every sample.

**A small obstruction.** Call a sample classified if it lies
on one of these lines. An unclassified sample has an unclassified
four-element subset. Choose two messages as origin and unit.
Some normalized difference is outside $K(X^h)$. It can belong
to at most one of the reflection fields. Indeed, in the variable
$u=X^{h/2}$ two different reflections generate a nontrivial
rotation of power-of-two order and hence the sign change.
Their common invariants therefore lie in $K(u^2)$. If one
candidate remains, one more message excludes it. Pad to four
if necessary.

**Counting changes.** Expose a passing sample in sequence.
Each prefix passes, since restricting rows can only merge
classes or make them constant. Include the constant class if
present. For each class count the number of distinct symbols
in its rows capped at three. Sum these counts over classes.
The result starts at one and never exceeds $3\cdot256+1$.
A split increases it, as does a new distinct value in a row
previously having fewer than three. Thus at most 768 arrivals
increase the sum.

At any passing prefix choose one representative site per class
and maps sending its row to each other row of the class. Complete
the maps arbitrarily when there are fewer than three distinct
values. Every arrival leaving the sum unchanged must satisfy
all these maps. In a class with three values the old maps are
unique, and in a smaller class no new symbol was introduced.
In particular the constant class, if present, stays constant.
All such possible arrivals **together** with the prefix form
a family having at most 256 nonconstant classes.

Put an unclassified four-message obstruction first. At every
subsequent passing prefix the family of unchanged arrivals with
the prefix must have fewer than $43\cdot10^{36}$ messages by
the theorem, since it contains the obstruction. Conditional on
the past the chance of an unchanged arrival is at most $7/25$,
using $43\cdot10^{36}/B<7/25$ and subtracting the exposed
prefix in numerator and denominator. After failure of the test
count no further unchanged arrivals. The total is dominated
by a binomial of parameters $1532,7/25$, by coupling each
conditional trial with an independent uniform random variable.

For each choice of four positions, exposing those positions
first preserves the uniform sampling law. A union bound over
the positions therefore gives probability at most
$$
 \binom{1536}4
 \sum_{j=764}^{1532}\binom{1532}j
     (7/25)^j(18/25)^{1532-j}<2^{-202}
$$
of passing without classification. The first two sampled messages
determine at most one line per field, giving the first bound
by counting the other 1,534 messages.

If $P\ge2^{-128}$ this already gives $\alpha>0.93$.
Distinct candidate lines intersect on fewer than $2^{67}$
qualifying messages. For different fields use two common
messages as origin and unit if available. The field of
intersection is either constant or has index at least $2h$
by the tower law. Apply the [interpolation bound](list-overlap.md#intersections-and-punctures)
with the one-site loss, giving at most
$\prod_{j=0}^{15}(224+2j)/(2+2j-1/h)<2^{67}$.
For the same field distinct lines meet in at most one point.
Thus every competitor to a largest line has fraction below
$0.08$. The probability of lying on the largest line is at most
$\alpha^{1536}$, while conditional on the first two messages
all competing lines together cost at most $513(0.08)^{1534}$.
This proves the sharper estimate.

The missing step is considerable. No such lower bound on $P$
has been deduced from the number of hits. Nor would a dominant
line alone settle the scalar problem on that line.
