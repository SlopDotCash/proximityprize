# Fixed-word prolongation and a sharp product family

This addresses [#4779](https://github.com/SlopDotCash/proximityprize/issues/4779).
There are three results. The [diagonal rank sum](locator-product-rank.md) admits
an effective strengthening. For the triple-product example it gives the exact
list size, with a formula for **every** depth. Applying the same bound to the
two children of a generic secant contraction fails, already at four sites.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedWordProlongation.lean)
checks the common-word recurrence and the projected dimension inequality
given ambient subspaces and short separating sets. The cutoff construction,
stabilization, product calculation and counterexample are written proofs.

## The projected sum

Work over any field. On an injective grid of size $n$, choose $A\ge k\ge1$
marked agreements of each distinct degree-below-$k$ message $f_i$ with $y$.
Write $e=n-A$, $L_i$ for the monic locator of the complement, $V$ for
their span and $m=\dim V$. A message translation must also translate $y$.
Let $U$ contain the resulting messages and put $r=\dim U$.
Taking coefficients in a rational function field packs a finite number of
coordinates, since a polynomial in the packing parameter is zero exactly
when all its coefficients vanish. This preserves distinctness and all hits.

Let $C_j$ consist of symmetric tensors in $U^{\otimes j}\otimes V$. View
these as polynomials in $j$ message variables and a locator variable $T$.
The operator $\delta_j$ identifies one message slot with $T$ and evaluates
$T$ on the grid. Put $\delta_0=0$. The operator $H_j$ evaluates $T$ on
the grid and multiplies there by $y$. Set $W_a^{(b)}$ equal to the
projection onto $T_a$ of the following linear system in $T_j\in C_j$.

$$
\delta_a T_a=0,\qquad \delta_{j+1}T_{j+1}=H_jT_j
\quad(a\le j<a+b).
$$

For arbitrary depths $b_a$, even when $a+b_a\ge m$,

$$
 \#\{f_i\}\le \sum_{a=0}^{m-1}\dim W_a^{(b_a)}.
$$

Indeed the tensors $\sum_i c_i f_i^{\otimes j}\otimes L_i$ satisfy
all the recurrences since $f_iL_i=yL_i$ on the grid. Restrict $c$ to
those killing every degree below $a$. The kernel of its degree-$a$
map is the next such subspace. Rank-nullity telescopes.

For the last kernel, fix $i$. On its actual misses the evaluations on $V$
annihilate the nonzero $L_i$. Choose at most $m-1$ such sites spanning
these evaluations. Each $j\ne i$ has a marked hit among the actual misses of $i$,
since $A$ shared hits force equality. Thus $L_j$ evaluates nontrivially at one
of the chosen sites, where $f_j=y$. The product of the differences from $y$
on these sites isolates $i$ in degree at most $m-1$. Multiply by any locator
coordinate nonzero on $L_i$. This also handles $m=1$ with the empty product.
The proof permits extra hits and every choice of marks.

At depth one the exact loss is the rank of $H_a$ on $\ker\delta_a$
modulo $\operatorname{im}\delta_{a+1}$. Translation by $f\in U$
acts by the triangular, invertible expansion obtained by replacing each
message factor by that factor minus $f$. On a sequence with all terms
below $a$ zero, the degree-$a$ term is fixed. Expanding in subsets of
slots gives the transformation without dividing by factorials.

## Stopping and multiplicity

Write $L(t)$ for the entire solution space in degrees zero through $t$.
Its dimension is the sum with $b_a=t-a$ for $0\le a\le t$, by filtering
by the first nonzero term. For $j\ge m$ the diagonal is injective.
Indeed $e+k-1<n$, so diagonal vanishing is a polynomial identity. Evaluating
a basis of $V$ at $m$ independent message variables gives an invertible
matrix over their rational function field by the distinct leading degrees.
Hence truncation $L(t+1)\to L(t)$ is injective for $t\ge m-1$.

If dimensions agree at $t\ge m$, extend uniquely by one and contract against
a fixed message functional, shifting the sequence down by one. This maps
$L(t)$ into itself by symmetry and the equations. Two such shifts commute
through degree $t-1$ by symmetry of the one extension. They therefore commute
everywhere by injectivity. Applying any product of shifts followed by projection
to degree zero now defines all moments. For every prefix the next diagonal
relation is the degree-one equation applied to a shifted sequence, so the
extension is valid indefinitely. A plateau on just one graded piece does
not provide this test.

Here is a stronger **a priori cutoff**. Every sequence through $m$ extends
indefinitely. See [the elimination proof](locator-annihilator.md#degree-cutoff).
Consequently computing one nullity through $m$ suffices. The stable space
is dual to the fixed-centre module there, using orbit coordinates for the
symmetric tensors. If every solution in the flat has exactly $A$ hits and
its complementary locator belongs to $V$, the stable dimension is the actual
list size. A solution with exactly $A$ hits whose locator is missing from
$V$ contributes zero.

More generally, with the full message and locator spaces, a message with
$A+d$ hits contributes exactly $\binom{k+d}{k}$. To see this, localize
at the message. Every missed-site coefficient is a unit, so the surviving
locator polynomials have the fixed missed-site vanisher times an arbitrary
polynomial of degree at most $d$. Cancel the nonzero vanisher values at hits
and translate the message to zero. The remaining relations are homogeneous
multiplication rows on those hits. Evaluation detects ordinary products of
degree at most $k+d-1$ since there are $A+d$ hits. In dual degree $a$,
divide the symmetric tensor by $\prod_{i=1}^a(X_i-T)$. The quotient has
degree at most $k-2$ in each $X_i$ and at most $d-a$ in $T$. The dimensions
are $(d+1-a)\binom{k-2+a}{a}$ for $a\le d$ and zero above, summing to
the stated length by two applications of Pascal summation. When $k=1$
only degree zero contributes. There is no component elsewhere, since any
nonzero surviving locator forces at least $A$ hits and $k$ of these determine
a unique rational message. For compressed spaces the local presentation is
the quotient by the eliminated linear coordinates and the dual of the
excluded locator directions. Its length can drop. At $d=0$ one nonzero
locator direction survives and all hit equations together kill the maximal
ideal, as claimed.

## Exact formula for the triple-product centre

Let $n\ge8$ be a power of two, $\mu_n$ split with $n$ distinct roots,
$k=2$, $A=3$, $e=n-3$, $y=X^2-1/X$. Use $U=F[X]_{<2}$ and the ambient
locator space $V=\{v:\deg v\le e,\ [T^0]v=[T^e]v\}$ of dimension $e$.
The product-one triple $S$ has message
$X^2-(1+\prod_{x\in S}(X-x))/X$, with exactly those three hits. Conversely
the monic cubic $X^3-Xf-1$ forces a triple with product one. Its complementary
locator lies in $V$ by comparison of constants. There are $\binom n3/n$
such triples because cubing acts bijectively on $\mu_n$.

For $a=0$ the projected dimension is $e$ at all depths. For $1\le a<e$
it is exactly

$$
  \dim W_a^{(b)}=\big(e-1-a-\min(2b,2a-1)\big)_+ .
$$

**Proof for $0\le b\le a$.** The first tensor is $p_0(T)\prod_i(X_i-T)$.
Introduce the two slot polynomials
$D(X)=X-T$ and $E(X)=TX-T^{-1}$. For $j=a+c$ with $0\le c\le b$
the tensor has, over $F(T)$, the form

$$
 T_j=\sum_{l=0}^c p_l(T)
   \sum_{\substack{S\subseteq[1,j]\\ |S|=c-l}}
       \prod_{i\in S} E(X_i) \prod_{i\notin S}D(X_i).
$$

To justify the induction, if the previous tensor has zero endpoint
coefficients in $T$, multiplication by $y$ is polynomial of degree at most
$e+1$. Thus the grid equation holds identically, since $e+1<n$.
Substituting $X_j=T$ selects exactly the subsets containing $j$ with
factor $y(T)$. The displayed terms with $l<c$ solve the equation.
The difference is symmetric, multilinear, and vanishes on each diagonal,
hence has the final displayed form with coefficient $p_c$. The coefficients
are Laurent polynomials, as the all-message-leading monomial determines
$p_c$ by subtraction.

At zero the basis $(D,TE)$ specializes to $(X,-1)$. At infinity the
basis $(D/T,E/T)$ specializes to $(-1,X)$. The symmetric orbit sums of
a basis are linearly independent also in small characteristic.
Regularity and the degree cap therefore require
$\operatorname{ord}_0 p_l\ge c-l$ and $\deg p_l\le e-a-c$.
In particular these Laurent polynomials have no negative powers.
The constant endpoint in $T$ has message monomials with $a+l$ slots
of exponent one. The top endpoint has $c-l$ such slots. For $c<a$
the supports are disjoint, so both endpoints are zero. This proves the
induction just used, including the base case $c=0$.

At the final $c=b<a$, $p_0$ therefore has exponents $b+1$ through
$e-a-b-1$. Every such choice works by setting the other $p_l$ to zero.
At $b=a$ the single overlap is $l=0$ on both sides. The coefficients of
$p_0$ at $a$ and $e-2a$ must agree, with sign $(-1)^a$ on both sides.
Again every such choice works. Since $3\nmid e$, the endpoints cannot
coincide. This proves the formula through depth $a$.

The sum of these last upper bounds, including $e$ at order zero, is
$\sum_{a\ge0}(e-3a)_+=\binom n3/n$ by summing the progression for
$n\equiv1,2\bmod3$. The actual messages attain the sum. Thus each
dimension is tight, the locator span is full in $V$, and deeper lifts
cannot decrease any individual bound. This argument also proves the
order-zero assertion.

## Why independent cuts lose the word

For distinct actual pairs, $H(L_i)=f_iL_i$ as polynomials. At a fresh
indeterminate $\xi$, the functionals $L\mapsto H(L)(\xi)$ and
$L\mapsto L(\xi)$ cannot be proportional on $V$, since that would force
all $f_i(\xi)$ equal. In particular, even a common-point cut on $V$ cannot
force divisibility of $H(L)$ by $X-\xi$. An independent cut at $\eta$
fails as well for $\dim V\ge2$, by independence of evaluation at two
generic points. On the other hand every product with the shortened
message space is divisible by $X-\xi$. The first lifting equation
therefore loses rank already at order zero.

A four-site counterexample to applying Pascal contraction to **stable**
dimensions uses $k=1$, $y=(0,0,1,1)$, grid $(0,1,2,3)$ over $\mathbb F_{97}$.
The two constant messages have complementary locators $(T-2)(T-3)$ and
$T(T-1)$. The stable parent has dimension two. The message cut leaves
only the zero message and its locator, giving one. The locator cut at
5 leaves a line containing neither locator and gives zero. These dimensions
are generic for the two cuts. Even $2\le1+0$ fails. This obstruction
prevents transporting the local savings by the [existing contraction](pp26-sandwich.md)
to an arbitrary combined-dimension-134 split at the BLS predecessor.
The unlifted recursion remains valid. See [mixed cuts](https://github.com/SlopDotCash/proximityprize/issues/4783)
for the separate rank calculation. There is no unrestricted endpoint claim.

The failure also occurs **in the interior**. At $k=2,A=3$ take
the six sites $(0,1,1/2,2,3,4)$ over $\mathbb F_{97}$ and the word
$(0,0,1/2,0,3,-3)$. The only collinear triples, indexed from zero,
are $013,024,125$ by testing all twenty determinants. They give the
three messages $0,X,1-X$. Each has exactly three hits. Its private
site distinguishes its locator from the other two, so $(r,m)=(2,3)$.
The fixed-word decomposition gives dimension three. A generic
message cut leaves only the zero message. A generic locator cut
removes all locators since they have no roots off the grid. Thus
the child dimensions are one and zero. The matrix replay separately
checks both children at 5 and 6.

There is a positive counterpart. When $r\ge2$, $m\ge2$ and
$\dim UV=r+m-1$ for the actual pair spans, the [minimal product
argument](common-word-inverse.md#minimal-product-alone-forces-the-grid)
forces a shared fibre structure, and proves zero loss at every depth.

## Replay

Run `python3 -B scripts/probes/probe_fixed_word.py --full`.
[The probe](../../../scripts/probes/probe_fixed_word.py) compares coefficient
rows modulo $X^n-1$ against evaluation rows in independently extracted bases,
with translations and rescalings. The eight-site examples at $k=2,4$ give
$11\to7$ at 97, 65537, P1, P2 and BLS. Direct interpolation on
every $k$-subset of the eight sites recovers exactly the marked supports. For $k=2$ the whole sequence
through degrees 4 and 12 already has dimensions 7 and 35 at lengths
8 and 16 respectively. At 65537, $n=32,k=2$ gives
$407,355,309,269,235,207,185,169,159,155$ at depths zero through nine.
At $n=16,k=4$ the whole sequence has dimension 328 through degree ten
and 273 through degree eleven. For the [thirteen septics](thirteen-septics.md)
with an extra hit, marking ten by omitting site zero from mask 3596 gives
the order-two change $68\to64$ over 97 and 65537. These are checks on
specific words. A separate width-two check completes the four secants
between consecutive corners $(i^2,i^3)$ at sites $i=0,2,4,6$ cyclically.
Modulo 97 it compares all joint hit sets with the scalar projections
$(1,t)$. Exactly eight parameters create spurious agreements. The
remaining 89 satisfy the projected bounds through depth two and at
stabilization. Transcendental packing in the proof avoids all such
exceptions.

The zero word at eight sites over $\mathbb F_{97}$ with $k=2,A=4$
has one message meeting the threshold. All eight sites are hits.
With the full locator space the nullities through degrees zero to six
are $5,9,12,14,15,15,15$. The stable dimension is $\binom{2+4}2=15$.
Using just the complementary locator of any one of the 70 sets of
four marks gives stable dimension one. This checks both the excess-hit
multiplicity and the effect of compressing the locator space.
