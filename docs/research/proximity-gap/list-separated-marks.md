# One more hit, 221 checks and a false positive for separation

## Why test the new necessary condition?

The [window proof](list-window-masks.md) works for any received
word. It gives an unexpectedly large collection of mutually
separated changes in a hypothetical list above budget. Can we
now disprove such a packing by counting sets of sites?

Here is an obstruction at the actual eighth-rate parameters.
Start with a class of more than $2^{128}$ messages at one hit below
the proposed threshold. Add a single mark to every row. We can
preserve pairwise distance and the required separation under **all**
the rotations in the window theorem. Even a uniformly random
selection of 90 rows is realizable with probability above $0.999$.
Yet there is no common received word for the full extended family.

The reason is visible in a small set of the rows. A
[local argument](list-five-rows.md) uses at most five rows.
For a proof that also reconstructs the entire word on the
254 data labels, we can give 221 checks, using the same product rule, that determine all
permitted words up to polynomial translation and scaling. Two
additional rows suffice to witness a contradiction. The checks
work over every eligible field. The construction of the checks
uses a sum of three digits in the exponents of the labels.

Here *realizing* a collection of marked sets means finding one
word and distinct messages of degree below $k$ agreeing with that
word at least on the indicated sets. Additional hits are allowed.

## 1. Choosing the family

Write $h=2^{22}$, $n=256h$, $k=32h$, $t=34h$ and $Y=X^h$.
Work on $\mu_n$ at any eligible prime. Let
$S=\mu_{256}\setminus\{1,-1\}$. Take all 33-subsets of $S$
containing at most one full antipodal pair. There are
$$
                   \binom{127}{33}2^{33}
                  +\binom{127}{31}2^{31}\cdot96
$$
of them. In the second term we first choose 31 singletons with
orientations, then choose the full pair among the remaining 96.
Choose a largest class $\mathcal T$ with one common product $c$.
Averaging over the 256 products gives
$$
       |\mathcal T|\ge404584611285165081740116449562302873600
                       > 2^{128}.
$$

For $T\in\mathcal T$ mark the 33 fibres above $T$ and all but
$x=1$ of the sites above the label 1. Write
$$
    H(X)=\frac{X^h-1}{X-1},\qquad L_T(Y)=\prod_{y\in T}(Y-y),
    \qquad g_T(Y)=\frac{Y^{33}-c-L_T(Y)}{Y}.
$$
Every $g_T$ is a polynomial of degree at most 31, by cancellation
of the constant and leading terms. The word and messages
$$
              W=H(X)(Y^{33}-c)/Y,\qquad f_T=H(X)g_T(Y)
$$
give exactly the $t-1$ marked hits per message. This is the
[reserved-fibre construction](list-bls-chords.md#attainment-at-eighth-rate)
on a smaller family chosen to force separation.

## 2. Adding one site

For every row choose one extra site in the fibre $Y=-1$. Call the
chosen site its colour. Two different rows share at most 31 labels
since a common 32 labels and the common product would determine
the last label. Join rows sharing 31 labels by an edge. Each row
has degree at most $\binom{33}2\cdot111$. Indeed, after choosing
the two labels to remove, their replacement is a disjoint pair
of prescribed product among 221 unused labels. Each label has at
most one partner.

Colour greedily, using a least populated colour among the available
ones. At least $q=h-\binom{33}2\cdot111=4135696$ colours are
available at every step. The resulting sets of $t$ marks have
pairwise intersection at most $31h+(h-1)=k-1$. Equality can
occur. The extra site cannot be shared on an edge.

For $N=|\mathcal T|$, every colour has load at most
$1+(N-1)/q$ by considering its last use. A random pair of rows
therefore shares its colour with probability at most $1/q$.
Among 90 uniformly selected distinct rows the probability of any
collision is at most $\binom{90}2/q<0.001$. With distinct colours
the old messages already work. Just change the word at those
different query sites to their indicated values. In fact this
realizes every subfamily with distinct colours, of any size.

### Separation under every required rotation

Let $\sigma$ have order at least $2h=2^{23}$. Its action on labels
is multiplication by $\sigma^h\ne1$. The subgroup it generates
contains $-1$. Before adding colours the difference of any two row
indicators is the pullback of $v=1_T-1_{T'}$ on the labels.

If $v$ were invariant under this label rotation it would be
antipodally invariant. The sets $T\setminus T'$ and
$T'\setminus T$ would consist of whole antipodal pairs. For
different rows there would be exactly one such pair on each side.
Their products agree by cancellation. Since $a(-a)=b(-b)$
implies $a=\pm b$, the two pairs are identical, a contradiction.

A nonzero difference of two permutations of an integer vector
has absolute sum at least two, by its zero total. Pulling back
to physical sites gives distance at least $h$ in the half-norm
of the window proof. Adding the two colours loses at most two.
Thus these sets even have distance at least
$$
                        h-2>2\cdot18893
$$
for every pair simultaneously under every required rotation.
A ball of the window theorem for a single rotation can contain
at most one such row.

## 3. A triangular set of interpolation checks

Fix **any** product $c$ for this section. Suppose $w$ on $S$
interpolates in degree at most 31 on every 33-subset with product
$c$ and **no** antipodal pair. Then
$$
               w(y)=g(y)+\lambda(y^{32}-c/y),\quad \deg g<32.
                                                               \tag{1}
$$
In fact a fixed set of 221 of the interpolation checks suffices.

The displayed 33-dimensional space passes all the checks by the
formula for $g_T$. The functions are independent because multiplying
a relation by $y$ gives a polynomial of degree at most 33 vanishing
at 254 labels. It suffices to give 221 independent equations.
The check on a 33-set is the vanishing of the leading coefficient
of its degree-at-most-32 interpolant. Each coefficient in the
check is nonzero by the Lagrange formula.

Use exponents modulo 256, with forbidden labels 0 and 128.
An antipodal pair has equal exponents modulo 128. Choose 31 exponents
$I$ distinct modulo 128 and nonzero there, including the following
three groups of twenty elements altogether,
$$
  1+i\ (0\le i<6),\qquad 7+6j\ (0\le j<6),\qquad
  38+36k\ (0\le k<8).
$$
These twenty residues are distinct and nonzero modulo 128.
Taking one element of each group gives sums $46$ through $333$
before reduction, and hence every residue modulo 256.

Let $d$ be the exponent of $c$. Extend $I$ by either of two
pairs of sum $d-\sum I$, keeping all 35 exponents in the union
$J$ distinct modulo 128. This is always possible. In a set of
$u$ available exponents there are at least $2u-256$ candidates
whose prescribed partner is also available, by reflecting the set.
At most four give equal or antipodal partners. Even after choosing
the first pair, at least $254-2\cdot33=188$ exponents are available.
The two resulting checks are independent since each has private
coordinates.

For every $x$ not yet in $J$ and not opposite to an element of $J$,
choose a triple in $I$ of sum $\sum J+x-d$. Removing this triple
from $J$ and adjoining $x$ gives the required 33-set. Each step
has one new coordinate and increases rank by one. We now know
219 labels, leaving just the 35 opposites of $J$.

For any remaining $x$, first take 30 known exponents which together
with $x$ are distinct modulo 128. This can be done greedily.
Exclude these 31 residues modulo 128 and take the last two
exponents with the required sum from the at least $219-62=157$
known possibilities. The reflection argument still works.
Again the equation has just one new coordinate. The total number
of independent checks is $2+(219-35)+35=221$. This proves (1).

## 4. Lifting the checks to the physical word

This step rules out changing the entire word to rescue the marks.
Take the 221 rows just constructed, and allow an arbitrary positive
interleaving width. On each fibre interpolate the received symbols
in $X$ in degree below $h$. Regard the $h$ coefficients in each
component as scalar words on $S$. Each message of degree below
$32h$ has a unique expansion
$$
                   \sum_{j<h} X^j g_j(Y),\qquad \deg g_j<32.
$$
On a whole selected fibre its $h$ coefficients therefore equal
the corresponding received coefficients. Each of the 221 checks
holds on every coefficient word. By (1) all messages in any
realization including these rows must have the form
$$
               F_T=G(X)+D(X)g_T(Y),\qquad \deg D<h,          \tag{2}
$$
for the same vector polynomials $G,D$. This includes any additional
rows of $\mathcal T$ in the realization. The representation on their
labels is forced by interpolation.

For the first two checks, the two $g_T$ differ by a nonzero
multiple of the vanisher of the 31 common labels. In particular
their values at 1 differ. Since the original rows share all $h-1$
marked sites above 1, (2) forces $D=\lambda H$ for a constant
vector $\lambda$. Distinctness requires $\lambda\ne0$.

Two rows assigned the same colour $z$ must have equal message
values there. We have $z^h=-1$ and $H(z)\ne0$, so (2) forces
equal values of $L_T(-1)$. But the [six-label
argument](list-six-chords.md#2-a-count-with-six-free-factors) gives
at least 9388744 different predictions even among the rows without
antipodes, more than the number of colours.

There is a second quantitative proof. The
[uniform anchor bound](list-uniform-anchor.md#theorem) gives
at most $2748060743418748785683452687$ such rows with prescribed
product and prescribed value. To apply it, negate all labels,
which just changes the common product and query value by a sign.
Even $h$ times this upper bound is less than $|\mathcal T|$.
This last comparison relies on the written uniform anchor theorem
and its separate certificates.

It follows that **every assignment of colours** has two rows
of the same colour with different required predictions. These
two together with the fixed 221 checks already contradict the
existence of a common word. For every colouring there is an
impossible subfamily of at most **223 rows**, chosen after seeing
the colouring. If the rows have to be fixed before the colouring,
[the exact minimum](list-six-chords.md#4-how-many-rows-force-a-contradiction)
is $h+1$. In the full class allowing one antipodal pair the
[local construction](list-five-rows.md) reduces the bound after
colouring from 223 to **five**.

## 5. A test for the next hypothesis

The counterexample keeps the exact degree cutoff, field sizes and
grid of the prize. It refutes sufficiency of the pair and rotation
conditions. The $t$-mark sets are not an over-budget list. A
successful upper-bound proof needs to retain compatibility under
a *single* filling even after imposing the separation conditions.
In this family a few strategically chosen rows determine the
possible values on every label. For **any** subfamily of these
selectors an [auxiliary word](list-auxiliary-product.md) bounds
the number of realizable rows below $0.741963$ times the smallest
budget. This argument works even if the chosen subfamily avoids
every one of our 221 checks. It uses the common product. We have
no reason to suppose that all large lists have such selectors.

[The finite replay](../../../scripts/probes/probe_list_separated_marks.py)
constructs the 221 rows separately for all 256 products and checks
every rank increment combinatorially. It also verifies the exact
population, query and sampling comparisons.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListSeparatedMarks.lean)
checks the digit representation, the available-pair inequality,
a variation lower bound, uniqueness of the antipodal pair and
numerical comparisons. The interpolation and physical assembly
are written proofs.
