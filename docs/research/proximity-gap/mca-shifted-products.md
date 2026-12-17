# The extra group and a failed collision estimate

The [two derivative projections](mca-phase-collisions.md) leave
2,127 unused sites on **each** pole when the groups have size
2,453. Putting those sites together would be enough for another
group, but the two derivatives are different functions of a mask.
Instead move some of the common zeros to these unused sites.
The freed sites now all see the same third function of the mask.

The resulting test for a new attack is genuine. One tempting
estimate for passing it is false, even in characteristic zero.
The reason is cancellation between successive levels in a second
binary tree. The gap between this estimate and the truth is large
enough to prove it using just 28 occupancy patterns.

## The transfer

Use $p$ the BLS scalar prime, $m=2^{22}$, $n=256m$, $k=128m$,
$Y=X^m$, $\rho=\zeta^{32}$ for $\zeta$ a primitive 256th root,
and $D=Y(Y^2-1)$. Use the balanced 131-element masks $T$ omitting
$1,-1,\rho$ from the eighth-root construction, in a single phase
$\phi$. Write $L_T$ for their monic locators. Fix one $T_0$.
Use the same polynomial $H$ of degree $m-1$ for every mask, with
simple zeros as follows.

* Place $m-2453$ zeros on the fiber of $\rho$.
* Place $2127$ on the fiber of $1$ and $325$ on the fiber of $-1$.

The messages are
$$
                  H(X)\,(L_{T_0}(Y)-L_T(Y))/D(Y).
$$
The numerator difference has degree at most 130 in $Y$ and vanishes
at $0,1,-1$ by the phase constraint. Hence these are polynomials
of degree at most $128m-1$ in $X$.

Receive $(0,0)$ at the zeros of $H$ and
$(H L_{T_0}/D,0)$ on the ordinary fibers other than the three
reserved ones. Every message has $132m-1$ such hits. On each pole
there is room for 1,709 groups of size 2,453, and on the fiber of
$\rho$ there is room for one more. At a pole the scalar multiplying
$H$ is an invertible affine function of $L_T'(\pm1)$, and in the
last group it is an invertible affine function of $L_T(\rho)$.

Let $K_+,K_-,K_\rho$ count the distinct field values of these three
functions in the chosen phase. By the [translated group construction](mca-derivative-pole.md#reusing-a-list)
we can realize at least
$$
                         \min\{B+1,1709(K_++K_-)+K_\rho\}        \tag{1}
$$
distinct bad challenges at $132m+2452$ agreements. To check field
room one can truncate the targeted population to $B+1$, where
$B=\lfloor p/2^{128}\rfloor$. Each group needs at most $B+1$
amplitudes and there are at most $B+1$ earlier labels to avoid, so
$(B+1)^2<p$ suffices. Each group contributes genuine labels since the
direction row is zero on more than $k$ old agreements and nonzero
on the group.

The [existing bounds per phase](mca-phase-collisions.md#the-third-moment-settles-both-overlap-models)
give the following two tests for (1) to exceed the budget.

| Test on $K_\rho$ | Minimum |
|---|---:|
| Necessary using the upper bounds for both derivatives | 715913261993568398407945730745744 |
| Sufficient using the lower bounds for both derivatives | 11218633827868833010990626849380952 |

## Why a second moment is insufficient here

Write $V=23131440265375767057820509590683571008$ for the number
of distinct orientation vectors in the original count. Choose
one completion of each orientation, retaining all the orientations
from the 28 patterns below. Those orientations are disjoint between
patterns, since the inactive blocks identify the unique highest
inactive ancestor, and thus the empty block. Our argument also
works if every completion is kept.

Let $Q$ count ordered pairs of masks with equal phase and equal
shifted product $L_T(\rho)$, including the diagonal. If $Q\le4.02V$,
Cauchy–Schwarz over all the phase and product classes gives at least
$V/4.02$ classes. One of the 512 phases would have enough classes to
pass the sufficient test. In fact
$$
                                 Q>155V .                       \tag{2}
$$

Use the inverse pairs indexed by $j=1,\ldots,127$. Ordinary blocks
are indexed by $b=1,\ldots,63$ and consist of the two pairs
$b,128-b$, with equal occupancy. The remaining pair 64 has occupancy
one. Start every block at one. For $a\in\{4,8,\ldots,60\}$ other
than 32, empty block $a$. Its children are $a/2,64-a/2$. Double one
child and both children of the other child. Each path still has sum
seven including the root, and the total is $127-2+6=131$.
Fix the sign at 32 to omit $\rho$. Allow both signs at 64 and 96,
but hold them fixed within each comparison. This gives a factor
of four in the ordered pair count.

### The shifted tree

For $1\le a\le31$ group the four pairs represented by $a+64i$,
$i=0,1,2,3$. Let $x_i$ be the difference of the two masks'
selection bits at these representatives. The opposite bits have
differences $-x_i$. Thus around the shifted center 32 the four
inverse-pair occupancy differences are $q_i=x_i-x_{i-1}$, indices
cyclic. Their distances from the center, folded modulo inversion,
are
$$
                   32-a,\quad32+a,\quad96+a,\quad96-a.
$$
For a distance $j$ put $U_j=(1-\zeta^j)(1-\zeta^{-j})$.
The relation $U_{2j}=U_j U_{128-j}$ expands every factor to
odd-index factors. An odd leaf receives the sum of occupancies along
its path to the root. Equality of path sums for all leaves implies
equality of the complex absolute values of the two shifted products.
The possible distance 128 is fixed in our comparisons.

Compare partial path sums from the bottom up. Under doubling,
distances in slots 0 and 2 have the same parent, as do 1 and 3.
Thus their partial sums must coincide in pairs. Their total is zero,
so the four sums must be $(c/2,-c/2,c/2,-c/2)$. At an odd $a$ the
partial sums are just the $q_i$. At an even $a$ the child quartets
are indexed by $l=16-a/2$ and $r=16+a/2$. Doubling the distances
listed above shows that the right child supplies successive
corrections $c_r/2,-c_r/2$ to slots 0 and 2, and the left child
supplies $c_l/2,-c_l/2$ to 1 and 3. Thus we need
$$
               c_r=q_2-q_0,\quad c_l=q_3-q_1,\quad c=q_0+q_2 .
$$
At the root 16 require $c=0$. These conditions suffice for zero
path differences. Each free digit $x_i=-1,0,1$ has multiplicity
$1,2,1$, respectively. Fixed digits have just the zero choice with
multiplicity one. The [integer recurrence](../../../scripts/probes/probe_mca_shifted_products.py)
gives
$$
        E=921033565638323686207518782017133898366976
$$
ordered pairs with equal path profiles in these patterns.

### Retaining torsion

In any such comparison each quartet has an even number of flips.
Indeed the child corrections are even by induction from zero.
Hence $q_2-q_0$ is even, which modulo two is the sum of the four
digits. Since all indices in a quartet have the same parity,
the quantities $W=\sum j s_j$ and $P=\sum s_j$ of the
[phase calculation](mca-phase-collisions.md#three-levels-of-identification)
are both unchanged modulo four. Thus at most 128 choices of
$(W\bmod512,P\bmod4)$ occur in a profile with the top signs fixed.

In any fixed phase, equality of absolute values leaves only a sign.
Indeed each factor $\rho-\zeta^j$ divided by its complex conjugate
is $-\rho\zeta^j$, and the product of all the selected roots is
fixed in the phase. Thus at most 256 phase and shifted-product
classes occur inside each of these path classes. By Cauchy–Schwarz
at least $E/256$ ordered pairs remain after requiring both equalities.
The identities of cyclotomic integers survive reduction to the BLS
field. This proves (2).

A large second moment can be caused by a few large classes.
It gives no corresponding upper bound on the number of distinct
values. The test in (1) remains unresolved. These are written
arguments and an integer check, without an end-to-end Lean proof.
