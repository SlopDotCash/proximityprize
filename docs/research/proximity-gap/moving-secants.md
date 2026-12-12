# Moving secants exclude simultaneous contact through orders 51, 90, 126 and 279

Let $n=2^{30}$ and let $p$ be any prime with $n\mid p-1$. On any
coset of the length-$n$ multiplicative subgroup, each row below
gives a received word whose [free forward contact](kernel-slicing.md)
kernel is zero for **every** positive multiplicity $m$ through slot
$r$, at discounted degree $\Delta<m\lambda$. The conclusion allows
arbitrary supports and dependencies across sites. It obstructs one
approach to interpolation and leaves the unrestricted list size open.

| Rate | Target $A$ | $q$ | $d$ | Nodes $K$ | Order $r$ | Phase | $\lambda$ |
|---|---:|---:|---:|---:|---:|---|---:|
| 1/2 | 549,453,955 | 32 | 16 | 3 | 51 | some | 549,738,713 |
| 1/2 | 549,453,955 | 32 | 16 | 3 | 51 | 1 | 549,465,825 |
| 1/4 | 278,921,216 | 32 | 8 | 10 | 90 | any | 279,412,135 |
| 1/8 | 142,606,336 | 64 | 8 | 14 | 126 | any | 142,784,326 |
| 1/16 | 71,303,168 | 128 | 8 | 31 | 279 | any | 71,350,026 |

Each of the $K$ interpolation nodes contributes $d$ numerator
parameters and one direction from moving the node. This gives
$K(d+1)$ directions. We reach jet **dimension** $K(d+1)+1$ by
constructing many representations of one rational function whose
differentials have distinct images.

## From contact to a moving linear space

Use [hit-polynomial division](moving-conormals.md#a-common-family-and-hit-polynomial-division)
with $h=n/q$, $D=dh-1$, $B=D+2h$ and $t=d+1$. Fix an element $\zeta$
of order $q$. The phase is the sum modulo $q$ of the exponents in a
$t$-subset $S$ of the nonidentity $q$-th roots. Write
$L_S(Z)=\prod_{b\in S}(Z-b)$ and choose any locator $L_*$ in the phase.
On the subgroup the word is $H(x)L_*(x^h)/x^h$ where $H$ is monic
with roots exactly the $h-1$ elements above $x^h=1$ other than 1,
each simple. Scale the input for a coset. Explicit phase-one choices
use exponents $1,\ldots,d$ followed by $1-d(d+1)/2\bmod q$, respectively
$25,29,29,93$ in increasing order of the rate denominator.

Use the multiplicity multiplier $u$ of (1) in moving conormals.
For the last three rows its balanced distribution gives $u=9/(q-1)$
for every phase. We prove the half-rate bounds below. Apply (2)–(4)
there with cutoff $\lambda$ in place of the agreement parameter.
If the kernel contains a nonzero polynomial then for some $L=L_S$
and integers $j\ge e\ge0$ there is a nonzero polynomial
$\mathcal R(X,U)$ homogeneous of degree $j$ in the $N=r+1$ coordinates
of $U$, satisfying
$$
 j\le (1-u)e+umv,\quad v=\frac{\lambda}{D-r},\qquad
 \deg_X\mathcal R<\tau=(2h+r)j-m(B-\lambda),
$$
$$
 \mathcal R\in I(W(X^h))^e,\qquad
 W(y)=\left\{\frac{P(s)}{L(ys)}\bmod (s-1)^N:\deg P<d\right\}.
$$
The ideal power is over the function field. Since $\tau>0$ we have
$$
 j>m\ell,\qquad e>mE,\qquad
 \ell=\frac{B-\lambda}{2h+r},\qquad E=\frac{\ell-uv}{1-u}.
$$

## Interpolation at moving nodes

Extend the constants to an algebraic closure. For generic distinct
nonzero $y_1,\ldots,y_K$ and arbitrary $w_i\in W(y_i)$, interpolate
a vector $C(Y)$ of degree at most $K-1$ taking those values.
For each Hasse partial $P$ of $\mathcal R$ in $U$ of order $a\le e$,
$P(X,C(X^h))$ vanishes to order at least $e-a$ at each of the $Kh$
distinct roots of $\prod_i(X^h-y_i)$. Indeed $P$ belongs to the
$(e-a)$-th power of the moving ideal. Its expression in products of
linear generators is regular away from finitely many exceptional
values of $X$, which generic nodes avoid. Each generator vanishes
on the interpolated vector at the corresponding root.

The substituted degree is strictly below $\tau+(K-1)h(j-a)$.
It follows that the substitution is identically zero whenever
$$
 a\le \beta=Ke-(K-1)j-\tau/h .
$$
Here $\beta<e$ since $j\ge e$. Over the function field every
Lagrange coefficient at $X^h$ is nonzero. Thus varying the $w_i$
independently gives vanishing on the whole sum of the $W(y_i)$,
by polynomial identity over infinite constants. Varying the nodes
and taking closure gives vanishing on the entire image closure
$\Sigma_K$ of the map
$$
 (y_i,P_i)_{i=1}^K\longmapsto
 \sum_i P_i(s)/L(y_i s)\bmod(s-1)^N,\qquad \deg P_i<d .
$$
In particular the multiplicity of $\mathcal R$ is at least
$\mu=\max(0,\lfloor\beta\rfloor+1)$ everywhere on this image,
including special configurations with overlapping pole sets.

## Differential rank before and after truncation

Consider the same parametrization as rational functions before
truncation. At $P_i=1$ the directions per block are
$$
 \frac{s^a}{L(y_i s)}\quad(0\le a<d),\qquad
 -\frac{s L'(y_i s)}{L(y_i s)^2}.
$$
With disjoint scaled pole sets $S/y_i$, the last direction has
genuine double poles in its block. Once these directions are removed
from a relation, only separate simple poles remain. Their cancellation
would make each numerator divisible by its denominator. Hence the
$K(d+1)$ directions are independent.

The following argument also works at other numerators and for
directions from **two** parameter choices together. Multiply the
rational functions by a common denominator using the squared
denominators of all blocks. The resulting polynomials have degrees
strictly below $4K(d+1)<p$, since each rational function is proper.
Any $b$ independent ones remain independent on truncation to length
$b$ at a generic centre $s_0$. Indeed echelon them by distinct leading
degrees. The leading Wronskian coefficient is the product of the
leading coefficients times a Vandermonde on these degrees, by the
falling factorial formula. It is nonzero, and factorials through
$b-1$ and the common denominator at a generic centre are units.
A finite number of such tests can use the same nonzero centre.
Replacing $s$ by $s_0 s$ then returns to centre 1 by the invertible
parameter change $y_i\mapsto s_0 y_i$, $P_i(s)\mapsto P_i(s_0s)$.

Thus for $N\le K(d+1)$ the map has full differential rank and dense
image. For example, a nonzero relation on the image would have a
nonzero lowest Taylor term at a full-rank value, which cannot vanish
after composition with a surjective differential. We need one more
coordinate, where the differential images will be hyperplanes.

## Many hyperplanes through one value

Take $N=K(d+1)+1$. Write $w_a=1/(s-a)$. For a block with pole set
$T=S/y$, the numerator directions are exactly
$$
 \left\{\sum_{a\in T} c_a w_a:\sum_{a\in T}c_a=0\right\}
$$
by partial fractions and decay at infinity. At a difference
$w_a-w_b$ in this space the node derivative has double poles precisely
at $a,b$. Indeed each moving pole $\xi/y$ has nonzero derivative
$-\xi/y^2$ and its current residue multiplies that derivative in the
double-pole coefficient.

Suppose some ratio occurs in $m_0\ge2$ ordered pairs of distinct
elements of $S$. Scaling those pairs to the same two endpoints gives
$m_0$ distinct scaled copies supporting one common difference.
The stabilizer of $S$ is trivial since its order divides both the odd
$t$ and the power of two $q$. Use $K$ independently scaled copies of
this construction, separating all pole sets of different blocks.
Their sum has $m_0^K$ representations. For each, the simple directions
have dimension $Kd$ and the $K$ node directions are independent
modulo simple poles. Different representations have different simple
parts because some block changes its pole set. The simple part is
intrinsic, since a nonzero combination of node directions has a double
pole. By pigeonhole $m_0\ge\lceil d(d+1)/(q-1)\rceil$ for the most
frequent ratio, giving at least $9,3,2$ in the first three rates.

At rate $1/16$ we also allow every nonidentity ordered ratio to be
unique. Pick distinct $a,b,c,f\in S$ and put $u_0=b/a$, $v_0=f/c$.
The four points $1,u_0,v_0,u_0v_0$ are distinct by ratio uniqueness.
Represent $w_1-w_{u_0v_0}$ as two consecutive differences passing
through either $u_0$ or $v_0$. The respective pairs of pole sets are
$$
 (S/a,\ u_0 S/c),\qquad (S/c,\ v_0 S/a).
$$
Within each pair the scalings differ since $b\ne c$ and $f\ne a$.
Two differently scaled copies intersect in at most one point by
ratio uniqueness. Thus the two simple spaces in a pair are independent
since a single residue cannot sum to zero unless zero. The two node
directions are independent modulo simple poles by their distinct outer
endpoints. Moreover $S/a$ meets each set of the second pair in at
most one point, so the two simple parts differ. Take $\lfloor K/2\rfloor$
independently scaled pairs with disjoint supports across pairs and a
separate block at a nonzero difference if $K$ is odd. This gives
$2^{\lfloor K/2\rfloor}$ representations with distinct differential
images of dimension $K(d+1)$. A repeated ratio gives at least as many.

For each representation choose $N-1$ independent directions, and for
each two representations choose $N$ independent directions in their
combined span. The common-centre argument preserves all these ranks
and equality of the represented function. Hence at one image point
there are at least
$$
 M=729,\ 59049,\ 16384,\ 32768
$$
distinct differential hyperplanes respectively. They are images of
individual differentials even if the image closure is singular there.

## Charging the hyperplanes

At that point let $P$ be the lowest nonzero homogeneous Taylor term
of $\mathcal R$ over the function field. Every Hasse partial of order
less than $\mu$ of $P$ vanishes on each differential hyperplane.
Indeed the corresponding partial of $\mathcal R$ vanishes along the
parametrization. Substitute a linear variation of the parameters and
take the coefficient of variation degree $\deg P$ minus the partial
order. It is precisely the partial of $P$ evaluated on the differential.
In coordinates adapted to a hyperplane this means its linear equation
divides $P$ to power $\mu$. Unique factorization yields
$M\mu\le\deg P\le j$. Since $\mu>\beta$ we obtain
$$
 Kh e-\big((K+1+1/M)h+r\big)j+m(B-\lambda)<0.
$$
Substitute the upper bound for $j$. The remaining coefficient of $e$
is positive in all rows, so substituting $mE$ for $e$ gives a strict
lower bound, with $(1-u)E+uv=\ell$. This contradicts
$$
 K E\ge(K-1+1/M)\ell .
$$
Equivalently, setting $a_0=1+(K-1)u-(1-u)/M$, the greatest integer
cutoff for this test is
$$
 \left\lfloor\frac{a_0 B(D-r)}
 {a_0(D-r)+Ku(2h+r)}\right\rfloor.
$$
Lower orders embed by ignoring extra slots.

## The half-rate flag estimate

Use uniform 17-subsets of the 31 nonzero residues modulo 32
conditioned on their sum. Expose a subset in random order. As in the
[locator flag argument](kernel-slicing.md#a-uniform-multiplicity-bound-on-the-locators),
a valid multiplier for that phase is the expected maximum conditional
inclusion probability over all available roots at all remaining sizes
$b=17,\ldots,2$. Indeed for $b\ge3$ factor out all the distinct
hyperplanes of vanishing at available roots from the polynomial on
monic degree-$b$ locators with fixed constant term. Each degree removed
costs at most the current maximum in expected multiplicity. The
residual restricts nontrivially to each hyperplane, with multiplicity
only increasing on restriction. Dividing out the exposed locator root
identifies this hyperplane with the next coefficient space. At $b=2$
valid pairs are disjoint and the line root bound suffices. Induction
bounds the charge per degree by the expected maximum, which dominates
both the current maximum and the expected continuation charge.

Average first over phases weighted by their populations. Translate
the exponents by a uniform shift, transporting the omitted residue
and the prescribed sum too. This preserves the flag costs. The
available set is now uniform of size $s=b+14$ among all 32 residues,
and conditional on this set alone the remaining subset is uniform
among $C=\binom sb$ choices. Write $D_z$ for the number with sum
$z$ and $N_{x,z}$ for the number among them containing $x$.
Revealing the sum weights $z$ by $D_z/C$. Hence with
$c=17/31+10^{-4}$ the expected positive excess of this layer's
maximum over $c$ is
$$
 \mathbb E\left[\left(\frac{32}C
     (\max_x N_{x,z}-cD_z)\right)_+\right]
$$
where here $z$ is uniform independent of the available set.

For $b=2$ only $D_z=1$ contributes. For each of $f=0,2$ there are
16 sums for which $x\mapsto z-x$ has $f$ fixed points and
$w=(32-f)/2$ pairs. The number of available sets of size 16
containing exactly one complete pair for such a sum is
$w\sum_{i=0}^f\binom fi\binom{w-1}{14-i}2^{14-i}$. Multiply the count
summed over sums by $(1-c)/(\binom{32}{16}\binom{16}2)$.

For $b\ge3$ choose $x$ uniformly in the available set, and let
$V_D,V_x$ denote the variances of $32D_z/C$ and
$32(N_{x,z}-cD_z)/C$, whose means are $1,b/s-c$.
For disjoint uniform ordered pairs of $i$-sets in the whole group
write $e_i$ for the equal-sum probability. Put
$$
 w_i=\frac{\binom{14}i\binom bi}C(32e_i-1),\qquad
 V_D=\sum_i w_i,\qquad
 V_x=\sum_i w_i\left(\frac{b-i}s-2c\frac bs+c^2\right)
$$
with $0\le i\le\min(14,b)$. Indeed two independent uniform choices
from the available set differ by $i$ elements on each side with
probability $\binom{14}i\binom bi/C$. The differences are uniformly
distributed disjoint sets, and the chance that $x$ lies in both
choices is $(b-i)/s$, even after imposing equal sums. The $-1$
subtracts the squared means after averaging. The verifier counts all
$i$-subsets by sum, adding each residue once in descending order of
size. From the sum of squared counts it subtracts the disjoint
equal-sum counts of sizes $j<i$ multiplied by $\binom{32-2j}{i-j}$
for the common intersection, then divides by
$\binom{32}i\binom{32-i}i$.

For $g>0$ use $a_+\le(a+g)^2/(4g)$. Summing over roots with
$g=c-b/s$ bounds the excess by $sV_x/(4g)$. Alternatively
$$
 N_{x,z}\le U_b=\left\lfloor\binom{s-1}{b-2}/(b-1)\right\rfloor
$$
since deleting one of the other $b-1$ elements leaves a set which
determines the deleted element. If $g'=c-32U_b/C>0$, dominate the
maximum by $32(U_b-cD_z)/C$ before taking the positive part.
The same square bound now gives $c^2 V_D/(4g')$ for the whole layer.

Let $L_0$ be the sum of the better applicable bounds at each layer,
including the pair contribution. The maximum over the flag is at
most $c$ plus the sum of the positive excesses. Thus some phase has
multiplier $u=c+L_0\le0.555010869622$. Odd phases have identical
flag costs by multiplication of exponents by odd units. Their total
probability is
$$
 P_{\rm odd}=\sum_{i\ {\rm odd}}\binom{16}i\binom{15}{17-i}
                  \bigg/\binom{31}{17}.
$$
Consequently phase 1 has multiplier $u=c+L_0/P_{\rm odd}
\le0.561534325862$. Both choices are independent of the polynomial.

## Consequences and replay

For the [positive half-rate profiles](discounted-jets.md) at target
$A$, every nonzero interpolant on the corresponding word must have
total degree in slots $52,\ldots,s$ strictly greater than
$(\lambda-A)m/(\lambda-D+s)$ by [coefficient extraction](normal-frame.md#combining-the-bounds).
This gives the following integer lower bounds.

| $s$ | $m$ | Some phase | Phase 1 |
|---:|---:|---:|---:|
| 524,200,000 | 1,790,800,000,000,000 | 949,497,669,570 | 39,599,473,553 |
| 529,000,000 | 1,829,200,000,000,000 | 961,266,441,146 | 40,090,117,981 |

Run the [exact verifier](../../../scripts/probes/moving_secants.py)
with assertions enabled.

    python3 -B scripts/probes/moving_secants.py

It checks the multipliers, scalar inequalities at the targets and
cutoffs, failure of that scalar test at the next integer, and the
tail degrees. As a separate check of the differential calculation it
uses the explicit phase-one locators above with $\zeta=7^{(p-1)/q}$
over the BLS12-381 scalar field, $P_i=1$ and nodes $2,\ldots,K+1$.
With $z=s-1$ and $f(z)=1/L(y(1+z))$ the rows are $z^a f$ for
$0\le a<d$ and $(1+z)f'$ for the node derivative scaled by $y$.
The first $K(d+1)$ coefficients give full ranks $51,90,126,279$.
The uniform Jacobian and multiple-hyperplane arguments above use
generic centres and hold independently of these sample computations.

[MovingConormals.lean](../../../ArkLib/Research/ProximityGap/Frontier/MovingConormals.lean)
checks elimination for all five cutoffs given the two degree inequalities
and the multiplicity bound. To use its common form, multiply the
strict inequalities by the number of hyperplanes $M$ and substitute
$t=M-1$, $R=(K-1)M+1$ for the two coefficients of the normal and
remaining degrees. The geometric and distribution inputs are written.
