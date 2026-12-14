# Character cancellation on products with a small rational correction

The [counting bound](paley-correction-budget.md) has a sharp
threshold at one power of the set size per edge. Adjacent intervals
can already supply a positive density at that threshold. Here we
retain the signs at the **specified prime**. The signed sum saves
a power even beyond that threshold.

This is a conditional written argument. We use two external inputs.

* The rational-point case of the truncated height inequality,
  [Vojta manuscript, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex).
  It controls repeated factors throughout a grid. We use truncation
  once per prime for a union of components.
* Nonvanishing on $\Re s>1/2$ for nonprincipal Dirichlet characters
  of every modulus. See the [analytic input](paley-short-twisted-intervals.md#analytic-input-and-verification-scope)
  and the [Dedekind zeta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex).
  It is enough to use cyclotomic fields and classical nonvanishing
  on the line one. We use this input to sum over small determinants.

We have not verified the two external proofs here. The
[abc manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
motivates counting radical deficits. Its one-dimensional estimate
alone would leave the simultaneous exceptional set of the grid
uncontrolled.

## Statement

Fix $\epsilon,B>0$. At an odd prime $p$ take disjoint sets of
$m\ge p^\epsilon$ points each in $\mathbb P^1(\mathbb F_p)$.
Give each label a fixed rational lift with the prescribed reduction,
in primitive integer coordinates. Write $D_{xy}$ for the determinant
of the two vectors, always in row, column order. Let $G$ be a fixed
connected simple bipartite graph with $k>0$ edges and **even degrees**.
Sample all its vertices independently and uniformly on their
respective sides. Write
$$
 F=\prod_{e=xy}D_{xy},\qquad
 \operatorname{sf}(q)=\prod_{\ell:\ v_\ell(q)\text{ odd}}\ell .
$$
For a fixed number field $K$ of degree at most $m^B$, a fixed
$c\in\mathbb Q^\times$ and $T\ge1$ let
$$
 E_T=\{\exists q\in\mathbb Q^\times:\quad
       \operatorname{sf}(q)\le T,\quad cqF\in K^{\times2}\}.
$$
Only the correction $q$ may depend on the entire sample. Put $D$
equal to the smaller of the two side maxima of the vertex degrees.
Let each $\psi_e$ be any nonprincipal multiplicative character modulo
$p$. For all vertex weights $|w_v|\le1$, fixed $\eta>0$ and
$T\le m^{k(1+1/(3D-1)-\eta)}$, there is a fixed $\delta>0$ such that
$$
 \boxed{\quad
 \left|\mathbb E\,\mathbf1_{E_T}\prod_v w_v(x_v)
                  \prod_{e=xy}\psi_e(D_{xy})\right|
       \ll m^{-\delta}.\quad}                                      \tag{1}
$$
All constants are uniform in the lifts, field, twist and characters.
The sample may also be required to be injective on each side at an
additive cost $O_G(1/m)$. For polynomial-height lifts the same result
holds for arbitrary fixed simple bipartite graphs with an edge, using
$D\ge2$ by increasing it if necessary.

In particular, for four sites $G=K_{2,2}$ and $\psi_e=\chi_p$ this
bounds the signed contribution to the Paley fourth trace up to
**every fixed correction exponent below $24/5$**. The [local list argument](#removing-the-degree-loss-by-looking-near-one-edge)
also gives this same per-edge exponent for every graph in (1).
For an even cycle of length $k$, divide the product $P$ on alternating edges by the product
$Q$ on the others. The square class is unchanged. For $T\le
m^{(6/5-\eta)k}$ and sufficiently large fixed $k$ we obtain also
$$
 \sup_{|W|\le1}\left|
  \mathbb E\,\mathbf1_{E_T} W(P/Q)
  -\Pr(E_T)\mathbb E_{u\in\mathbb F_p^\times}W(u)\right|
 \ll m^{-\delta}.                                                   \tag{2}
$$
This is an absolute bound on a restricted measure. Conditioning on
a very rare event could magnify the error.

## Why use a global list?

Suppose first that the lifts have height at most $m^C$, for fixed
$C$. The decisive fact is that almost all repeated factors come
from one small set of integers, chosen before sampling. There is
no need to search over one independent correction for every edge.
After division by listed factors the product test forces at least
one edge to have a short determinant. We keep track of which prime
factors can still couple its two endpoints.

### Repeated and shared prime powers

For every $\lambda>0$ there is a divisor-closed list of at most
$m^\lambda$ positive integers of polynomial size with the following
properties outside an event of probability $O(m^{-\alpha})$ for
some $\alpha>0$.

1. For each edge with $n=|D_{xy}|$ the list contains
   $\prod_{\ell^v\parallel n,\ v\ge2}\ell^v$.
2. For every two distinct edges it contains the gcd of their absolute
   determinants.

We may include products of any fixed bounded number of listed
integers and all their divisors by starting with a smaller exponent.
We use $\tau(n)=m^{o(1)}$ for polynomially bounded integers.

Call a modulus popular if it divides at least $m^{2-3\rho}$ ordered
determinants on the union of the two sides, counting distinct labels
only. There are at most $m^{3\rho+o(1)}$ such moduli. For a fixed
label, having $m^{1-\rho}$ neighbors congruent projectively modulo
$d$ already makes $d$ popular. The neighbors lie in one residue
class because the vectors are primitive. For independent distinct
labels $x,y,z$ the chance that any divisor of $D_{xy}$ also divides
$D_{xz}$ and is unpopular is at most $m^{-\rho+o(1)}$. Fix the
first two labels, enumerate divisors and count third labels. This
argument also works for prescribed sides. For disjoint edges count
unpopular pairs directly with the same divisor bound. This proves
the second property.

For the first, take a fixed large $L$ and a random $L$ by $L$ grid.
Resolve the diagonal arrangement on $(\mathbb P^1)^{2L}$ as in the
[odd boundary calculation](paley-odd-boundary.md#a-divisor-calculation-on-configurations),
this time without fixing three labels. Use as reduced divisor $A$
only the strict transforms of the mixed pair diagonals. The
[diagonal compactification](https://arxiv.org/pdf/math/0611412#page=2)
gives simple normal crossings. The canonical class is $-2H$ plus
an effective exceptional divisor, with $H$ the pullback of the sum
of the coordinate hyperplanes. Truncated Vojta with tolerance one
gives $h_A-N^{(1)}(A)\le3h_H+O_L(1)$ outside a fixed proper closed
set and the boundary. The probability of the excluded configurations
is $O_L(1/m)$ by clearing denominators and the polynomial grid bound.
Here $h_H\le 2CL\log m+O_L(1)$.

At a good prime $\ell$ put $v=v_\ell(D_{xy})$ and
$$
 u=\max_{z\ne x,y}\min(v,v_\ell(D_{xz}),v_\ell(D_{yz}))
$$
over the other sampled labels. The strict transform for this pair
has contact at least $v-u$. Indeed the exceptional clusters
containing both endpoints with positive contact are nested. A
third label in the smallest belongs to all larger ones. Their
total multiplicity is bounded by both contacts with that third
label, since the pullback of each internal diagonal has coefficient
one on its cluster. This uses the same model outside finitely many
fixed primes. Local heights at the omitted places are bounded below.
Thus
$$
 \sum_{x,y}\sum_{\ell\ {\rm good}} (v-u-1)_+\log\ell
                 \le 6CL\log m+O_L(1).                              \tag{3}
$$
Indeed counting each place once removes at most the sum of the
first contacts of the separate components.

One edge has inner sum at most $6C\log(m)/L+O_L(1)$.
For $v\ge2$ we have $v\le2u+2(v-u-1)_+$. The product of the
$\ell^u$ divides the product of at most $2L-2$ triple gcds,
one per possible third label. Except with power-small probability
they are all popular. The remaining excess factor after squaring
costs at most $O_L(m^{12C/L})$. Factors at the fixed bad primes have
only $m^{o(1)}$ possibilities. Include all divisors of these products,
using the squares of the popular moduli. Choose $L$ sufficiently
large, then $\rho$ sufficiently small, to fit the list budget.

If the unlisted density on one edge is $s$, the probability that
all grid edges are unlisted is at least $s^{L^2}$ by
[double Jensen](paley-correction-budget.md#two-counting-observations)
with replacement. We have just bounded this probability by a negative
power, including repetitions among the exceptions. This proves the
first property.

## A uniform estimate as the dividing factor varies

Fix $a\ge1$ and a set of $M$ distinct positive integers $h$, all
polynomially bounded and prime to $p$. For each $h$ put $d=ah$.
On any two subsets of the lifted sets let
$$
 K_{h,xy}=\mathbf1_{d\mid D_{xy}}\,
 \mathbf1_{j\in I}\,\mathbf1_{j\ {\rm prime\ to}\ S}\,
 \psi(D_{xy})j^{it},\qquad j=|D_{xy}|/d ,
$$
where $I$ is an interval in $[1,Y]$, $\psi$ is nonprincipal modulo
$p$, $|S|=O(\log^2 m)$ is a set of primes and $|t|\le m^{O(1)}$.
We claim for the Euclidean operator norm
$$
 \sum_h\|K_h\|\ll m^{o(1)}
       \left(M Y^{5/6}+M^{3/4}\sqrt m\,Y^{1/6}\right).                 \tag{4}
$$
The interval, exclusions and frequency can depend on $h$. We need
only prove this for $Y\le m^{6/5}$ by the trivial norm bound $m$.

Partition by projective residue modulo $d$. Each part lies on an
index-$d$ lattice, the inverse image of a free line modulo $d$.
There is no interaction across parts. A basis divides determinants
by $d$ up to sign, preserves primitivity and is invertible modulo
$p$. A triangular basis keeps heights polynomial. In each block we
therefore use the divided determinant at a cost of a constant phase.

Use dyadic lengths $R,H$ with $R\le H$ after transposition and put
$L=H/R$. Split directions modulo $\pi$ into intervals of width
comparable to $\min(1,Y/(RH))$. A given interval meets only $O(1)$
others across a nonzero entry, in either direction. By Cauchy–Schwarz
it suffices to bound the maximum block norm at each dyadic scale.

### Very unequal lengths

For $L>Y^{2/3}$, primitive directions on the shorter side of a
block have separation $\gg R^{-2}$ by the determinant lower bound.
There are $O(1+Y/L)=O(Y^{1/3})$ such vectors. The same upper bound
applies whenever the shorter set has rank at most one. If $W_h$
is the largest number of labels on either side in one interacting
residue class modulo $ah$, the Hilbert–Schmidt norm in either case
is $O(Y^{1/6}\sqrt{W_h})$. We have
$\sum_h W_h^2\ll m^{2+o(1)}$. For classes of size at least two
count pairs of distinct labels, since $ah$ divides their nonzero
original determinant. For singletons charge one mixed pair witnessing
interaction. Each determinant has $m^{o(1)}$ divisors. Hölder gives
the second term in (4).

For the remaining blocks both sides fit in homothetic
origin-symmetric rectangles of ratio $L$, the smaller having area
$O(Y/L)$, by using one common direction. Transform the small rectangle
to a unit square and take a reduced lattice basis. To see the bounds
directly, take a shortest nonzero vector, extend it to a basis and
subtract its nearest integer multiple from the second vector along
the first. Their angle has sine at least $\sqrt3/2$. Both lengths
are bounded since two independent lattice points lie in the square.
Coordinates in this basis give boxes
$$
 |a'|\le U,\quad |b|\le V,\qquad |c'|\le LU,\quad |d'|\le LV,\qquad
 U\ge V\ge1,\qquad LUV\ll Y .
$$
Indeed the inverse lengths control both coordinates and their product
is comparable to the area. Restoring the original plane gives a
unimodular basis. The primitive directions with a zero short
coordinate cost $O(\sqrt{LY})=O(Y^{5/6})$ by the box cardinalities.

### Many shifted Fourier samples at once

Take $1\le X\ll Y$ and a sequence $f(n)$ supported on
$0<|n|\ll X$ given by the character, prime exclusions, imaginary
power of $|n|$ and interval restriction above. Write
$S_X(\alpha)=\sum_n f(n)e(\alpha n)$ with $e(u)=\exp(2\pi i u)$.
For $p\nmid q$ of polynomial size and polynomial $|\gamma|$,
$$
 \sum_{b\bmod q}|S_X(b/q+\gamma)|^2
               \ll m^{o(1)}qX(1+X|\gamma|).                         \tag{5}
$$
The left side equals $q$ times the squared norm of the residue sums
modulo $q$. Split by $g=\gcd(n,q)$ and sign. Multiplicative Parseval
modulo $q/g$ gives an average of squares of character sums with
length parameter $O(X/g)$ and frequency $\pm g\gamma$. The auxiliary
twists stay nonprincipal after multiplication by $\psi$. The
[localized Mellin estimate](paley-short-twisted-intervals.md#a-localized-mellin-estimate)
bounds each square by $m^{o(1)}(X/g)(1+X|\gamma|)$. The imaginary
power translates the vertical argument by a polynomial amount.
Deleting the Euler factors at $S$ costs at most
$\exp(O_\nu(\sum_{\ell\in S}\ell^{-1/2-\nu}))=m^{o(1)}$
on the line $1/2+\nu$, since the sum is $O_\nu((\log m)^{1-2\nu})$.
All parameters are polynomial and $m\ge p^\epsilon$, so the Mellin
proof applies by reducing $\nu$. Sum over divisors. Partial summation
gives (5) also for $X^{-1} S_X'$.

For $1\le P_0\ll X^{2/3}$ and every real $\theta$ we claim
$$
 \sum_{P_0\le u<2P_0}\frac1u\sum_{j\bmod u}
     |S_X((\theta+j)/u)|^2\ll m^{o(1)}X^{5/3}.                       \tag{6}
$$
All auxiliary denominators below are $O(X^{2/3})$ or
$O(\sqrt{uX})$ when $u\le 2X^{1/3}$, hence less than $p$ for
large $m$. Bounded $X$ is immediate.

For $P_0\le X^{1/3}$ write $\theta=A/q+\beta$ with
$q\le\sqrt{X/u}$ and $q|\beta|\ll\sqrt{u/X}$. At one $u$ the
normalized sum is the sum of squared residue sums modulo $u$ with
additive phase $\theta/u$. Split into $q$ parts modulo $uq$, paying
$q$ by Cauchy–Schwarz. The rational phase is now constant. By (5)
at modulus $uq$ this costs $m^{o(1)}qX(1+X|\beta|/u)
\ll m^{o(1)}X^{3/2}u^{-1/2}$. The sum over $u$ suffices.

For larger $P_0$, partition the circle into cells of length comparable
to $1/X$. The sum of the squared suprema of $S_X$ is $O(X^2)$,
by applying on each cell $J$ the inequality
$$
 \sup_J |S_X|^2\ll X\int_J (|S_X|^2+X^{-2}|S_X'|^2)
$$
and then Parseval. Cells containing $O(1+P_0^2/X)$ sample points
with multiplicity cost $O(X^2/P_0+XP_0)$, sufficient here.

In a cell about $\alpha$ with multiplicity $M_0$ above a large
constant times $1+P_0^2/X$, the contributing integer pairs $(u,j)$
satisfy $|u\alpha-j-\theta|\ll P_0/X$ using suitable representatives.
They lie on one line. Otherwise triangulating their convex hull,
including all points as vertices, gives area $\gg M_0$, exceeding
the area of the strip in this range of $u$. Each $u$ occurs at most
once. A primitive direction $(q,b)$ with $q>0$ therefore satisfies
$$
             q\ll P_0/M_0,\qquad
      |\alpha-b/q|\ll P_0/(M_0qX)
$$
by subtracting the extreme points. Group $M_0$ dyadically. For a
fixed $q$ these cells lie in intervals of radius $O(H_0/X)$ around
$b/q$, with $H_0=P_0/(M_0q)\gg1$. Use the cell integral inequality
and (5) for both functions, integrating over these intervals. The
sum of squared suprema is $\ll m^{o(1)}qX H_0^2$. Multiply by
$O(M_0/P_0)$ and sum over $q\ll P_0/M_0$ to obtain
$m^{o(1)}XP_0/M_0$. This proves (6).

### Using one frequency for different short coordinates

When $LV^2\le Y^{2/3}$, split by the signs of the short coordinates
$b,d'$ and fix $g=\gcd(|b|,|d'|)$. Put $b=gB_1,d'=gD_1$.
On the rows write $a'=r+B_1 i$ and on the columns $c'=s+D_1 j$,
with complete residue ranges. These are separate reindexings on
each side for this fixed $g$. Use zero blocks when $B_1,D_1$ are
not coprime. The reduced determinant is
$$
             g(D_1r-B_1s+B_1D_1(i-j)).
$$
Drop all magnitude and primitivity constraints on $i,j$ by
compressing the corresponding convolution on the integer line.
Its sequence after division by $g$ is common to all such blocks,
with $X=Y/g$, or zero if $g$ meets $S$ or $p$. Values $g>Y$ give
nothing. At a **single** Fourier frequency $\theta$ in $i,j$, for
each $B_1,D_1$ the residues $D_1r-B_1s$ run once through all
classes modulo $u=|B_1D_1|$. By additive Parseval the squared
Frobenius norm of this part of the symbol is the inner normalized
sum in (6), with a possible common sign on $\theta$. There are
$m^{o(1)}$ factorizations of each $u$ and
$u\le Y^{2/3}/g^2\le X^{2/3}$. Summing dyadically by (6) bounds the
full squared symbol norm by $m^{o(1)}X^{5/3}$. Plancherel gives
the required operator bound. Summing over $g$ costs only $m^{o(1)}$
by Cauchy–Schwarz on the restrictions $g\mid b$ and $g\mid d'$,
since each nonzero short coordinate has that many divisors.

### The other boxes

If $LV^2>Y^{2/3}$ then $U\ll Y^{2/3}$. Apply the
[lattice multiplier calculation](paley-rational-height-operator.md#a-mean-square-for-the-multiplier).
For two distinct rows let $D_0$ be their absolute determinant,
prime to $p$. The two determinants against the varying column
range over the lattice $n\equiv\kappa n'\bmod D_0$ for a unit
$\kappa$. The [basis count](paley-rational-height-operator.md#why-use-two-determinants)
gives $O(U^2/D_0)$ ordered row pairs per multiplier, since their
ordinary lengths are $O(U)$. Use a smooth majorant
$W(c'/(LU),d'/(LV))$ from the
[logarithmic Fourier calculation](paley-rational-height-operator.md#a-common-majorant-for-the-varying-smooth-weights).
The enlarged sum of outer products dominates the original Gram
matrix. Its diagonal has operator norm $O(LY)\ll Y^{5/3}$.

The multiplier mean square is $m^{o(1)}Y^2$ in these boxes.
With individual log frequencies and signs fixed, split the two
determinants at their common gcd with $D_0$. In stratum $g\mid D_0$,
Parseval modulo $D_0/g$ gives an average of products of two squared
character sums, each at most $m^{o(1)}Y/g$ by the Mellin estimate
at zero additive frequency. The multiplier lifts at most $g$ times.
The interval restrictions stay inside these individual sums and
one factor uses the conjugate character. The smooth box weights
have a common Fourier majorant of integral $m^{o(1)}$ with a small
polynomial moment as in the linked calculation. The simultaneous
log derivative is still the physical Euler derivative after diagonal
rescaling. One transverse derivative integrates along a straight
line in the rescaled compact box. A second costs at most a fixed
power of $m$ since all matrix entries and inverses are polynomially
bounded. These give the same integrable majorant with a polynomial
high frequency cutoff. Cauchy–Schwarz in the Fourier integral and
the divisor bound preserve the estimate. Summing $U^2/D_0$ over
$D_0\ll UV$ gives off-diagonal Hilbert–Schmidt norm at most
$m^{o(1)}UY\ll m^{o(1)}Y^{5/3}$. Taking square roots proves
the remaining part of (4).

## Keeping the field test exact

Let $\mathcal H$ be the kernel of the map on rational square classes
induced by $K$. Its dimension is at most $B\log_2 m$ by the degree
of a multiquadratic field. A correction succeeds precisely when
$\operatorname{sf}(gF)\le T$ for some $g$ in $[c]^{-1}\mathcal H$.
Signs can be absorbed in $q$. Take unsigned squarefree representatives,
retaining those of size at most $T$ times the maximum possible $|F|$.
This misses no successful class, by submultiplicativity. If there
are none the claim is immediate.

Write $\mathcal G$ for the retained set. The
[pivot argument](paley-correction-budget.md#two-counting-observations)
gives $|\mathcal G|=m^{o(1)}$. Its union $S$ of prime supports has
size $O(\log^2 m)$ by taking a basis for their span from the retained
vectors, each with $O(\log m)$ primes. Enlarge the list $\mathcal L$
above to include polynomially bounded integers supported on the
primes of **each individual** $g$ and required products with the
earlier list. For each $g$ this costs $m^{o(1)}$ by the same pivot
counting estimate. Retain $|\mathcal L|\le m^\lambda$ by starting
with a smaller exponent and include $1$.

Write $|D_e|=s_e n_e$ where $s_e$ contains the full powers of primes
in $S$ and $n_e$ has none. Put
$$
 R=\min_{g\in\mathcal G}\operatorname{sf}\left(g\prod_e s_e\right),
 \quad r(s)=\min_{h\mid s,\ h\in\mathcal L}s/h,\quad N=\prod_e n_e .
$$
The event is exactly $R\operatorname{sf}(N)\le T$. On the good
samples of the global list lemma,
$$
                       \prod_e r(s_e)\le R.                          \tag{7}
$$
Indeed choose a minimizer $g$. Remove from each $s_e$ the powerful
part, the primes shared with another edge and the primes of $g$,
taking their union. The removed divisor is listed, by divisor
closure and the bounded products. The residues are pairwise coprime,
squarefree and prime to $g$. Their product divides $R$.

For $Z\ge1$ the number of possible $s$ with $Z\le r(s)<2Z$ is at
most $m^{\lambda+o(1)}Z^{1/2}$. Factor $s$ as a listed divisor
times an $S$-supported integer below $2Z$. Count these integers
using Rankin's bound at $1/2+\nu$ and the Euler product estimate
following (5), then let $\nu$ decrease. This cost matters because
$S$ can contain more than a constant times $\log m$ primes.

### Finite differences on full prime powers

Use one atom $(e,\ell^b)$ for each full power $\ell^b\parallel n_e$,
$b>0$. Write $A$ for the set of atoms and $d(V)$ for the product
of the powers in $V\subseteq A$. With $N$ held fixed, set
$$
 f(V)=\mathbf1_{\{R\operatorname{sf}(d(V)) N/d(V)\le T\}} .
$$
Then
$$
 \mathbf1_{E_T}=f(A)=
      \sum_{U\subseteq A}\sum_{V\subseteq U}(-1)^{|U|-|V|} f(V).     \tag{8}
$$
This follows by summing over the supersets of each $V$. If a prime
occurs just once in $d(U)$, deleting or retaining its sole atom
does not change $f(V)$, since the squarefree part and the quotient
change by reciprocal factors. Thus the entire inner sum vanishes.

Let $a_e$ be the product of the atoms of $U$ at edge $e$.
In a surviving term each $a_e$ is listed on good samples. Its
prime powers are powerful or shared. For a fixed choice of $a_e$,
the exact test for the presence of these atoms is
$a_e\mid n_e$ and $\gcd(a_e,n_e/a_e)=1$. The inner subsets $V$
are determined by the prime factorizations of the $a_e$, with
$m^{o(1)}$ choices. For
$j_e=n_e/a_e$ every surviving nonzero term satisfies
$$
                 \prod_e j_e r(s_e)\le T                            \tag{9}
$$
by (7) and $d(V)\mid\prod_e a_e$. We may restrict to listed $a_e$
and impose (9) on dyadic lower endpoints. This preserves (8) on
good samples. For all other samples the modified expression has
absolute value $m^{o(1)}$, since there are only
$3^{\sum_e\omega(n_e)}=m^{o(1)}$ pairs of nested subsets. We can
pay the exceptional probability before taking character sums.

## Choosing which edge to estimate

Take dyadic ranges $j_e\asymp m^{y_e}$ and $r(s_e)\asymp m^{z_e}$,
using their lower endpoints, with $y_e,z_e\ge0$.
By (9), $\sum_e(y_e+z_e)\le\log_m T$. We may assume
$$
                  y_e+z_e/2\ge1-\zeta                              \tag{10}
$$
for arbitrarily small fixed $\zeta>0$, taking $\lambda$ sufficiently
small afterwards. Indeed a violation allows at most
$m^{y_e+z_e/2+2\lambda+o(1)}$ determinant magnitudes by the count
of $s_e$ above. For a fixed signed determinant, fix the longer
primitive vector. All solutions for the shorter one differ by
integral multiples of that vector and at most three have the required
length. Both orientations therefore cost only $O(m)$ pairs per
determinant. The omitted tuples cost a negative power by the pointwise
bound after (9).

For now fix all outer choices $a_e$, inner subsets $V$ and dyadic
ranges. Write
$$
 b(y,z)=\max(5y/6+z/2,1/2+y/6+3z/8),\quad
 c_e=\min(1,b(y_e,z_e)).
$$
Choose one edge $e=xy$, taking $x$ on the side of maximum degree
at most $D$. Fix all vertices except $x,y$. Apart from the global
cutoff, all other edge factors have become row weights, column
weights or constants. Partition the possible rows according to the
values of $s_f$ on all other edges $f$ incident to $x$. For each
selected $s_e$, inside each part $R$ depends only on the column.
The remaining cutoff $f(V)$ is a comparison of $j_e$ times a row
factor and a column factor with a constant.

This comparison separates by Fourier inversion in the logarithm,
at a cost $m^{o(1)}$. In detail, the quantity compared with $T$ in
(8) is a positive integer of polynomial size. Replace $T$ by
$\lfloor T\rfloor+1/2$, use a smooth step in log coordinates of
width $m^{-C'}$ for sufficiently large fixed $C'$, and cut it off
below the least possible argument. Its Fourier transform has
integral $O(\log m)$ by the bounds $O(\log m)$ at zero,
$O(1/|t|)$ by one integration by parts and $O(m^{C'}/t^2)$ by two.
The tail past a sufficiently large polynomial frequency costs any
prescribed inverse power. All row and column phases have modulus one.

The kernel left for $e$ has (4) with $d=s_e a_e$, exclusions
$S\cup\{\ell:\ell\mid a_e\}$ and $Y=2m^{y_e}$. Indeed coprimality
of the remaining quotient enforces both the exact $S$-part and the
full prime powers. Discard $p\mid d$ as impossible. Summing over
$s_e$ uses (4) with $M\le m^{z_e/2+\lambda+o(1)}$, giving the
unnormalized bound $m^{b(y_e,z_e)+\lambda+o(1)}$. The disjoint row parts cost
the square root of their number by Cauchy–Schwarz applied to the
row norms. The trivial normalized bound of one is available on the
whole term. We obtain the upper bound
$$
   m^{-1+c_e+\frac14\sum_{f\ne e,\ f\ni x} z_f+O_G(\lambda)+o(1)}.   \tag{11}
$$

By (10),
$$
 c_e+z_e/4\le 5(y_e+z_e)/6+\zeta .
$$
For the first piece of $b$ this is immediate. For the second,
bound the minimum by $3/7$ times $1$ plus $4/7$ times the
second piece. After adding $z_e/4$ and subtracting $5(y_e+z_e)/6$
this is
$$
 \tfrac57-\tfrac{31}{42}y_e-\tfrac{31}{84}z_e
 \le -1/42+(31/42)\zeta .
$$
Each $z_f$ is charged in (11) at
most $D-1$ times as the selected edge varies. Also
$z_f/2\le y_f+z_f-1+\zeta$. The sum of the costs after $-1$ in
(11), before the error terms, is therefore at most
$$
 \tfrac56\log_m T+\tfrac{D-2}2(\log_m T-k)+O_G(\zeta).
$$
This is strictly below $k$ by a fixed margin at the budget in (1)
for sufficiently small $\zeta$. Select an edge at or below the
average. Summing over all listed choices, inner subsets and dyadic
ranges costs at most $m^{k\lambda+o(1)}$. Taking $\lambda$ small
enough proves (1) in a bounded chart.

### Removing the degree loss by looking near one edge

There is a stronger form of (1). On any $l\ge1$ designated edges
keep nonprincipal character factors, and allow arbitrary functions
of the two labels of modulus at most one on every other edge. The
same conclusion holds up to
$$
                    T\le m^{k+(1/5-\eta)l}.                         \tag{12}
$$
In particular every fixed connected simple graph as in (1) with
all edges tested admits the cycle exponent per edge. The argument
above suffices for cycles and avoids the following extra lemma.

**Local list.** Let $\mathcal D$ be a fixed list of size
$m^\tau$ or smaller for sufficiently small $\tau>0$. Call a pair
short if some $d\in\mathcal D$ divides its determinant with
$|D_{xy}|/d\le Y_0=m^{6/5}$. For any fixed small $\xi>0$, outside
a power-small sample exception the $S$-parts $s_f$ on a short edge
and on every incident edge belong to one global list of size at
most $m^\xi$. We require divisors in $\mathcal D$ to have polynomial
size. As before $|S|\ll\log^2 m$.

To prove this, discard short pairs whose length ratio exceeds
$m^{1/4}$, using the sup norm in the original chart. For a fixed
larger vector and $d$, two possible smaller vectors are projectively
congruent modulo $d$ and have determinant at most
$2dY_0m^{-1/4}$ in absolute value. This follows by expanding through
a coordinate of maximal absolute value of the larger vector. Fix
one of the candidates of greatest length. Every signed determinant
with it costs at most three candidates. The resulting bound
$O(1+Y_0m^{-1/4})$ per larger vector and $d$ saves a power.

Fix $x,d$ and write $P_{x,d}$ for possible $y$ satisfying the short
condition at $d$ and $\|y\|\le m^{1/4}\|x\|$. Any two members satisfy
$$
             d\mid D_{yy'},\qquad |D_{yy'}|\le2dY_0m^{1/4}.          \tag{13}
$$
For random labels $y,z$ the probability that $y\in P_{x,d}$ and
the **radical** of the $S$-part of $D_{yz}$ is unlisted will be
$O(m^{-\alpha})$ for a fixed $\alpha$ independent of $\tau$.

Indeed choose small $\theta>0$, then a fixed integer $L_0>2/\theta$.
Include all divisors of products of one member of $\mathcal D$, at
most $L_0$ popular moduli, an integer up to $m^\theta$, and boundedly
many primes of $S$ above $m^{1/12}$. The last number is bounded
by the fixed determinant height exponent times twelve. The list
fits any prescribed small exponent by taking $\theta$ small, the
popularity parameter still smaller, then $\tau$ small. If the
probability in question is $s$, Jensen gives at least $s^{L_0}$
for one $y$ and independent $z_1,\ldots,z_{L_0}$ all passing the
same unlisted test. Discard collisions and triples with an unpopular
shared gcd as in the global list argument.

At each step remove primes dividing $d$, primes above $m^{1/12}$
and those shared with an earlier determinant against $y$. The
fresh primes have product above $m^\theta$ or the radical would
have been listed. Choose disjoint subproducts $u_i$ of the fresh
primes, stopping as soon as their product $Q$ exceeds $m^{3/2}$.
We have $Q\le m^{19/12}$. The number of possible tuples is at most
$$
 m^{19/20}\prod_{\ell\in S}(1+L_0\ell^{-3/5})=m^{19/20+o(1)}
$$
by weighting squarefree products by $Q^{-3/5}$. Given the $z_i$
and these subproducts there is at most one $y$. Two solutions would
have $dQ\mid D_{yy'}$ by projective congruence, contradicting (13)
for distinct labels. This bounds $s^{L_0}$ by a negative power
independent of $\tau$.

To apply the bound when $z$ is the opposite endpoint of the short
edge itself, we need an independent choice of $x$. Call $y$ covered
if at least a fraction $m^{-\alpha/3}$ of all $x$ have
$y\in\bigcup_{d\in\mathcal D}P_{x,d}$. Short pairs with an uncovered
endpoint cost a negative power by averaging, after the length
exceptions. For a random pair $y,z$ with covered $y$ the unlisted
event costs $O(m^{\alpha/3+\tau-\alpha})$ by averaging the preceding
bound over an independent $x$. Take $\tau<\alpha/3$. This covers
all incidences, including the selected edge itself, by a fixed union
bound. Incorporating its powerful part by the global list lemma
recovers the full $S$-part. Start with sufficiently small list
exponents so the resulting list still fits $m^\xi$.

**Applying the lemma.** Use (8) through (10) as before. Every
untested edge uses at least $1-\zeta$ of the logarithmic budget.
For sufficiently small $\zeta$ at least one tested edge therefore
has $y_e+z_e\le6/5-\eta/2$. This makes it short, since the product
of $a_e$ with a listed divisor attaining $r(s_e)$ can be used as
$d$. The two dyadic factors of two are absorbed for large $m$.
Use as $\mathcal D$ all such products, choosing the global list
exponent $\lambda$ last.

Impose the local list condition on just this edge and its neighbors.
This changes only a power-small contribution by the pointwise bound
after (9). Enumerate their $s$ values at total cost $m^{O_G(\xi)}$.
All remaining $s$ values are fixed once the other vertices are
fixed. Apply the single-modulus case of (4) to the tested edge.
Its normalized exponent before the list costs is at most
$$
                -1+\max(5y_e/6,1/2+y_e/6),
$$
strictly negative with fixed slack. Choose $\xi$ and then $\lambda$
small enough. This proves (12) in a bounded chart. The height
removal below also applies to (12).

### Long cycles

For (2) use the restricted expansion after (10) and multiply it
by the centered bounded test. Expand that test in multiplicative
characters. Each nonconstant term tests every edge by a nonprincipal
character. Enumerate all $s_e$ and use one logarithmic Fourier
integral as above. Each term now has the form of a cycle trace.
After summing over $s_e$, an operator factor costs at most
$m^{b(y_e,z_e)+\lambda+o(1)}$. We have
$$
 b(y_e,z_e)\le5(y_e+z_e)/6+\zeta
$$
by (10) and nonnegativity. Indeed the second piece needs only
$1/2\le 2y_e/3+11z_e/24+\zeta$. Use operator norms on $k-2$ factors and Hilbert–Schmidt
norms on two. Each replacement costs at most one extra power of $m$
using the trivial Hilbert–Schmidt bound $m$ per $s_e$.
After normalization and summing all listed data each nonconstant
coefficient costs at most
$$
              m^{2-5\eta k/6+O_G(\zeta+\lambda)+o(1)} .
$$
By Parseval the Fourier coefficients of the test have total absolute
mass at most $\sqrt{p-1}$. Take $5\eta k/6>2+1/(2\epsilon)$ before
choosing $\zeta,\lambda$. This proves (2). The exceptional sets
were charged against the bounded test before Fourier expansion.

## Removing the height restriction

Assume now that $G$ is connected and even at each vertex.
Choose three distinct positions in a sample and measure the
logarithmic heights after sending those labels to $0,1,\infty$.
Collisions cost $O_G(1/m)$. We first show that for some fixed $A$
the probability of success with any such normalized height above
$A\log m$ is power-small.

For a complete six by six grid, with product $F_0$, we use the
following consequence of the [large height argument](paley-correction-budget.md#removing-the-height-assumption).
For every fixed $C_0$ the probability that
$[q F_0]\in\mathcal H$ for some $\operatorname{sf}(q)\le m^{C_0}$
and normalized height sum above $A_0\log m$ is power-small for
$A_0$ sufficiently large. To see the precise scope take $r=6$ in
the proof beginning at equation (4) there, replacing $bC$ by $C_0$.
The boundary estimate at this step requires even $r\ge6$.
For any fixed number of independent grids the truncated estimate
on the product of their compactifications has coefficient
$1/(3\cdot12^3)$ on the sum of the heights outside a fixed proper
locus. A single grid then costs $O(1/m)$ in exceptions. Separated
dyadic height ranges force independent kernel classes, so there
are $O_B(\log m)$ ranges. Within one range of mass at least
$m^{-1/2}$, successive rejection of the exceptional polynomials in
$2l$ grids has conditional cost $O_l(m^{-1/2})$ per rejection.
A kernel product equal to one requires a fixed fraction of
rejections by the lower height estimate. For sufficiently large
fixed $l$ this contradicts the collision lower bound $m^{-B}$
for two independent products of length $l$. This argument needs
no smallness of $C_0$.

The lower bound on height above needs the stated six labels per
side. Four would fail even for the rational square class of an
entire grid. Normalize the rows to $0,1,\infty,t$ and write
$$
 f(X)=X(X-1)(X-t),\qquad R(X)=(X^2-t)^2/(4f(X)).
$$
Multiplication gives the duplication identity
$$
 f(R(X))=f(X)\left(
 \frac{(X^2-t)(X^2-2X+t)(X^2-2tX+t)}{8f(X)^2}\right)^2 .
$$
Fix the other three columns. Starting at a sufficiently large
rational height, iterating $R$ on the last column keeps the grid
square class fixed while the height tends to infinity. Indeed this
degree-four morphism satisfies $h(R(x))=4h(x)+O_t(1)$, since its
homogeneous forms have no common root for $t\ne0,1$. The fixed
parameters can be chosen so any proposed proper exceptional locus
on the normalized configuration space meets the remaining line in
a finite set. Thus excluding such a locus cannot restore a positive
multiple of total height in this four-row example.

If the high success density for $G$ is $\rho$, sample six copies
at every position. With probability at least $\rho^{6^{|V(G)|}}$
all transversals are high successes, by duplicating each variable
in turn and applying Jensen to the sixth power. For one edge hold
other positions fixed and multiply the 36 relations obtained by
varying its ends. The twist and every other edge disappear modulo
squares because their multiplicities are even. Simplicity leaves
the complete six by six product on the chosen pair of positions
with correction at most $T^{36}$. Apply the preceding grid bound
to every edge. Except with power-small probability all these grids
have polynomial height in their respective charts. Adjacent grids
share six labels, three of which determine a change of coordinates
of polynomial height by the three-point formula. Connectedness
gives one chart of polynomial height, then the same bound in the
normalization of any transversal. Take $A$ sufficiently large for
a contradiction. Repetitions in the amplified experiment were
discarded only after the Jensen bound.

### A disjoint decomposition for signed sums

A chart depending arbitrarily on the sample cannot simply be used in
a signed estimate. For each possible normalizing triple $t$ let $C_t$
be the labels of primitive height at most $m^A$ in that chart.
Fix a small $\sigma>0$. Low tuples whose first triple has
$|C_t|<m^{1-\sigma}$ cost $O(m^{-\sigma})$ since at least one
independent position remains. In the other case a random triple
from the union of labels lies in $C_t$ and is distinct with
probability $\gg m^{-3\sigma}$. Its chart contains the whole tuple
at polynomial height with a fixed enlarged exponent. By independent
sampling and a union bound, $O(m^{4\sigma})$ such enlarged chart
sets cover every remaining low tuple, each tuple in at least one
set.

Remove labels in intersections of size at most two between these
sets, at most $O(m^{8\sigma})$ labels. Assign each remaining covered
label to a single covering chart. For a covered tuple the assigned
chart of every position shares three labels with the chart covering
the tuple. Hence the entire product of assigned cells lies at
polynomial height in a single chart by the three-point formula.
Sum over all disjoint cell products admitting this bound, using the
original normalization. Any extra tuples included are harmless,
since we apply the signed estimate to each complete product and
only bound the uncovered successful tuples absolutely.

Changes of coordinates and restoration of primitive vectors
preserve $E_T$ because the degrees and $k$ are even. The projectivity
of three labels with distinct reductions has good reduction. In
(1) it introduces only global and vertex phases, and in (2) these
factors cancel identically. The bounded-height proof on subsets
uses denominator $m$ throughout. In the list lemma one may extend
the chart outside these cells by any small representatives of the
remaining distinct reductions. The height exponent is independent
of $\sigma$. Choose $\sigma$ so small that $O(m^{4|V(G)|\sigma})$
cell products still preserve a power saving. This proves (1) and (2).

## What remains at the Paley prime

For the ordinary Paley matrix $P_0$ on disjoint affine sets, the
normalized fourth trace is
$$
 \frac{\operatorname{tr}((P_0P_0^\ast)^2)}{m^4}
  =\mathbb E\,\mathbf1_{E_T^c}\chi_p(F)+O(m^{-\delta}).
$$
This follows from (1) for $K_{2,2}$, since the homogeneous vertex
factors cancel. The left side dominates the fourth power of the
relative discrepancy. The missing inequality is an upper bound by
a negative power on the **complementary signed expectation** for
every pair of sets, possibly after a suitable choice of lifts.
The estimates above give no lower bound on how many four-cycles
admit a small correction. They leave unrestricted Paley open.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDivisorLists.lean)
checks the finite difference inversion, the isolated-atom cancellation
given invariance under the toggle, contact arithmetic, direction and
exponent inequalities, and finite budget estimates. The
[integer probe](../../../scripts/probes/probe_paley_divisor_lists.py)
checks 8,788 data sets at 27,186 thresholds including 485,366
outer coefficients. The geometric and analytic results, in
particular (1), (2) and (4), are written and conditional.
