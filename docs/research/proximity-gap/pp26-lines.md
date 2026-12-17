# When does a list bound control an entire syndrome line?

For a length $n$ Reed–Solomon code of dimension $1\le k\le n-2$, write
$r=n-k$ and $e_*=r-1$. At this boundary a witness needs $k+1$ hits.
Let $L_m(e)$ be the largest closed list at $e$ errors and width $m$.
Write $M_v(e)$ for the largest number of bad affine scalars at width $v$.
A scalar $z$ is bad if the fold $u+zw$ agrees with a codeword on at least
$n-e$ sites on which $u,w$ have no joint explanation. Both widths may
be arbitrary positive integers.

* **Smooth cosets.** $M_v(e)\le nL_m(e)$ for every $e\ge e_*$.
  The factor $n$ is sharp on a smooth octagon at $k=4$.
* **Arbitrary grids.** At $e_*$ even $nL_m(e_*)$ can be much too small.
  The eight-site example below has $M_v(3)=56$ and $L_m(3)=3$.
  At half rate the ratio can grow exponentially over large fields.

The first inequality is [proved in Lean](../../../ArkLib/Research/ProximityGap/Frontier/ProductCircuitTransfer.lean).
The sharpness, counterexample and asymptotic statements below are written
proofs with an [integer and finite-field verifier](../../../scripts/probes/probe_pp26_lines.py)
for the finite computations. The same-radius question on smooth cosets
with **more** than $k+1$ required hits remains open in general.

## One list budget and two radii

For an injective grid $D$ avoiding zero, let $\pi_D$ count distinct products
of $k+1$ sites. For each product choose one set $S$ in its fibre and put
$P_T(X)=\prod_{x\in T}(X-x)$. Use $P_S(x)/x$ as the centre. The polynomials
$(P_S-P_T)/X$ in that fibre are distinct, have degree below $k$ and
agree with the centre on $T$. Replication gives the same lower bound
at every positive width. Thus
\[
 H=\binom n{k+1}\le \pi_D L_m(e_*).
\]
For a coset $aG$ all products lie in $a^{k+1}G$, so $\pi_D\le n$.

A nonjoint hit set contains a nonjoint $(k+1)$-subset. Interpolate both
rows on any $k$ of its sites and add a site where the pair fails.
No such subset works for two distinct scalars, by subtraction.
Consequently $M_v(e)\le H$ even when $e>e_*$, since a nonjoint set
always has more than $k$ sites. Monotonicity of the list gives the
same-radius claim. At $t>k$ hits, the stronger
[circuit count](../../../ArkLib/Research/ProximityGap/Frontier/CircuitDensity.lean)
and [width stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean)
give
\[
 M_v(n-t)\binom{t-1}k\le H\le \pi_D L_m(e_*).
\]
Here the right side still uses the boundary list. On a smooth octagon
in large characteristic the [boundary list](syndrome-flat-list-profile.md)
is seven and $H=56$ is attained, giving equality with $nL_m(3)$.

## Why small lists alone do not suffice

Use syndrome columns $h_x=c_x/Z_D'(x)$ with $c_x=(1,x,\ldots,x^{r-1})^T$
and $Z_D=\prod_{x\in D}(X-x)$. The leading coefficient in Lagrange interpolation shows
that each row kills all codewords. Vandermonde gives rank $r$, so the
kernel is the code. Word agreement off $T$ is equivalent to the syndrome
belonging to $W_T=\operatorname{span}\{c_x:x\in T\}$.

For $|T|=r-1$, $W_T$ is the hyperplane whose normal $\lambda_T$ is the
coefficient vector of $P_T$. For $q>H^2$ one can choose syndromes $a,b$
so that
\[
 \lambda_T(b)\ne0,\qquad
 \lambda_T(a)\lambda_U(b)-\lambda_U(a)\lambda_T(b)\ne0
 \quad(T\ne U).
\]
Indeed the normals are pairwise nonproportional, so these are nonzero
polynomials of degrees one and two. The union bound for uniform $a,b$
is $(H+2\binom H2)/q<1$. Lift the syndromes to two received rows.
Every $W_T$ now gives its own label $-\lambda_T(a)/\lambda_T(b)$.
The direction $b$ excludes a joint explanation. Any smaller support
extends to at least two such $T$, and on $T$ the representation is
unique. Hence **all $H$ successful folds have singleton lists**.
This refines the [boundary witness](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryListMcaSeparation.lean)
by specifying its incidence pattern.

An affine codeword line $f+zg$ with $h$ joint hits has $h\le k$.
Each remaining site can agree with it for at most one scalar. Thus
one such line covers at most $\lfloor(n-h)/(k+1-h)\rfloor\le r$
labels, even allowing lines with fewer than $k$ joint hits.
At least $\lceil H/r\rceil$ lines are necessary.

## A grid with first failures at three and four errors

Take $k=4$ and $D=(0,1,3,7,12,20,30,44)$ in characteristic
**greater than 469,437,408**. This grid contains zero. The three
relevant comparisons, valid at all positive widths, are

| Errors | Worst list | Most bad affine scalars |
|---:|---:|---:|
| 2 | 1 | 6 |
| 3 | 3 | 56 |
| 4 | 70 | 56 |

**Three errors, upper list bound.** Two distinct errors with equal
syndromes differ by a nonzero codeword. Their supports have union
of size at least five. Four such errors must have four triple supports
meeting pairwise in at most one site, or one pair and three such triples
disjoint from the pair. The verifier tests all **42,840** families of
the first kind and **3,360** of the second. The four cubic locator
normals have rank four in the first case. In the second, append the
coefficient rows of $Q,XQ$ for the pair locator $Q$ to the three cubic
normals. A nonzero four-row minor always exists. The largest absolute
chosen minor is 446,143,632. Each component of a common syndrome must
therefore vanish, impossible for distinct errors of weight at most three.

**Attainment.** With indices starting at zero, the supports
$(0,1,2),(3,4,5),(0,6,7)$ each represent
$(13825,-117600,-2212560,-8497440)$ using the unscaled columns.
All nine coefficients are nonzero. The verifier solves exactly and
checks all four coordinates, with reduced numerators and denominators
of magnitude at most 973,728. Lifting gives a list of three.
At two errors, distance five gives uniqueness. At four errors, each
four-site set determines a unique interpolant, and the centre $x^4$
attains all 70 by subtracting the monic four-site locators.

**An explicit line.** For $a=c_2,b=c_5$ use the received rows
\[
\begin{aligned}
 u&=(1584000,2606230,-1693710,-110630,0,0,0,0),\\
 w&=(-5068800,-5212460,-6774840,2212600,0,0,0,0).
\end{aligned}
\]
These use interpolation at 2 and 5 on the first four sites scaled by
$Z_D'(x)$. All 1,540 separation determinants for $-P_T(2)/P_T(5)$
are nonzero with magnitude at most 68,796,000. Thus the line attains 56
at three errors, and the circuit bound keeps it maximal at four errors.
Replicating the scalar witnesses attains the lower bounds at any width.

The minimum cover uses exactly 14 affine codeword lines. Identify
the indices with $\mathbb F_2^3$. Each triple lies in exactly one of
the 14 affine planes, completed by the xor of its three indices.
Interpolate the two received rows on the complement of each plane.
For each triple $T$ the corresponding four-site complement lies in
$D\setminus T$, hence its interpolated line gives the unique folded
codeword there. The previous lower bound gives $56/4=14$.

**Two errors.** Apply the [octagon secant argument](octagon-mca-threshold.md)
before any use of smoothness. Dependent endpoint syndromes give at
most one bad label. Otherwise project the eight vertices $[c_x]$ from
the syndrome line. With two vertices on the line only those two can
contribute, by four-column independence. With one, the other fibres
have size at most two, giving at most $1+3$ labels. With none, each
fibre has size at most three and each pair within a fibre gives one
distinct projective secant hit. Seven hits require $3+3+2$.
For disjoint triples $T,U$ and remaining sites $x,y$, this requires
\[
 P_T(x)P_U(y)-P_T(y)P_U(x)=0.
\]
All **280** determinants are nonzero with maximum absolute value
469,437,408. Six hits occur by intersecting the planes on any two
disjoint triples. This line misses all vertices and meets their six
secants at distinct points. Put an unused point at infinity. Width
stability gives the result.

**Tolerance.** Let $p=21\cdot2^{128}+1$. The verifier checks
$5^{(p-1)/2}=-1\bmod p$. Each prime divisor must then be at least
$2^{128}+1$ by multiplicative order. Two factors would exceed $p$,
so it is prime. At tolerance $2^{-128}$ the integer budget is 21.
MCA first fails at **three errors** and the list at **four**.
This prime also supports a smooth octagon, whose boundary list is seven.

## Exponential separation over sufficiently large fields

Use Brakensiek, Gopi and Makam,
[Generic Reed–Solomon Codes Achieve List-decoding Capacity](https://arxiv.org/pdf/2206.05256),
Definition 1.2 and Theorem 1.6. Substituting list size $r-1$ gives
closed average radius $(r-1)/n$. Thus there exists an injective grid
with $L_1(e_*)\le r-1$ when
\[
 q>\max\left\{2(r-1)n^2\left(\sum_{j=0}^r\binom nj\right)^r,
 H^2,\binom r2\right\}.
\]
The first term gives positive probability. The second gives $M_v(e_*)=H$
on that grid. The third lets us project any $r$ distinct interleaved
words to distinct scalar words. Each pair rules out a proper subspace
of coefficient vectors, and projection preserves hits. This proves the
same list bound at every positive width.

At half rate $H\ge 2^n n/((n+1)(n+2))$, while both the list and
inverse gap are at most $n$. No fixed polynomial in these parameters
and $n$ can control MCA on all injective grids. The sufficient field
bound holds in the BLS scalar field at lengths 8, 16 and 22, giving
$H=56,11440,646646$ respectively. At length $2^{30}$ the argument
requires far more field size than the sponsor range supplies. The gap
here is $1/n$, so this argument leaves fixed positive gaps open.

Run `python3 scripts/probes/probe_pp26_lines.py` to reproduce the
integer checks. It also interpolates all 70 candidate cubics at each
of the 56 labels in four fields, verifies nonjointness, and checks
the 280 incidences between the four-site cores and the witnesses.
