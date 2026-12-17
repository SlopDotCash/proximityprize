# One more unit of pencil growth from a common parameter

At
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A,\quad g=A-D,\quad B=154095187621958656428822154526901524485
\]
consider more than \(B\) distinct messages of degree at most \(D\)
agreeing with one word at \(A\) or more points on an injective \(n\)-site
grid. Work in characteristic zero or greater than \(n\). Mark any \(A\)
hits per label. Write \(r,s\) for the affine message and complementary
locator dimensions and suppose \(r+s=133\).

**Theorem (written proof).** Set \(k=d_U-r+1,\ w=d_V-s\), the two
codimensions in the complete binary series of the respective intrinsic
degrees. The [maximal-support result](pp26-maximal-support.md) and this
note already give
\[
                    63\le r\le69.                                  \tag{1}
\]
The three new exclusions are \((62,71),(70,63),(71,62)\).
With [the cubic quotient](cubic-locator-quotient.md), the necessary
conditions strengthen to the following table.

| Message codimension | Possible message dimensions | Further necessary condition |
|---|---|---|
| \(k=2\) | 63 through 67 | \(9\le w\le r-50\) |
| \(k=3\) | 65 through 68 | \(9\le w\le r-50\) |
| \(k=4\) | 66, 67 | \(w\le10\) at 66 and \(w=9\) at 67 |
| \(k\ge5\) | none | |

Smaller \(k\) are excluded by plane separation. In particular, **a
message codimension lower bound of four everywhere and five at \(r=66,67\)
suffices to exclude combined dimension 133**, using the cubic quotient.
Neither lower bound is assumed in deriving this table. No unrestricted
list bound or prize threshold follows from the table alone.

All assertions hold for every marking and every positive finite width.
At higher width pack with powers of a transcendental. Marked hits,
distinctness and locator dimension survive. Any message dimension
decrease at sum 133 would contradict [the sum-132 bound](pp26-sandwich.md).
Intrinsic degrees here refer to the resulting scalar spaces.

## 1. Common parameter and basic bounds

By [graded contraction](pp26-sandwich.md), [bounded chains](pp26-curvature.md)
and [component rank](pp26-nextsplit.md) we may assume \(62\le r\le71\).
By [the two-field exclusion](pp26-distinctfields.md), both spaces have
the same ratio field over the algebraically closed constants. Thus,
up to common factors, we may work with base-point-free spaces of binary
forms
\[
             U\subset S_d,\quad V\subset S_c,\qquad
             d=r-1+k,\quad c=s+w,\quad m=\dim V=s+1,
\]
where \(S_b\) denotes binary forms of degree \(b\). Use one common
parameter \(t\) of height \(h\). Multiplication ranks are unchanged
by common factors, a fractional linear change or substitution of \(t\).
The diagonal dimensions are likewise unchanged, since substitution in
the independent variables, also after taking a diagonal, is injective.
We use \(dh\le D,\ ch\le e\), hence \(h<g\).

The [error-plane bound](secant-rank.md) gives
\(M(s+1)\le\binom{s+d+3}s\). Its upper index is at most 136 for
\(k\le1\), and 137 for \(k=2\). The former excludes \(k\le1\)
throughout, the latter excludes \(k=2\) at \(r=62\) or \(r\ge68\).
The locator input for (1) is just \(w\ge7\). For the stronger table
we use \(w\ge9\) and \(w\ge10\) for \(r\le64\) from the cubic quotient.

For \(k\le5\) we also have
\[
                  2h\ge g,\qquad c\le83.                            \tag{2}
\]
Indeed if \(2h<g\), multiply the error rows by all degree-two binary
forms of the parameter. Each label gives three dimensions, and every
nonzero multiple still meets each other locator since at most \(2h\)
sites disappear. Multiplied message differences span at most \(d+3\)
dimensions, and the reference word adds at most three. Thus
[separation of subspaces](shared-locator-rank.md#restriction-to-whole-subspaces)
gives \(M\binom{s+2}2\le\binom{s+d+5}s\le\binom{142}s\),
below budget. Now \(h\ge6291522\) and \(c\le\lfloor e/6291522\rfloor=83\).

## 2. A common annihilator for the whole secant

Take independent generic point cuts \(U_i,V_j\) as in
[secant rank](secant-rank.md). Write \(R(i,j)=\dim U_i V_j\) and
\(p=k+1\). A generic two-dimensional cut of \(U\), after removing the
\(r-2\) prescribed zeros, is a coprime pencil of degree \(p\). Coprimality
uses the generic secant-span lemma, and simplicity at the prescribed
points follows by taking a generic section. Thus its rational ratio has
height \(ph\) on the original variable.

The usual generic-root argument gives \(R(2,m)\ge m+p\) when
\(p\le\min(r-1,m)\), and more generally the corresponding bound
using that many residual roots up to the available dimensions.
**We claim the strict improvement**
\[
        2\le k\le5,\quad w\ge k+1
                 \quad\Longrightarrow\quad R(2,m)\ge m+p+1.           \tag{3}
\]
The proof below uses only the indicated degree and dimension ranges
and the common parameter.

Let \(W=V^\perp\subset S_c^*\), of dimension \(w\). Write \(A^*\)
for contraction on a dual space by multiplication by a form \(A\).
For coprime pencil members \(A,B\) of degree \(p\), the kernel of
\(V\oplus V\to AV+BV\) consists of pairs \((Bz,-Az)\) with
\(z\in S_{c-p}\) annihilating \(A^*W+B^*W\). Hence
\[
              R(2,m)=m+p+\dim(A^*W+B^*W)-w.                         \tag{4}
\]

Suppose \(R(2,m)=m+p\). Put \(i=k+2,\ l=i+k-1=2k+1\). Remove
the prescribed zeros from \(U_i\), obtaining \(E\subset S_l\).
Choose a basis \(A_0,\ldots,A_{i-1}\) dual to evaluation at \(i\)
fresh generic points. Each pair comes from a generic two-dimensional
cut by removing its \(i-2\) shared zeros. Each \(A_j\) comes from
a section through \(r-1\) independent points of the original series.
The [generic-root lemma](secant-rank.md#2-generic-roots-of-a-birational-series)
makes its \(l\) remaining roots jointly generic over the original
constants, since \(l\le r-1\). They need not be independent over the
cuts. The locator space \(V\) is uncut here.

Each \(A_j^*:W\to S_{c-l}^*\) is injective, and so is
\((A_0^2)^*:W\to S_{c-2l}^*\). Indeed \(V\) evaluates surjectively
at the \(l\) roots, even with their first jets, since \(2l\le m\).
For the jet assertion impose the generic points in sequence.
Two independent forms remaining at any step have nonconstant ratio
of degree at most \(c\) and hence nonzero derivative by the characteristic
bound. Their value and first derivative at the next generic point have
rank two. The common kernel of the full set of jets in \(S_c\) is
\(A_j^2 S_{c-2l}\), proving the required dual injectivity.

By (4), for each pair the two contracted spaces before restoring the
shared factors span only \(w\) dimensions. Contract further by the shared
factor. Both resulting spaces have dimension \(w\) by the preceding
injectivity. Thus \(A_j^*W=A_0^*W\) for every \(j\), and \(A^*W\)
is contained there for all \(A\in E\).

### Gluing the dual restrictions

For \(A\in E\) define \(T_A:W\to W\) by
\(A_0^* T_A=A^*|_W\). The operators commute since applying
\((A_0^2)^*\) to \(T_AT_B\) and \(T_BT_A\) gives \((AB)^*|_W\)
in both orders and this double anchor contraction is injective.
Consequently
\[
                     A^*T_B=B^*T_A\quad\text{on }W.                  \tag{5}
\]
Equality of the individual contracted images alone would not prove
the needed global extension without this compatibility.

Choose \(B\in E\) coprime to \(A_0\), possible because the residual
series is base-point-free. For \(\omega\in W\) prescribe a functional
\(\Phi_\omega\) on \(S_{c+l}\) by
\[
            A_0^*\Phi_\omega=\omega,\qquad B^*\Phi_\omega=T_B\omega.
\]
This is well-defined and unique. The spaces \(A_0 S_c,B S_c\) span
\(S_{c+l}\), and their intersection is \(A_0 B S_{c-l}\), where
the prescriptions agree by (5) and \(T_{A_0}=1\).
For every \(A\in E\), the difference \(A^*\Phi_\omega-T_A\omega\)
vanishes after contraction by either \(A_0\) or \(B\), again by (5).
It is zero because \(A_0 S_{c-l}+B S_{c-l}=S_c\), using
\(c\ge2l-1\). Both spanning identities follow immediately by counting
dimensions of the intersection for two coprime binary forms.

Thus \(\omega\mapsto\Phi_\omega\) injects \(W\) into \((EV)^\perp\),
forcing \(R(i,m)\le c+l+1-w=m+2k+1\). But the opposite pencil
has \(w+1\ge i\) jointly generic residual roots, so \(R(i,2)=2i\).
Positive growth gives \(R(i,m)\ge 2i+m-2=m+2k+2\).
This contradiction proves (3).

The result cannot be iterated by simply declaring a second unit of
growth. For instance on the rational line consider the spaces
\(\langle1,X^{k+1},\ldots,X^{r+k-1}\rangle\) and
\(\langle1,X^{w+1},\ldots,X^{m+w-1}\rangle\), with \(w\ge k+1\).
After generic shortening and division the first pencil is
\(\langle P_k,X^{k+1}\rangle\), with \(P_k(0)=1\) and
\(\deg P_k\le k\), by truncating the reciprocal of the cut vanisher.
The products are in the span of these two elements and of monomials
from degree \(w+1\) through \(c+k+1\). This gives \(R(2,m)\le m+p+1\).
These are spaces, with no assertion of an actual large list.

## 3. A rank formula and its path count

Let \(4\le P<Q\) be available integer floors with
\(R(2,m)\ge m+P,\ R(r,2)\ge r+Q\). In the applications \(P\le7\),
\(Q\le12\). We use \(Q\le w+1\) and (3) for the smaller message
degrees, or seven generic roots directly for \(k\ge6\).
The [rank-one descent](pp26-curvature.md#3-rank-one-descent-and-the-sharp-concavity-profiles)
gives \(R(3,3)=9\) from \(P\ge4,Q\ge6\) and
[the arbitrary-pencil obstruction](pp26-fiberrank.md).
Indeed the pencil floors imply \(R(3,3)\ge8,R(3,4)\ge10\);
a one-dimensional syzygy at \((3,3)\) would descend to a common
direction and yield a growth-two pencil on \(V\).

Subtract \(i+j\) from the rank. The resulting array has nondecreasing
rows and columns with nonincreasing integral increments. Each grows by
at least one until reaching its final value. A simultaneous rank floor
is therefore
\[
 L(i,j)=\begin{cases}
 i+j-1&\min(i,j)=1,\\
 j+\min(j,P)&i=2,\\
 i+\min(i,Q)&j=2,\\
 i+j+\min(i+j-3,P+i-4,Q-2)&i,j\ge3 .
 \end{cases}                                                     \tag{6}
\]
For the interior, the subtracted array at \((r,3)\) is at least
\(Q-2\). Propagate from \((3,3)\) to get at least \(\min(i,Q-2)\)
at \((i,3)\). Similarly propagate from \((2,m)\) to obtain at least
\(\min(P+i-4,Q-2)\) at \((i,m)\). Interpolation by unit growth along
this row gives exactly (6). No equality assumption on the actual ranks
is needed.

Use the [bounded-pencil partition](pp26-curvature.md#4-the-bounded-chain-optimization-and-its-equality-condition)
with \(P\) parts and length bound \(J\). For \(k=3,4\), (2) and
the exact pencil height \((k+1)h\) permit
\[
             J=\lfloor e/((k+1)6291522)\rfloor+1=21,17
\]
respectively. Elsewhere the unbounded choice \(J=m\) suffices.
Start with \(P\) ones and fill the parts in order to \(J\),
stopping at total \(m\). Denote them by \(\ell_v\), and put
\(u_a=\sum_v(\ell_v-a)_+\). As proved in the cited partition argument,
this maximizes the tail in every order for at least \(P\) parts of
size at most \(J\). The generic pencil cut then gives
\[
                     w_a(2,j)\le (u_a-m+j)_+ .
\]
Here \(w_a\) denotes the dimension in tensor degree \(a\), distinct
from the locator codimension \(w\).

As in [graded contraction](pp26-sandwich.md), retain degree zero \(j\)
and degree one \(ij-L(i,j)\), and add the two parent bounds
\(w_a(i-1,j),w_{a-1}(i,j-1)\) in higher orders. On summing this numerical
majorant the cost at \(i\ge3,\ j\ge2\) is
\(L(i,j)-L(i-1,j)-1\). It is a difference of the chosen array after
majorization, not a lower estimate on a difference of actual ranks.

For reproducibility write \(C_i(b)=\sum_{j=3}^b\binom{134-i-j}{r-i}\)
and \(b_i=m\) if \(i\le Q-P+2\), otherwise \(b_i=Q+1-i\).
The resulting upper bound on the population is
\[
\begin{split}
 F(r,P,Q,J)={}&\sum_{a=0}^{J-1}\binom{r-2+u_a}{r-1}
 -\sum_{i=3}^Q\binom{132-i}{r-i}\\
 &-C_3(m)-C_3(P-1)-\sum_{i=4}^{Q-2}C_i(b_i).
\end{split}                                                      \tag{7}
\]
Indeed a pencil-edge term in order \(a\) contributes
\(\sum_{j=1}^m\binom{r-3+m-j}{r-3}(u_a-m+j)_+\), equal to the
first binomial by the hockey-stick identity. For \(J=m\) the first
sum simplifies to \(\binom{132}{r-1}+\binom{133-P}r\).
The remaining terms are exactly the path weights of the costs in (6).
On \(j=2\) they are one through row \(Q\). Row three at \(j\ge3\)
costs one plus another one through \(P-1\). Subsequent rows cost one
up to \(b_i\) through row \(Q-2\), and zero elsewhere.

## 4. Comparisons and proof boundary

At \(r=62,70,71\) the plane count forces \(k\ge3\), so (3) or the
generic-root count allows \(P=5\), and \(Q=8\) is already available
without the cubic quotient. Formula (7) with \(J=m\) gives respectively

| \((r,s)\) | Contraction ceiling |
|---|---:|
| \((62,71)\) | 141908301689146802137835648914740724119 |
| \((70,63)\) | 150429971865935830429364617672637069469 |
| \((71,62)\) | 132756651406344578574961328219886588681 |

These contradictions prove (1). With the cubic quotient, the exact
remaining comparisons over \(62\le r\le71\) are

| \(P,Q,J\) | \(r\) where (7) still exceeds \(B\) | Largest passing bound |
|---|---|---:|
| \(5,10,21\) | 64 through 68 | 151164077979903594406725546431601518685 |
| \(5,11,21\) | 65 through 68 | 154012162315886303101231146477157603077 |
| \(6,10,17\) | 66, 67 | 151800362923446151802991814068390520904 |
| \(6,11,17\) | 66 | 153810772057493107486739199861225700246 |
| \(6,12,17\) | none | 153706511277521587314616254224696357450 |
| \(7,10,m\) | none | 152898657406538036626065937717686053889 |

For \(k=3\) use \(Q=11\) up through \(r=64\), and ten thereafter.
For \(k=4\) take \(Q=\min(w+1,12)\). For all \(k\ge5\) use the last
row. An above-budget comparison only leaves a case for a different
argument. It gives no lower bound on an actual list.

Run from the repository root

~~~sh
python3 -B scripts/probes/probe_pp26_secantgain.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSecantGain.lean
~~~

Lean checks equality of full-dimensional intersections, commuting
contraction compatibility and the simultaneous extension from two
restrictions, the contradictory dimensions, integral growth and the
numerical path comparisons. The exact Python verifier independently
computes all 70 graded recurrences, their sums and (7). The
generic-root input, polynomial geometry, existence of the coprime
two-section lift and the application to actual lists are written proofs.
No numerical rank experiment is used as a genericity hypothesis.
