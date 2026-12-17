# At combined dimension 133 the two ratio fields coincide

Put
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad e=n-A,\quad
 B=154095187621958656428822154526901524485.
\]

**Theorem (written proof).** In characteristic zero or greater than \(n\),
on any injective grid of length \(n\), take \(M>B\) distinct messages of
degree at most \(D\) agreeing with a common received word at \(A\) or
more sites. Mark any exactly \(A\) hits per message. If the affine
dimensions \(r,s\) of the messages and their monic complementary locators
sum to 133, then the translated message and locator spaces have **the same
ratio field**, without a bound on either intrinsic degree.

For finite positive interleaving width, the fields here are those of the
scalar messages obtained by packing coordinates with distinct powers of a
transcendental, and of the original locators. This preserves marked hits,
distinctness and locator rank. A drop of the message dimension would
contradict [the sum-132 bound](pp26-sandwich.md).

The [prior two-field theorem](common-parameter-constraint.md) requires
intrinsic degree sum at least 187 if the fields differ. Here we remove
that alternative at dimension sum 133. The common-field case, larger
dimension sums and the unrestricted first failure remain open.

## 1. Inputs and whole fibres

Extend constants to an algebraic closure \(k\), allowing independent
indeterminates for generic cuts. Translate by one message and write
\(U=\langle f_i\rangle\), \(V=\langle L_i\rangle\), of dimensions \(r,m=s+1\).
By [graded contraction](pp26-sandwich.md) it suffices to consider
\(61\le r\le72\), \(r+m=134\). Any sublist of combined affine dimension
at most 132 has size at most
\[
 C_0=140457559935390841199589537827082032850.
\]
The linear map \(H(L)=YL\bmod Z\), for grid vanisher \(Z\) and
interpolated word \(Y\), satisfies \(H(L_i)=f_iL_i\). We use
[the label filtration](locator-product-rank.md#simultaneous-diagonal-conditions)
\[
 M\le\sum_{a\ge0}\dim W_a(U,V),
\]
where \(W_a\) is symmetric in the \(a\) message factors, with zero on
each diagonal against the last (locator) factor. Multiplying either
space by a fixed nonzero rational function preserves these dimensions.

By Lüroth write the ratio fields as \(K_U,K_V\subset k(X)\). For
\(K=k(t)\) one of the two fields, use a basis of \(k(X)\) over \(K\)
to represent a finite-dimensional \(k\)-space \(E\subset k(X)\) by
vectors of rational functions in \(t\). Write \(\rho_E(l)\) for
the rank of evaluation of these vectors at \(l\) independent generic
\(t\)-values. This is also the rank on the corresponding \(l\) whole
fibres in the original variable. Indeed the rational map has degree
at most \(n\) and is separable by the characteristic bound, and on
the generic fibre the evaluations of a field basis give an invertible
matrix. This last assertion follows directly for the power basis in
\(X\) by the Vandermonde determinant. Extending constants and removing
fixed rational factors preserves these ranks.

Successive rank increments are positive until exhaustion. A nonzero
remaining vector evaluates nontrivially at a fresh point. The increment
is exactly the rank over \(k(t)\) of the surviving vector family, with
the earlier generic cuts adjoined to the constants. In particular
\(\rho_E(1)\ge2\) if the ratio field of \(E\) is not contained in \(K\).

**Descent at a unit increment.** Suppose
\(\rho_E(l+1)=\rho_E(l)+1<\dim E\).
Then \(E\) has a subspace on one \(K\)-line of codimension
\[
                      b=\rho_E(l)-l.                              \tag{1}
\]
Indeed, after \(l\) cuts the remaining vectors span one line over
the extended rational function field. For \(l+1\) generic cuts,
the line obtained by omitting any one cut is the same, since
all contain the nonzero final subspace. Normalize a nonzero coordinate
to one. Each remaining coordinate belongs to the intersection of the
rational function fields omitting one of the \(l+1\) independent cut
variables. This intersection is \(k(t)\), by independence. Kernels
may be computed over these purely transcendental fields before further
extension. Thus the line descends. Its intersection with \(E\) commutes
with constant extension by linear algebra. The intersection loses one
dimension per cut, as each cut imposes a scalar zero there, proving (1).

## 2. Locators outside the message field

Suppose \(K_V\not\subset K_U\). Divide all messages by a common
nonzero factor so that they are in \(K=K_U=k(t)\), and put
\(\rho=\rho_V\) over this field. First suppose \(\rho(3)\ge6\).
Then \(\rho(a)\ge\min(m,a+3)\) for \(a\ge3\).

Each contraction of a message variable at a fresh \(t\)-value forces
a **whole fibre** of locator zeros. In fact the diagonal vanishes in
\(k(X)\), so in a field basis all its \(K\)-coordinates vanish, and
one may specialize this vector identity at the fresh value. Equivalently
the message evaluation is identical at all conjugate lifts. Let
\(U_i\) be the message space of dimension \(i\) after generic point
cuts, and \(V^{[l]}\) the locators after \(l\) independent whole-fibre
cuts. The usual contraction has kernel \(W_a(U_{i-1},V^{[l]})\)
and image in \(W_{a-1}(U_i,V^{[l+1]})\). Each child adds the new
point on only one side. At \(i=1\) all positive orders vanish, and
at order zero the dimension is \(m-\rho(l)\). Pascal induction gives
\[
 \dim W_a(U,V)\le\binom{r+a-2}a(m-\rho(a)).
\]
Consequently
\[
 M\le\binom{130}r+73\binom{73}2<B.                              \tag{2}
\]
Indeed replacing the last factor by \((m-a-3)_+\) sums to
\(\binom{r+m-4}r\) by the hockey-stick identity. The three initial
orders cost at most \(73\sum_{a=0}^2\binom{r+a-2}a\) extra.

If \(\rho(3)<6\), the first three positive increments start with
at least two, and the second or third is one. Formula (1) gives
\(W=V\cap K v_0\) of codimension \(b=1\) or 2 in \(V\).
Labels whose locators lie in \(W\) contribute at most \(C_0\)
by the sublist bound. The next argument handles all other labels.

### Counting the exceptional locators without a generic finiteness assumption

Choose a \(K\)-linear functional \(\pi:k(X)\to K\) killing \(v_0\)
but nonzero on every actual locator outside \(W\). A finite union of
proper subspaces over the infinite field \(K\) cannot exhaust the
annihilator. Keep the original polynomial locators and write the
messages as \(f=F p(t)\) with \(p\) in a fixed space of dimension
\(r\). A solution with nonzero locator of
\[
                       H(L)=F p(t)L                               \tag{3}
\]
obeys \(\pi(H(L)/F)=p(t)\pi(L)\). Every such solution with \(L\in V\)
and \(Fp\in U\) is a list message, since at most \(e\) grid sites can
be zeros of \(L\). There are only finitely many possible messages even
over \(k\), by interpolation on \(D+1\) hits.

Cover the projective complement of \(W\) in \(V\) by \(b\le2\) affine
charts using a fixed complement basis \(B_0,B_1\), with order
interchanged as necessary. Write
\[
 L=B_0+\lambda B_1+\sum_{h=1}^{v}x_h W_h,\qquad v=m-b,
\]
where \(W_h\) form a basis of \(W\). For \(b=1\) put \(B_1=0\)
and add the equation \(\lambda=0\). The denominator \(\pi(L)\)
depends on \(\lambda\) only. Choose \(r\) constant parameter values
where the message coordinates interpolate, avoiding all poles and
all zeros of this denominator for the finitely many actual chart
representatives being counted. Then \(p=P(x,\lambda)/D_*(\lambda)\),
where \(D_*\) is the product of the \(r\) scalar denominators and
each coefficient of \(P\) has degree at most one in \(x\) and at most
\(r\) in \(\lambda\). This follows by ordinary linear interpolation
of the values of \(\pi(H(L)/F)/\pi(L)\).

On \(D_*\ne0\), equation (3) after substitution and clearing denominators
is a polynomial system in \(v+1\) variables with degree at most two in
\(x\) and at most \(r+1\) in \(\lambda\). Its solution set on the open
is a finite disjoint union of open subsets of affine linear spaces:
for each possible message, (3) is linear in \(L\), and \(L\ne0\)
determines the message. These spaces are relatively closed on the open.

For each possible dimension \(j=0,\ldots,v+1\), impose \(j\)
generic affine linear equations. Each dimension-\(j\) space meeting
the open gives one isolated solution there. Indeed a generic affine
section of complementary dimension meets each of these finitely
many spaces in one point away from the denominator, and all other
spaces are closed and disjoint there. There are at most 73 choices
of dimension since \(v\le72\) and the case \(v=72\) has \(b=1\),
\(\lambda=0\).

For an explicit isolated-point count substitute
\(x_h=z_h^{1024}+\gamma_h\), with constants avoiding the finitely many
selected point coordinates. Each isolated point gives \(1024^v\)
distinct isolated points upstairs, by the characteristic bound and
finiteness of the substitution. Every equation now has total degree
at most \(2048+r+1\le2121\). Affine Bézout bounds the isolated points
by \(2121^{v+1}\), also for an overdetermined system. One justification
is to intersect successively with generic linear combinations of the
equations. At each step retain components already contained in the
common zero set, and cut every other component properly. The sum of
degrees grows by at most the degree bound. After \(v+1\) steps each
isolated solution is a point component. Thus, including the inside labels,
\[
 M\le C_0+2\cdot73\,2121^{73}/1024^{72}<B.                     \tag{4}
\]
This uses the full original equation after recovering \(p\), since
the projected equation alone need not have a finite message set.

## 3. Messages outside the locator field

Suppose \(K_U\not\subset K_V\). This includes the other proper-inclusion
case. Now put \(K=K_V=k(t)\), divide the locators by a fixed factor
\(G\) so that \(L_i/G\in K\), and let \(\rho=\rho_U\).
If \(\rho(5)<7\), then \(\rho(1)=2\), \(\rho(2)=3\), and (1) gives
a codimension-one \(K\)-line intersection in \(U\).
Project along it by a \(K\)-linear functional \(\pi\) normalized
to one on a complementary basis vector. Then
\[
                 \pi(H(L_i)/G)=c_i (L_i/G),\qquad c_i\in k.
\]
The left side defines a single \(k\)-linear endomorphism of \(V/G\)
because the displayed inputs span it. The \(c_i\) take at least two
values since the translated labels include zero and span \(U\).
Different classes consume disjoint eigenspace dimensions with total
at most \(m\). In each class the affine dimension of the messages
is at most \(r-1\). The largest-dimensional class has at most \(C_0\)
labels. Every other class has locator span dimension at most
\(\lfloor m/2\rfloor\), so the ordinary
[binomial bound](shared-locator-rank.md) gives at most \(2^{107}\)
labels per class. Thus \(M\le C_0+73\cdot 2^{107}<B\).

It remains to handle \(\rho(5)\ge7\). Write \(R(i,j)=\dim U_i V_j\)
for the [independent generic point cuts](secant-rank.md). We claim
\[
 R(2,j)=2j,\qquad R(i,2)\ge i+\min(i,7),\qquad R(3,j)\ge2j+3
 \quad(j\ge3\text{ for the last inequality}).                    \tag{5}
\]

* The generic \(U_2\) is independent over the extended \(K\).
  Otherwise take a basis of \(U\) dual to evaluation at \(r\)
  generic points. Every pair spans one such \(U_2\), so all
  basis vectors are proportional over \(K\) after extending constants.
  This contradicts \(\rho(1)\ge2\). Therefore the product with
  every \(V_j/G\subset K\) is injective on the tensor product.
* [Locator fibres](locator-fibres.md) gives \(d_V\ge s+4\).
  The [generic-root lemma](secant-rank.md#2-generic-roots-of-a-birational-series)
  supplies five jointly generic residual parameter roots of a section
  defining \(V_2\), outside the original cuts. The other pencil member
  is nonzero on all their lifts. Evaluation of \(U\) on these five
  fibres has rank at least seven. Intersecting \(U\) with its other
  independent generic evaluation kernels leaves rank at least
  \(\min(i,7)\) there, since each cut removes one dimension from
  the evaluation kernel until exhausted. Evaluate products of the
  second member modulo products with the first to prove the second
  inequality.
* Fix the generic \(U_3\). Its rank over the extended \(K\) is
  at least two by the first argument. If it is three there are no
  syzygies. Otherwise all syzygies over \(K\) are multiples of one
  vector \(\phi\in K^3\), independent of the locator cuts. At least
  two of its coordinates are independent over the constants, since
  the three message polynomials are linearly independent. The scalar
  multipliers \(q\) with \(q\phi\in(V/G)^3\) have dimension at most
  \(m-3\). Indeed, multiplication by one nonzero coordinate embeds
  them into the intersection of \(V/G\) with a nonconstant rational
  multiple of \(V/G\), and the
  [growth-two exclusion](pp26-fiberrank.md) bounds that intersection.
  Each generic locator cut imposes one scalar zero until exhaustion.
  Hence \(\dim\ker(U_3\otimes V_j\to U_3 V_j)\le(j-3)_+\), as required.

## 4. Propagating the two edges

The integer ranks are separately concave with positive increments.
We have \(R(7,2)\ge14\) and \(R(7,m)\ge2m+5\). Thus
\(R(7,j)\ge2j+10\) for \(2\le j\le m-5\). Otherwise there was an
increment at most one and all subsequent increments are at most one,
giving \(R(7,m)\le m+j+9\le2m+4\). Together with \(R(3,j)\ge2j+3\),
integer concavity in the first index forces the three intervening
bounds \(2j+5,2j+7,2j+9\). Positive growth beyond row six now gives
the simultaneous lower profile
\[
 L(i,j)=
 \begin{cases}
 i+j-1 & \min(i,j)=1,\\
 2j & i=2,\\
 i+\min(i,7)& j=2,\\
 2j+i+\min(i-3,3)& i\ge3,\ 3\le j\le m-5,\\
 2j+i & i\ge3,\ j>m-5 .
 \end{cases}                                                    \tag{6}
\]
No feasibility assertion about equality in the profile is needed.

Use [degree-preserving contraction](pp26-sandwich.md) with the
degree-one cap \(ij-L(i,j)\), degree zero \(j\), and ordinary
contraction in every higher degree. Its **numerical majorant** sums to
\[
 F(i,j)=F(i-1,j)+F(i,j-1)-\big(L(i,j)-L(i-1,j)-1\big)
\]
for \(i,j\ge2\), with \(F(1,j)=j,\ F(i,1)=1\).
This takes differences of the chosen lower array after degreewise
majorization. It does not infer inequalities between differences of
actual ranks from separate lower bounds.

Starting from \(\binom{133}r\), each unit of cost at \((i,j)\) removes
\(\binom{134-i-j}{r-i}\) paths. Write \(P_i(a,b)\) for the sum of those
weights for \(a\le j\le b\). The cost \(j-1\) on row two sums to
\(\binom{132}r\). The remaining costs give
\[
\begin{aligned}
 F(r,m)={}&\binom{133}r-\binom{132}r
 -\sum_{i=3}^7\binom{132-i}{r-i}\\
 &-2P_3(3,m)-\sum_{i=4}^6 P_i(3,m-5).
\end{aligned}
\]
The largest value among all twelve splits occurs at \(r=67\), and is
\[
 149321369887915407299655464012044066185
  =B-4773817734043249129166690514857458300.
\]
Thus this last case is impossible too. Both field inclusions follow.

## Verification and boundary

Run from the repository root

~~~sh
python3 -B scripts/probes/probe_pp26_distinctfields.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeDistinctFields.lean
~~~

The Lean module proves the abstract contraction, eigenvalue budget,
integer row propagation and numerical comparisons. Its axiom reports
use only the standard three axioms. The Python verifier checks all
twelve full graded recurrences, the summed recurrences, the first-exit
formula and the whole-fibre contraction, with 7,084 direct-sum examples.
The descent, geometric application, label filtration and isolated-root
argument remain written proofs. No finite-field experiment or conjecture
is an input. This comparison uses the polynomial BLS budget, separate
from the named linear-budget benchmarks.
