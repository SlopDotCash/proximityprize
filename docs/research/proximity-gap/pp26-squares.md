# Graded secant contraction and the rational small-square boundary

## Results and scope

Let
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A=524287869,\quad g=A-D=12583044,
\]
and let
\[
 B=\lfloor p_{\rm BLS}/2^{128}\rfloor
 =154095187621958656428822154526901524485.
\]
On **every injective grid** of length \(n\), in characteristic zero or
characteristic greater than \(n\), consider any finite list of distinct
polynomials of degree at most \(D\) agreeing with one received word on
at least \(A\) sites each. Mark exactly \(A\) hits for every member.
Translate messages by one member, let \(U\) be their linear span, and let
\(V\) span the monic complementary locators. Put
\(r=\dim U\), \(s=\dim V-1\). The following statements hold for **every
marking**, with no MDS assumption on these two spaces.

**Graded population bound.** If \(r+s\le132\), the list size satisfies
\[
 M\le C:=140457559935390841199589537827082032850.                 \tag{1}
\]
The prior [secant population bound](secant-rank.md) was
\(152338837105796110652869396330325928600\). The precise gain is
\(11881277170405269453279858503243895750\) list members, and the
margin below \(B\) becomes \(13637627686567815229232616699819491635\).
This improves a population ceiling; the already established minimum
combined dimension 133 does not increase.

**Small-square exclusion at the surviving dimension.** If \(M>B\) and
\(r+s=133\), then
\[
 \dim U^2\ge2r+1,\qquad \dim V^2\ge2s+3.                      \tag{2}
\]
Here products mean ordinary polynomial products, equivalently their
Schur evaluations on the original grid. Evaluation is injective on both
squares: \(2D<n\) and \(2e<n\). Thus (2) is a necessary rank condition
on actual agreement incidences, not a hypothesis for a conditional
population theorem. It excludes both the minimal-square RS case and
the next, combinatorial-genus-one square case.

Both results are **mathematical arguments with exact integer regression
checks**, not end-to-end kernel-checked list theorems. The abstract graded
comparison and its small entries are kernel-checked separately below. We give both a function-field
inverse argument and a direct proof of the second statement. At the BLS
scalar field these apply to the half-rate list challenge at its present
predecessor \(e=524287869\). They do not settle that predecessor or any
unrestricted first-failure integer.

For any positive finite interleaving width, pack message coordinates with
successive powers of a transcendental. All hits and distinctness survive;
locator dimension is unchanged and message dimension cannot increase.
Statement (1) holds under the original combined dimension cap. For (2),
if the original combined dimension is 133, the packed dimension cannot
fall below 133 by (1); the square assertions concern the packed scalar
spaces. No comparison to a differently defined vector-valued Schur square
is implicit.

## Which inverse theorem actually applies

The [MDS small-square paper, Theorem A](https://arxiv.org/html/2612.22790)
requires a perfect field of characteristic different from two,
\(k\ge6\), \(n\ge2k+3\), an MDS code \(\mathcal C\), an MDS square,
and \(\dim\mathcal C^2=2k\). Its conclusions are a codimension-one RS
configuration or an elliptic evaluation code. Its Theorem B also requires
\(\mathcal C\) MDS, and assumes
\(d_{\min}(\mathcal C^2)\le n-2k-1\); a puncturing retaining \(n-d_{\min}\)
coordinates is then RS. The intermediate distance \(n-2k\) is not covered
by either statement. In particular neither theorem classifies arbitrary
mixed products of independently shortened spaces.

A direct application to the agreement row spaces fails: they need not
be MDS. Section “Actual agreement failure” below checks an explicit list
with \(k=7,n=32,\dim\mathcal C^2=14\) whose code and square each miss
the MDS distance by one. It also lands exactly in the intermediate
square-distance regime.

There is a valid stronger route for the **unshortened polynomial spaces**.
After extending to an algebraically closed constant field \(K\), divide
any nonzero polynomial space \(E\) by a member. The normalized space
contains one, preserves its dimension and square dimension, and generates
a subfield of \(K(X)\). Lüroth's theorem makes that field rational.
Consequently it cannot be the genus-one function field in the inverse
theorem. This does not assert that every abstract finite evaluation
presentation has unique geometric provenance.

The [Bachoc–Couvreur–Zémor paper](https://arxiv.org/pdf/1709.00087)
gives the following results in the range needed here.

* **Theorem 5.3:** over algebraically closed \(K\),
  \(\dim E^2=2\dim E-1\) implies a basis in geometric progression.
* **Theorem 6.3:** for a normalized space of dimension \(m\ge5\) and
  \(\dim E^2=2m\), its generated function field has genus zero or one.
  In genus zero it is a codimension-one subspace of a Riemann–Roch space
  of a divisor of degree \(m\). The genus-one case is the complete
  Riemann–Roch space of a degree-\(m\) divisor.

These function-field statements do not require evaluation MDS hypotheses.
On the rational parameter line, divisors of degree \(d\) give, after a
common rational scaling, binary forms of degree \(d\). Therefore, if
\(m\ge5\),
\[
 \dim E^2\le2m\quad\Longrightarrow\quad d_E\le m,              \tag{3}
\]
where \(d_E\) is the degree of the base-point-free birational series in
its own rational parameter. The elementary increasing-leading-degree
bound \(\dim E^2\ge2m-1\) leaves exactly the two cases just cited.
Scalar extension preserves all ranks, including for packed messages.

### Direct proof and higher powers

There is also a direct argument for the present characteristic range,
using the [generic roots of a birational series](secant-rank.md#2-generic-roots-of-a-birational-series).
For any integer \(j\ge2\) it gives
\[
 \dim E^j-\dim E^{j-1}\ \ge\ \min(d_E,j(m-2)+1).
\]
Here \(E^j\) denotes the linear span of ordinary products of \(j\)
members, computed before evaluation on the finite grid. Pass to the
binary forms in their own rational parameter. Substitution and common
scaling preserve dimensions for each fixed power. A generic member
has \(d_E\) simple roots and any \(m-1\) of their evaluation vectors
are independent. Keep any \(\min(d_E,j(m-2)+1)\) roots. To separate
a chosen root, divide the others into \(j\) groups of size at most
\(m-2\). For each group take one form killing that group and nonzero
at the chosen root. The product separates the chosen coordinate.
Thus evaluation has full rank on the kept roots. Its kernel contains
the entire preceding power multiplied by the generic member, proving
the inequality. For \(j=2\), if \(d_E\ge m+1\) this gives
\(\dim E^2\ge2m+1\), proving (3) directly.

## From (3) to an unconditional square-rank obstruction

Recall the parameter-plane count in [secant-rank.md, Section 1](secant-rank.md#1-first-remove-linear-series-of-small-degree).
For a space \(E\) of dimension \(m_E\), original degree cap \(D_E\),
and rational parameter \(t_E=a_E/b_E\) of height \(h_E\),
\[
 m_E-1\le d_E,\qquad d_Eh_E\le D_E,\qquad
 \dim(a_EE+b_EE)\le d_E+2.                                   \tag{4}
\]
The first bound counts binary forms. Substitution of coprime forms for
the parameter gives a base-point-free system of degree \(d_Eh_E\);
the original system is a common polynomial multiple, proving the second.
Multiplication by the two parameter coordinates proves the third.

Every crossed error/locator pair has at least \(g\) common support sites.
If \(h_E<g\), multiplying the chosen label line by \(a_E,b_E\) creates
a plane and preserves crossings for every nonzero plane member. The
shared-label subspace inequality therefore gives
\[
 M(s+1)\le {s+d_U+3\choose s},\qquad
 M(r+1)\le {r+d_V+1\choose r}.                               \tag{5}
\]
The message side allows two additional vectors \(a_Uy,b_Uy\).
No relation between the two rational parameters is needed.

At \(r+s=133\), the elementary bound \(M\le{133\choose r}\)
leaves only \(57\le r\le76\) for \(M>B\). Throughout these twenty
splits, \(D/(r-1)<g\) and \(e/s<g\) (equivalently the checked floor
inequalities for integral heights). If \(\dim U^2\le2r\), (3) gives
\(d_U\le r\), and (5) bounds \(M\) by
\({136\choose s}/(s+1)\). Its largest integer floor is
\(86218923998960285726185640663701108500<B\).
Similarly \(\dim V^2\le2(s+1)\) gives \(d_V\le s+1\) and ceiling
\({135\choose r}/(r+1)\), with maximum floor
\(43743424675943086140491244160260121224<B\).
Both contradict overflow, proving (2).

This is the usable inverse-square gain. It does not say that an arbitrary
large mixed product yields a small square, nor that the remaining spaces
have small square dimensions.

## Keeping tensor degree in the secant count

The [two-edge proof](pp26-sandwich.md) gives an equivalent closed
form and excludes two additional splits at combined dimension 133.
Here we develop the full graded recurrence and test sharpness on
explicit polynomial spaces. For (1), discard splits with \({r+s\choose r}\le C\). Sums at most
130 are already discarded; the surviving splits are \(62\le r\le69\)
at sum 131 and \(58\le r\le74\) at sum 132. The slightly enlarged latter
range matters: discarding by the old budget instead of the new ceiling
would not prove (1). Formula (4) still gives \(h_U,h_V<g\) everywhere.

The low-degree cases \(d_U\le r+1\) or \(d_V\le s+3\) satisfy (1)
by (5); both upper binomial indices are at most \(r+s+4\).
It remains to consider
\[
 d_U\ge r+2,\qquad d_V\ge s+4.                               \tag{6}
\]
Write \(m=s+1\). Independently impose \(r-i\) generic point conditions
on \(U\) and \(m-j\) generic point conditions on \(V\), and write
\(P(i,j)=\dim U_iV_j\). The generic-root proof in
[secant-rank.md, Sections 2–3](secant-rank.md#2-generic-roots-of-a-birational-series)
gives, under (6),
\[
 P(2,j)\ge j+\min(j,4),\quad
 P(i,2)\ge i+\min(i,5),\quad
 P(3,3)\ge8,\quad P(3,4)\ge10.                              \tag{7}
\]
It also proves positive growth and separate discrete concavity on the
positive rectangle. These are characteristic-zero or characteristic
above \(n\) statements, using separability of the bounded-degree series.
The two sets of shortening points remain independent.

There is one further corner:
\[
                         P(4,3)\ge10.                       \tag{8}
\]
If \(P(4,3)\le9\), (7) makes the increment from index three to four
in the first argument at most one. Concavity forces
\(P(r,3)\le r+5\), whereas \(P(r,2)\ge r+5\) and positive growth
force \(P(r,3)\ge r+6\), a contradiction. Propagating (7)–(8) by
positive growth gives the lower bound \(L(i,j)\) below:
\[
\begin{array}{ll}
L(1,j)=j,\quad L(i,1)=i,\\
L(2,j)=j+\min(j,4),\quad L(i,2)=i+\min(i,5),\\
L(3,3)=8,\\
L(i,j)=i+j+3\quad(i,j\ge3,\ (i,j)\ne(3,3)).
\end{array}                                                  \tag{9}
\]

Let \(W_a(C,E)\subset C^{\otimes a}\otimes E\) consist of tensors
symmetric in the first \(a\) variables and vanishing when any first
variable equals the last. Put \(w_a(i,j)=\dim W_a(U_i,V_j)\).
The label filtration in [locator-product-rank.md](locator-product-rank.md#simultaneous-diagonal-conditions)
proves \(M\le\sum_a w_a(r,m)\): its key equation is
\(H(L_i)=f_iL_i\), where \(H(L)=yL\bmod Z\) and \(D+e<n\).
Independent generic evaluation gives
\[
 w_0(i,j)=j,\quad w_1(i,j)=ij-P(i,j),\quad
 w_a(i,j)=0\quad(a\ge j),
\]
and \(w_a(1,j)=0\) for \(a>0\).

Evaluation of the first variable at a fresh generic point has kernel
\(W_a(U_{i-1},V_j)\) and image contained in
\(W_{a-1}(U_i,V_{j-1})\). Thus, **degree by degree**,
\[
 w_a(i,j)\le w_a(i-1,j)+w_{a-1}(i,j-1).                      \tag{10}
\]
Each child adds the new point to only one side, preserving independent
shortening. Summing before using the exact degree-one rank discards
information; retaining (10) is the source of the population gain.

### Pencil boundary in every tensor degree

For a pencil \(C=\langle u_0,u_1\rangle\), let \(R=u_1/u_0\), a
nonconstant rational function. In the orbit-sum basis of symmetric
invariant tensors, diagonal vanishing expresses all last-variable
coefficients as successive multiples by \(-R\) of one coefficient.
Consequently
\[
 \dim W_a(C,E)=\dim\{v\in E:R^tv\in E\ (0\le t\le a)\}.
\]
This identification uses no factorial division. These spaces decrease
strictly until zero: equality at a nonzero stage would give a nonzero
finite-dimensional \(R\)-invariant subspace, hence a polynomial relation
for the transcendental element \(R\) by the characteristic polynomial
of multiplication. If \(q=\dim W_1\), this proves
\[
 \dim W_a(C,E)\le(q-a+1)_+\quad(a\ge1).
\]
Using (7), the boundary is therefore \((j-4-a+1)_+\) for \(a\ge1\).

Define \(b_a(i,j)\) by the following complete recurrence, taking zero
and degree-zero rules first:
\[
\begin{aligned}
 b_0(i,j)&=j,\\
 b_a(1,j)&=0 &&(a>0),\\
 b_a(i,j)&=0 &&(a\ge j),\\
 b_1(i,j)&=ij-L(i,j),\\
 b_a(2,j)&=(j-4-a+1)_+ &&(a\ge2),\\
 b_a(i,j)&=b_a(i-1,j)+b_{a-1}(i,j-1)&&\text{otherwise}.
\end{aligned}                                                \tag{11}
\]
Induction on \(i+j\), using the preceding identities, proves
\(w_a(i,j)\le b_a(i,j)\). In particular the degree profiles at
\((4,3)\), \((3,5)\), and \((4,4)\) are bounded by
\((3,2,0)\), \((5,4,2,1,0)\), and \((4,5,3,0)\), respectively.
Their sums are 5, 12, and 12, against 6, 13, and 13 in the earlier
summed recurrence.

The verifier computes (11) recursively and independently by a bottom-up
polynomial recurrence for all indices through 75. It checks every eligible
split, both height inequalities, both small-degree bounds, and discarded
binomial cases. Maxima are:

| Combined dimension | Either small degree | Graded high-degree population |
|---:|---:|---:|
| 131 | 43743424675943086140491244160260121224 | 70318723702074556949746338049951409775 |
| 132 | 86218923998960285726185640663701108500 | 140457559935390841199589537827082032850 |

The last maximum occurs at \(r=s=66\), proving (1).

## Saturation survives independent shortening

The corner ranks cannot be improved merely by forbidding elliptic
function fields. For \(m\ge\delta+2\), put
\[
 E_{m,\delta}=\langle1,X^{\delta+1},\ldots,X^{m+\delta-1}\rangle.
\]
It is a birational system on the rational line of degree
\(m+\delta-1\). Its squared exponent set is
\(\{0\}\cup[\delta+1,2m+2\delta-2]\), so
\[
                \dim E_{m,\delta}^2=2m+\delta-1.              \tag{12}
\]
There is no reduction modulo a grid vanisher in this identity.

Take \(U=E_{7,3}\), \(V=E_{8,4}\). Shorten independently at
\(7-i\), \(8-j\) generic nonzero points and divide out the two point
locators. The quotient spaces have bases
\[
 U_i=\langle P_3,X^4,\ldots,X^{i+2}\rangle,\quad
 V_j=\langle Q_4,X^5,\ldots,X^{j+3}\rangle,                   \tag{13}
\]
where \(P_3,Q_4\) are the truncated reciprocal series of the respective
point locators at zero, normalized to constant coefficient one.
This follows by imposing that locator times quotient has zero
coefficients in degrees 1 through 3 or 4, respectively.

At \((3,3)\), the two products \(X^4X^6\) and \(X^5X^5\) agree,
so rank is at most 8. At \((3,4)\) and \((4,3)\), the monomial tails
give two independent relations, so rank is at most 10. At \((4,4)\),
all products have degree at most 13 and their coefficients through degree
three are proportional to the truncated reciprocal of the product of
the point locators. These are three independent linear restrictions,
so rank is at most 11. Bounds (7)–(9) give matching generic lower bounds.
Thus all four ranks 8, 10, 10, 11 are **generically exact** under
independent shortening. This is a mathematical sharpness argument, not
an inference from random samples.

The probe additionally checks these ranks, the graded kernels, and sixty
small shortened pairs over \(\mathbb F_{1009}\), \(\mathbb F_{1000003}\)
and the BLS scalar field. Coefficient ranks are checked independently by
Vandermonde evaluation. It finds the first three improved local grade
profiles attained at \((4,3)\), \((3,5)\), \((4,4)\). The examples
are polynomial-space sharpness tests, not production agreement lists.

At the genus-one boundary, \(E_{m,1}=\langle1,X^2,\ldots,X^m\rangle\)
has square dimension \(2m\), yet its ratio field is rational (it contains
\(X^3/X^2=X\)). After independent shortening the quotient spaces satisfy
\(f'(0)=\lambda f(0)\) and \(h'(0)=\mu h(0)\); products satisfy
\((fh)'(0)=(\lambda+\mu)(fh)(0)\). This explains the low mixed-product
growth without an elliptic curve. **Combinatorial genus one is not
geometric genus one.** Formula (12) with defects three and four explains
why the sharp secant examples lie outside the inverse theorem's
small-square hypothesis altogether.

## Actual agreement failure of the MDS hypothesis

The standalone probe includes eight explicit eight-subsets \(T\) of
\(\mu_{32}\subset\mathbb F_{97}\), generated by 28. Each satisfies
\(\sum_{x\in T}x^{-1}=0\). Set
\[
 y=X^8,\qquad f_T=X^8-\prod_{x\in T}(X-x).
\]
These distinct messages of degree at most seven have **exactly eight**
agreements with \(y\). The coefficient of \(X\) in each message is zero.
Their translated span is exactly
\(U=\langle1,X^2,\ldots,X^7\rangle\), of dimension seven, and
\(\dim U^2=14\). Complementary locators and all 64 ordered support
crossings are checked for this received word.

The polynomial with roots \(1,8,12,18,19,63,77\) is
\[
 51+9X^2+30X^3+63X^4+44X^5+93X^6+X^7\quad\text{in }\mathbb F_{97}[X].
\]
It belongs to \(U\) and has seven grid zeros, proving
\(d_{\min}(U)=25\), while MDS would require 26. Taking any seven
opposite pairs of grid points gives a degree-14 even polynomial in
\(U^2=\langle1,X^2,\ldots,X^{14}\rangle\). Hence
\(d_{\min}(U^2)=18\), while MDS would require 19. Root counting gives
the reverse inequalities, so both distances are exact. The square
satisfies \(d_{\min}=n-2\dim U\), the omitted intermediate case in
Theorem B, in addition to the failure of its input MDS hypothesis.

This is a quarter-rate, agreement-\(k\), finite-field counterexample to
automatic hypotheses. It is not an overflow at the BLS budget, a claim
about the production maximum, or a characteristic-transfer argument.
The rational-space saturation statements above are field-uniform under
the stated characteristic bound and are separately checked at BLS.

## Reproduction and remaining gap

Run from the repository root:

```sh
python3 -B scripts/probes/probe_pp26_squares.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSquares.lean
```

No external packages, downloads, floating-point calculations, or trusted
numerical maxima are used. The probe checks the population recurrence,
the square-exclusion budget comparisons, finite-field products and
symmetric diagonal kernels, and the explicit agreement counterexample.
The generic-root input uses the existing written secant argument.
The direct proof of (3) avoids any additional classification hypothesis.

[PrizeSquares.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeSquares.lean)
proves the strict-chain dimension bound, the full degreewise comparison
from the stated finite-rectangle inputs, its finite-sum consequence, and
the three small grade profiles. Every new theorem has a `#print axioms`
check; only `propext`, `Classical.choice`, and `Quot.sound` occur. The
module does not formalize polynomial-space geometry, instantiate its
inputs for actual lists, import the inverse theorem as an axiom, or
certify the large production recurrence by kernel evaluation. Those
boundaries distinguish the kernel-checked statements, the written
mathematics, and the exact computational evidence. No conjecture is used
as an input to either stated result.

The open step is a population bound for unrestricted combined dimension,
in particular the surviving dimension-133 spaces whose squares exceed
\(2\dim E\). The inverse theorem does not supply an upper bound on those
square dimensions. The saturated examples rule out strengthening the
four local product ranks using only the present degree and rationality
hypotheses. A further gain must retain more of the graded relations,
use actual label constraints beyond the two spans, or obtain a new inverse
theorem outside combinatorial genus one.
