# Trace bounds for arbitrary cubic locator ranks

For **arbitrary** cubic locator rows, reduction preserves every rank at most
three on order **128** at both named primes, and on order **256** at the BLS
scalar prime. At both named primes it also preserves the full rank of every
family on order 128 whose root products take at most **two** values. There
is no cyclic-orbit hypothesis on the locators. A projected trace-Gram test
also certifies unrestricted four-row configurations, including every
configuration satisfying the antipodal exclusions below at order 128 in
both named fields.

These are **written mathematical theorems**, with exact integer verification
of the production inequalities and standalone regression checks. They are
not Lean/kernel-checked results. The unrestricted four-row case at these
larger orders remains open. In particular this is not a prize solution or a
new first-failure bound.

## Statement and production parameters

Let \(M\ge4\) be a power of two, \(d=M/2\), and \(p\equiv1\pmod M\) an
odd prime. Fix corresponding primitive roots \(\zeta\in\mathbb C\) and
\(\xi\in\mathbb F_p\). A row is the coefficient vector of
\[
 L_A(X)=\prod_{a\in A}(X-\zeta^a),\qquad
 A\subset\mathbb Z/M\mathbb Z,\quad |A|=3.
\]
Its reduction uses the same exponents at \(\xi\). Repeated rows are allowed
in a family, but the three sites within each row are distinct. Put
\(\gamma_A=\zeta^{\sum A}\), the root product.

**Theorem (three-row transfer).** If
\[
                         p^4>243^d,                         \tag{1}
\]
then every family of complex rank at most three has exactly the same rank
after reduction. Every family of complex rank four still has reduced rank
at least three.

**Theorem (two root-product values).** If (1) and
\[
                         64p^2>32^d                         \tag{2}
\]
hold, then every family with at most two different root products has exactly
the same rank after reduction, including rank four.

A separate universal sufficient condition for arbitrary families is (1)
together with
\[
                         64p^2>48^d.                        \tag{3}
\]
The old signed-expansion condition was \(p^2>216^d\). Condition (3) improves
its height, but alone does not increase the largest certified dyadic order
at the three production primes. Conditions (1) and (2) do.

| Field | All rank-at-most-three families | All families with at most two root products | Unrestricted full-rank families by (3) |
|---|---:|---:|---:|
| \(P_1=2^{30}(2^{128}+192)+1\) | 128 | 128 | 64 |
| \(P_2=2^{30}(2^{129}+13)+1\) | 128 | 128 | 64 |
| \(P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513\) | 256 | 128 | 128 |

Each entry is an attained sufficient order, not an assertion that transfer
fails at the next order. The statements include all smaller dyadic orders,
every choice of primitive root, every multiplicative coset, and every
extension of the specified prime field. Rescaling a coset applies a fixed
invertible diagonal change to the coefficient columns; extension does not
change the rank of a matrix over the base field.

The comparison is with the cubic locator transfer in
[dyadic punctures](dyadic-punctures.md#at-most-c-ordered-tuples-per-column),
whose uniform expansion height is 216. The preceding [bounded-height](pp26-galoisheight.md)
projectivity certificate addressed a different part of the three-error
argument and did not certify all order-512 locator ranks. Here the gain is
unconditional rank preservation for all triples at one additional dyadic
level, and all two-product families at the additional named-prime level.

## Orthogonality and two independent reductions

Suppress the alternating signs of coefficient columns and write a row as
\[
                  (1,s_A,\gamma_A\overline{s_A},\gamma_A),
       \qquad s_A=\sum_{a\in A}\zeta^a.                     \tag{4}
\]
All conjugations below are in \(K=\mathbb Q(\zeta)\), not automorphisms of
\(\mathbb F_p\). Let \(\mathbb E\) be the average over the \(d\) embeddings
of \(K\). Dyadic character orthogonality gives
\[
 \mathbb E|s_A|^2=3-2\#\{\text{antipodal pairs in }A\}\le3.  \tag{5}
\]
Indeed the normalized trace of \(\zeta^j\) is zero unless
\(j\equiv0\) or \(M/2\pmod M\), when it is respectively one or minus one.
More generally, if \(F=\sum_{j<d}c_j\zeta^j\), then
\(\mathbb E|F|^2=\sum_jc_j^2\).

Inverting all sites reverses the four coefficient columns, up to the
nonzero multiplier \(\gamma_A^{-1}\) on each row. Thus if a set of rows
loses rank modulo \(p\), every minor of the relevant size vanishes at both
\(\xi\) and \(\xi^{-1}\). These evaluations are distinct since \(M>2\).
For any nonzero lifted minor \(D\), it follows that
\[
                         p^2\mid N_{K/\mathbb Q}(D).         \tag{6}
\]
For an elementary justification, use multiplication by \(D\) on
\(\mathbb Z[X]/(X^d+1)\). Modulo \(p\) its image lies in two independent
evaluation kernels. The integral matrix therefore has at least two Smith
diagonal entries divisible by \(p\), and its determinant is the norm.

The distinction matters: (6) is applied to a **rank drop**, not to an
isolated three-column minor vanishing at just one finite-field root. The
three-row theorem does not claim that every individual three-column minor
preserves its nonvanishing.

## Proof of three-row transfer

Ranks zero, one and two cannot drop: distinct monic squarefree cubic
locators remain distinct monic polynomials on an injective grid. A complex
zero minor remains zero after reduction, so rank cannot increase.

Consider three independent rows. First suppose their products are not all
equal. Columns 0 and 3 are independent. At least one of columns 1 and 2
extends them to rank three. Reversal/conjugation interchanges the two
resulting minors, up to sign and a root-of-unity factor. Consequently
\(D_{013}\ne0\). At any embedding, column Hadamard gives
\[
 |D_{013}|^2\le9\sum_{i=1}^3|s_i|^2.
\]
Take the product over embeddings and apply arithmetic-geometric mean,
using (5):
\[
                         |N(D_{013})|^2\le81^d.             \tag{7}
\]
If reduced rank were below three, (6) would give
\(p^4\le|N(D_{013})|^2\), contradicting (1).

If all products equal \(\gamma\), columns 0 and 3 are proportional and
\(D_{012}\ne0\). The three column norms are
\(\sqrt3,\sqrt S,\sqrt S\), where
\(S=\sum_{i=1}^3|s_i|^2\). Therefore
\[
 |D_{012}|^2\le3S^2,
 \qquad |N(D_{012})|^2
 \le3^d(\mathbb E S)^{2d}\le243^d.                         \tag{8}
\]
Again (6) and (1) exclude the rank drop. Choose a basis of at most three
actual rows to obtain the theorem for every family. Any four-dimensional
family contains three independent actual rows, giving the final assertion.

No enumeration of triples is needed. In particular the proof includes
triples that have unrelated supports and no common symmetry.

## An eight-unit trace bound for an equal-product difference

For distinct three-subsets \(A,B\) with \(\gamma_A=\gamma_B\), put
\(u=s_A-s_B\). Then
\[
                              \mathbb E|u|^2\le8.           \tag{9}
\]
Cancel common sites and write \(h=|A\setminus B|=|B\setminus A|\le3\).
The energy is \(2h\), minus twice the number of antipodal pairs within
either remaining set, plus twice the number of cross antipodal pairs.
For \(h\le2\) this is at most eight. For \(h=3\), two cross antipodal pairs
would force the third roots to be equal, because their products are equal
and the two minus signs cancel. This contradicts cancellation of common
sites. Three cross pairs would negate the product, also impossible in
characteristic zero. Thus there is at most one cross pair and the energy
is at most eight. This proves (9) without a bound on \(M\).

## Four rows with two products

If all four products agree, rank is at most three and the first theorem
applies. Otherwise there are two multiplicity patterns.

For the **three-plus-one** pattern, subtract \(\gamma\) times column 0
from column 3, where \(\gamma\) is the triple product value. Expansion along
column 3 gives
\[
                      D=\pm(\delta-\gamma)D_{012},
\]
where \(D_{012}\) uses the three equal-product rows. Since each conjugate
of \(\delta-\gamma\) has modulus at most two, (8) implies
\[
                  |N(D)|^2\le972^d<1024^d.                 \tag{10}
\]

For the **two-plus-two** pattern, put
\(u=s_1-s_2\), \(v=s_3-s_4\), with group products \(\gamma,\delta\).
Subtract within the pairs and expand along columns 0 and 3:
\[
 D=\pm(\delta-\gamma)
               (\delta u\overline v-\gamma\overline u v).
\]
At each embedding \(|D|\le4|u||v|\). Equation (9) and arithmetic-geometric
mean give
\[
                         |N(D)|\le4^d8^{d/2}8^{d/2}=32^d.  \tag{11}
\]
Equations (10) and (11) establish the same bound for both patterns.

The remaining factor needed at the named primes is a ramified valuation.
Let \(\pi=\zeta-1\), whose absolute norm is two. Translate the polynomial
variable by one. Since every \(\zeta^a-1\) is divisible by \(\pi\), the
four coefficient columns have factors \(1,\pi,\pi^2,\pi^3\). Translation
has determinant one on the coefficient space. Hence
\[
                  \pi^6\mid D,\qquad 64\mid N(D).           \tag{12}
\]
A nonzero determinant that vanished modulo \(p\) would satisfy both (6)
and (12). As \(p\) is odd, \(64p^2\mid N(D)\), contradicting (2) and
(11). Applying this to four independent actual rows and then using the
three-row theorem proves full rank preservation for any number of rows
with two product values.

## The unrestricted four-row bound and its limitation

For four arbitrary rows put \(S=\sum_{i=1}^4|s_i|^2\). The two outer
column norms are two and the two middle column norms are \(\sqrt S\).
Thus
\[
        |D|\le4S,\qquad |N(D)|\le4^d(\mathbb E S)^d\le48^d. \tag{13}
\]
Together with (6) and (12), this proves (3).

### A three-by-three integer test for arbitrary four rows

Write the three nonconstant columns as \(c_1,c_2,c_3\in K^4\), and project
orthogonally away from the monic column \(\mathbf1\). Define the integral
symmetric matrix
\[
 H_{ij}=4\mathbb E\sum_{r=1}^4\overline{c_{ri}}c_{rj}
       -\mathbb E\left(\overline{\sum_r c_{ri}}\sum_r c_{rj}\right),
 \qquad h=\det H.                                          \tag{14}
\]
Every entry is an integer: each trace is a signed coefficient dot product
in the dyadic power basis. Thus this test needs only equality or antipodal
comparisons of the exponents in the three columns, followed by one
three-by-three determinant. In particular it does not compute a large
cyclotomic norm or enumerate triples and quartets of rows.

**Projected trace-Gram certificate.** Every nonzero four-row determinant
satisfies
\[
                  |N(D)|^2\le(h/16)^d.
\]
Consequently its nonvanishing survives every reduction above \(p\) if
\[
                  h^d<4096p^4\,16^d.                       \tag{15}
\]
If \(h=0\), the original determinant is identically zero, rather than an
exception to the certificate.

For a proof, let \(G_\sigma\) be the three-by-three Gram matrix of the
projected columns at embedding \(\sigma\). The squared determinant is
\(4\det G_\sigma\) and \(\mathbb E G_\sigma=H/4\). When \(D\ne0\) every
\(G_\sigma\) and their average \(\overline G\) are positive definite.
Apply arithmetic-geometric mean to the three eigenvalues of
\(\overline G^{-1/2}G_\sigma\overline G^{-1/2}\), and then to their traces
across embeddings. Their average matrix is the identity, so
\(\prod_\sigma\det G_\sigma\le(\det\overline G)^d\). This gives
\(4^d(\det(H/4))^d=(h/16)^d\). If the average has a null vector, each
positive semidefinite summand has that null vector, so \(D=0\). Finally
use \(64p^2\mid N(D)\) to obtain (15).

At order 128, (15) holds for every integer **\(h\le17109\)** at \(P_1\)
and **\(h\le17866\)** at \(P_2\). At BLS order 256 the cutoff is
**\(h\le4264\)**. The program verifies the adjacent integer inequalities,
not decimal approximations to roots.

A useful universal subclass is immediate. In each of the following three
multisets, require that no exponent and its antipode occur together:

- the twelve individual root exponents;
- the twelve within-row pair sums;
- the four within-row triple sums.

Equal exponents and shared roots are allowed. Each of the first two
columns has total row energy 12, and its summed column has energy at
least 12. The last column has total row energy four and summed energy at
least four. Hence the diagonal of \(H\) is bounded by \((36,36,12)\).
Hadamard for the positive semidefinite matrix gives
\[
                         h\le36\cdot36\cdot12=15552.
\]
Thus **every such arbitrary quartet is certified at order 128 in both
named fields**, with no restriction on its number of root products. The
small determinant test is stronger than these sufficient antipodal
exclusions because it retains all off-diagonal correlations.

For example, the noncyclic quartet
\((0,1,4),(2,5,7),(3,8,12),(6,9,13)\) has four distinct products, minimal
conductor 128, and
\[
 H=\begin{pmatrix}36&6&-1\\6&34&3\\-1&3&12\end{pmatrix},
 \qquad h=13862.
\]
Its nonzero determinant and exact norm are independently checked by the
command below. The theorem, rather than that example, supplies universal
coverage of the stated class.

Common scaling can improve this certificate without changing the norm.
Adding \(a\) to every root exponent multiplies column \(j\) by
\(\zeta^{ja}\). The three diagonal entries of \(H\) stay fixed; its three
off-diagonal entries become coefficients of three precomputed signed
correlation polynomials at exponents \((j-i)a\). Testing all \(M\) scalings
therefore uses \(M\) three-by-three integer determinants after computing
these correlations. It is not a search over locator families. For the
quartet above, scaling by 59 lowers the height from 13862 to **13556**.
The verifier checks the selected matrix again by direct coefficient dot
products, and compares all scalings with the direct implementation in
180 regression cases.

The checker also uses the familiar power-basis energy norm bound from
[dyadic locator degree caps](dyadic-locator-degree-caps.md). If the expanded
minor has coefficient energy \(E\), then \(|N(D)|^2\le E^d\). Combining
this with (12) certifies transfer whenever \(E^d<4096p^4\). This energy
comparison is separate from (14), and the false universal bound on \(E\)
below is never assumed. For independent replay the checker also computes
the exact norm by the quadratic tower and tests
\(p\nmid N(D)\). This last check is a certificate for the supplied full
four-by-four minor at **every** conjugate; it is not an exhaustive search
of all minors or a statement about lower ranks of a dependent quartet.
The supplied checker always performs this exact norm replay; a larger
census could omit it when a sufficient inequality has already passed.

The height 48 in (13) is **sharp** as a universal norm height. At order
eight take the four triples obtained by adding \(0,2,4,6\) to \((0,1,3)\).
The middle sum has squared modulus three at every embedding, and the four
columns are orthogonal. The absolute norm of their determinant is
\(48^4\). The same configuration embeds into every larger dyadic group,
with norm \(48^d\). Its determinant has only small prime factors, so it is
not a production counterexample. But a uniform reduction of the constant
48 in this exact norm bound cannot finish the remaining cases. A successful
bound would have to use additional structure, such as minimal conductor
or removal of known rational factors.

A second attempted shortcut, replacing the norm bound by coefficient
energy at most \(48^2\), is **false**, already at order 16. The four triples
\[
        (11,2,4),\ (3,10,12),\ (0,14,7),\ (15,8,6)
\]
have determinant coefficient energy **4864**, exceeding 2304. Their joint
minimal conductor after common scaling is 16. The verifier records the
full exact power-basis calculation. Arithmetic-geometric mean bounds the
product of conjugate sizes; it does not supply this stronger energy bound.

## Reproduction and remaining search

Run from the repository root:

```text
python3 scripts/probes/probe_pp26_sharpheight.py --self-test --bounds
python3 scripts/probes/probe_pp26_sharpheight.py --census --order 8 --rows 3
python3 scripts/probes/probe_pp26_sharpheight.py --census --order 8 --rows 4
python3 scripts/probes/probe_pp26_sharpheight.py --order 128 --triples '[[0,1,4],[2,5,7],[3,8,12],[6,9,13]]'
```

The verifier uses only Python's standard library and exact integers. Its
norm recurrence is independently compared with the determinant of the
integer multiplication matrix in 80 cases. It checks 5,580 three-root
trace bounds, 12,551 equal-product pair bounds and 960 minor regressions
through order 256. It also checks primitive-root orders at all production
parameters, the exact inequalities (1)--(3), reciprocity, the valuation
(12), and both explicit obstructions above. The complete order-eight
censuses cover 27,720 triples (640 dependent) and 367,290 quartets
(64,620 dependent), agreeing in all three fields. These small exhaustive
censuses are separate from the universal written proofs.
The quartet checker accepts arbitrary supplied exponent triples, descends
to their minimal conductor after common scaling, and checks (15), the
power-basis energy bound, and the exact norm. A failed sufficient test is
reported as uncertified, not as a rank-drop witness. Primality of the named
field moduli is an existing repository input. No auxiliary probable-prime
or floating-point calculation is used.

At order 128 on either named field, a remaining rank failure must involve
**four complex-independent rows, reduced rank exactly three, and at least
three different root products**. It must also fail (15), and in particular
one of the three column multisets must contain an antipodal pair. At BLS
order 256, it must involve four complex-independent rows of reduced rank exactly three; the two-product
case at that order is not excluded by (2). These statements hold for
arbitrary families, not only selected cyclic configurations.

Common scaling of all sites sends a product to its multiple by a cube.
Since three is invertible modulo \(M\), any chosen row product can be
normalized to one. This is a valid reduction of the remaining finite
search in both characteristics. Odd Galois multipliers are not used to
omit finite-field tests: they change the selected prime above \(p\).
The new results remove the entire three-row rank-drop search, as well as
the two-product four-row search at the named-prime order-128 level. The
projected trace-Gram and energy tests can discard further configurations
before computing exact norms in a larger census. They do not complete the remaining four-row
enumeration.

For the coding application, \(n=2^{30}\), the four rates are
\(k/n\in\{1/2,1/4,1/8,1/16\}\), all interleaving widths are positive, and
\(B=\lfloor p/2^{128}\rfloor\) (respectively \(2^{30}\), \(2^{31}\), and the
\(154095187621958656428822154526901524485\)). None of (1)--(15) alone
asserts list safety at this
budget. The three-error puncture argument can have a column with complex
locator rank four and reduced rank three, precisely the remaining case.
Thus these results do not enlarge the complete named-field gradient
parameters or change a benchmark integer.
