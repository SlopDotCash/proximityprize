# All dyadic conductors share one Fourier energy

At the first prime and the quarter-rate MCA successor, every possible
[split pencil](quarter-successor-split-pencil.md) satisfies
\[
                   e_0+e_\infty\le 98\,539\,602.
\]
The previous bound was 100,527,252. Here \(e_0,e_\infty\) are ramification
indices at the two source points. In particular a nonzero member of the
degree \(D=2^{28}-2\) pencil has degree at least **169,895,853** and
exponent span at least **169,895,852**. This is a restriction on a
counterexample. It does not exclude every pencil at 447,392,428 errors.

## Why combine the conductors?

The December 12 [OpenAI math release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026)
includes twelve manuscripts. The integer estimate in
[The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf),
Theorem A, has a sixfold exponential cutoff. The moving-form statement
in Theorem B allows a constant depending on field degree, form degree
and the chosen loss. Neither provides a numerical lift of a pencil
identity known at one split prime. Also, the contacts in
[the Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
are places of a number field. Distinct evaluation sites of our code
are not distinct primes of that field. The other new results on
periods, transcendence, special subvarieties and zeta zeros do not
supply that missing implication.

The more useful suggestion came from the comparison in §9 of the
abc paper and the [arithmetic tensor manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
Can the same small input pay for simultaneous constraints at different
places? The previous argument picks one pair of colors and tests its
odd moments, then descends if the top conductor vanishes. Working one
conductor at a time allows each conductor to use the whole energy.
Instead we take the product over **all nonzero conductors**. A missing
conductor seems to remove tests at the large prime. But its exact
vanishing forces divisibility at **two** in the primitive determinant.
That compensates for concentrating energy on fewer dimensions.

The proof below is elementary and independent of the claims in the
release. The comparison with previous work is with the local
[folded norm](quarter-successor-split-pencil.md) and
[transfer survey](surveys/2026-11-28-transfer-norms.md). We make no
claim of priority for the general resultant method.

## A window lemma for integer vectors

Let \(n=2^k\), \(k\ge1\), \(p>2^c\) an odd prime with \(n\mid p-1\),
and \(g\) of order \(n\) in its field. Let
\(F(X)=\sum_{a<n}b_aX^a\) with integer coefficients and
\(\sum b_a^2\le2^h\). Suppose the two halves of the coefficient vector
are different. For \(0\le i\le k\) put \(w_i=\varphi(2^i)\), so the
widths are \(1,1,2,4,\ldots,n/2\). For \(1\le t\le n\) define
\[
 C_i=\lceil tw_i/n\rceil,\qquad
 L=\sum_{i<k}\max(0,4c C_i-(2h+1)w_i).
\]
If \(F(g^j)=0\) for \(t\) consecutive integers \(j\), then
\[
                     4ct\le 2hn+L.                         \tag{1}
\]

**Proof.** Call a conductor missing if \(\Phi_{2^i}\mid F\) over
the rationals. The top one is present since reduction modulo
\(X^{n/2}+1\) subtracts the two halves. Let \(U\) be the set of missing
indices, \(u=\sum_{i\in U}w_i\) and \(m=n-u>0\). Write
\[
 R=\prod_{i\notin U}|\operatorname{Res}(\Phi_{2^i},F)|.
\]
This is a positive integer. Let \(z\) count the tests in present
conductors. In the split algebra modulo \(p\), multiplication by
\(F\) on each conductor is diagonal in evaluation coordinates. Each
tested root gives a dimension in its kernel. The integer determinant
therefore has a factor of \(p\) per tested dimension, by Smith normal
form. This proves \(p^z\mid R\).

The product of all missing monic factors divides \(F\) in
\(\mathbb Z[X]\). Its resultant with the top polynomial has absolute
value \(2^u\). Indeed evaluating \(X^{n/2}+1\) at **each** lower
primitive root gives 2. Thus \(2^u\mid R\), already from the top
factor. The two divisibilities multiply because \(p\) is odd.

At the complex roots Parseval gives \(\sum_{\xi^n=1}|F(\xi)|^2
=n\sum b_a^2\). All missing values are zero. AM–GM on the other
\(m\) squared values gives
\[
           2^{2cz+2u}\le R^2\le(2^h n/m)^m .
\]
Now \(m\log(n/m)\le u\) and \(\log 2>2/3\), so
\(4cz+u\le2hm\). For \(i>0\) the exponents of order \(2^i\)
form one residue class modulo \(n/w_i\). Order one also gives a
single residue class modulo \(n\). Hence \(t\le z+\sum_{i\in U}C_i\).
Substituting and allowing every positive loss gives (1). This works
for windows crossing zero, including the test at zero.

## Split fibers

Let \(A,B\) be different complete simple fibers of size \(D\).
Take \(b_a=1_A(g^a)-1_B(g^a)\). The energy is \(2D\).
At the two ends the normalized locator expansions agree up to
orders \(e_\infty-1\) and \(e_0-1\) respectively. Indeed the ratio
of the two locators is a fractional linear transform of the pencil
map and has neither zero nor pole at either end. Taking the logarithmic
derivative gives equality of the corresponding power sums.
Thus \(F(g^j)=0\) for \(1-e_0\le j\le e_\infty-1\), including
\(j=0\) by equal sizes. We may truncate this window at any shorter
length. The first impossible lengths from (1) used here are as follows.

| \(k\) | \(h\) | \(c=158\) | \(c=159\) | \(c=254\) |
|---:|---:|---:|---:|---:|
| 30 | 29 | 98,539,602 | 97,919,857 | 61,296,291 |
| 29 | 28 | 47,570,846 | 47,271,658 | 29,591,317 |
| 30 | 28 | 95,141,686 | 94,543,311 | 59,182,627 |

At the first prime use the first column. If the two halves differ,
the first row bounds \(e_0+e_\infty\) since the window has length
\(e_0+e_\infty-1\). If they agree, the two disjoint fibers are
individually antipodally invariant. The ratio factors through
\(X^2\). On the squared group the fiber sizes are odd, so their
signed vector has unequal halves. Both original indices are twice
the quotient indices. The second row gives the stronger ceiling
**95,141,692** in this case. The maximum gives the announced bound.
A member with bottom and top exponents \(a,b\) satisfies \(a\le e_0\)
and \(D-b\le e_\infty\), proving the span claim. In the third row,
any two of the six degree-\(2^{27}-1\) split fibers of an inner map
on the original group have odd size. That row bounds the sum of
indices of the inner map itself. All three rows concern necessary
conditions when the corresponding split fibers exist.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicJointNorm.lean)
checks the conversion of the simultaneous determinant estimate to the
linear inequality, the sum over arbitrary missing conductors and the
three first-prime numerical contradictions. The determinant, Parseval
and pencil steps above remain written. The
[integer probe](../../../scripts/probes/probe_dyadic_joint_norm.py)
checks all nine comparisons and all 6,480 signed vectors at length
eight with unequal halves. Of those, 2,032 have a missing conductor
and 384 use both primes in the divisibility check.
