# A matching argument for five grid poles

On the punctured order-256 quotient over the BLS scalar field, take
dimension 128 and 132 marked agreements as in the
[pole-pair test](mca-pole-pairs.md). Write $B=\lfloor p/2^{128}\rfloor$.
Here is a case where the image dimension can be eliminated entirely.

**Theorem.** If the minimal common degree is five and the minimal
divisor is supported on $\mu_{256}$, the received pair has at most
$B$ bad labels. Multiplicities and the puncture are allowed in the
divisor.

The key difficulty is that an equality over the BLS field may have
many lifts to formal chord products. A way around this is to keep
track of where a formal value lies relative to the center of the
binary cube. Values far from the center have a smaller multiplicity.
A single bound on the sum of these discounts over a lattice handles
all possible reductions of formal products simultaneously.

## 1. The two tests we need

Write $\zeta=7^{(p-1)/256}$ and take the
[regular locators](mca-combined-prefixes.md) $E_t$ of degree 123.
At most eleven exceptional labels are lost. The regular masks are
distinct, since two different folded labels explained on the same
agreement set give interpolants of both rows there. At any pole,
every regular locator is a unit. Use the challenge function $a$
and its image dimension $s$ on the length-five divisor.

The preceding [pole-pair theorem](mca-pole-pairs.md) implies that an
overrun would require $s\le2$. We prove two more exclusions, neither
of which assumes unique signed differences.

1. A multiple grid pole cannot have $a'=0$.
2. Three distinct grid poles cannot have the same $a$-value.

To see why this suffices, group the poles by value of $a$. Each
group now contributes the maximum multiplicity of any point in it
to the degree of the minimal polynomial, since the derivative is
nonzero wherever needed. The length of the group is at most twice
this maximum by the second test. Thus the total length is at most
$2s\le4$, contradicting length five.

## 2. A stationary point packs disjoint subcubes

Normalize the stationary point to $1$ by rotation. The logarithmic
derivative of $E_t$ at $1$ is constant by the locator identity.
For $1\le j\le127$ put
$$
 C_j=\frac{1+\zeta^j}{1-\zeta^j},\qquad
 s_j=1_{\mathrm{err}}(\zeta^j)-1_{\mathrm{err}}(\zeta^{-j}).
$$
Then $2 E_t'(1)/E_t(1)=123+\sum_j s_j C_j$. Record the remaining
point $-1$ separately. We use the implication
$$
             v\in\{-1,0,1\}^{127},\quad
             \sum v_j C_j=0\pmod p\quad\Longrightarrow\quad v=0.     \tag{1}
$$

Here the [weighted Haar certificate](mca-derivative-pole.md#why-reduction-to-bls-preserves-distinctness)
applies to $v$ itself. Its Haar vector is integral in the specified
lattice and has squared norm at most 668020. The check of the
congruence kernel forces that vector to vanish. For clarity about
the remaining formal step, express each column in the independent
odd leaf columns by the signed duplication identity. On a path from
the root to any leaf, 64 times the corresponding coefficient is a
sum of signed entries of $v$ with weights $1,2,4,\ldots,64$.
The largest nonzero digit on a path dominates all smaller ones.
This proves (1). It would be incorrect to apply (1) to arbitrary
differences of orientations, which can contain entries of size two.

For every attained $s$ take the subcube of all sign strings agreeing
with its nonzero entries. If two subcubes intersect, their orientations
never specify opposite nonzero entries. Their difference is ternary,
so (1) forces equality. For $r=|\operatorname{supp}s|$ the subcube
uses $2^{127-r}$ slots, giving $\sum_s 2^{-r}\le1$.

Every other inverse pair is empty or doubled. Membership of $-1$ is
prescribed by parity of $123-r$. Even ignoring the puncture the
number of masks is therefore at most
$$
 \max_{0\le r\le123}2^r\binom{127-r}{\lfloor(123-r)/2\rfloor}
       =20789956621573449824636107302197264384<B-40 .
$$

## 3. Three equal values give two products

At three different grid poles with the same $a$-value the
projective triple of locator evaluations is fixed. Normalize one
pole to exponent zero and call the other two exponents $s,t$.
The 253 sites other than these poles are available, allowing
extra inactive coordinates. The two ratios give prescribed
products of the chords $1-\zeta^i$ divided by their translates.
Fixed powers of $\zeta$ can be discarded because we work modulo
the order-256 subgroup.

Introduce the formal chord vectors $c_i$ for $i\ne0\bmod256$ by
$$
   c_{-i}=c_i,\qquad c_{2j}=c_j+c_{128-j},\qquad c_{2j+1}=e_j
                       \quad(0\le j<64\ \text{in the last rule}).
$$
The middle rule follows from factoring $1-X^2$. Reduction of
these vectors to actual products uses the logarithms to base 7
of the 64 odd chords modulo $q=(p-1)/256$. Every logarithm and
every column image is checked by the verifier. No independence
of the chords in the field is asserted.

Take the matrix $A$ with 253 rows
$$
                   (c_i-c_{i-s},\,c_i-c_{i-t}).
$$
Its rows can be partitioned into two independent sets over
$\mathbb Q$. Here is the finite certificate. Translate the first
pole to zero, and pick the other two in order of increasing
2-adic valuation of the displacement. Multiply the exponents
by an odd unit to make the first displacement $s=2^v$. Then
$t=sk$, $2\le k<256/s$. Necessarily $v\le6$. Swapping zero and
$s$ by reflection sends $k$ to $1-k$ modulo $256/s$. This leaves
247 cases in the verifier. Rechoosing the anchor changes the
two differences by an invertible block operation. Odd dilation
permutes the formal generators because it commutes with reflection
and the duplication rule. It is used only for this rank test.

In each case a diagonal matrix $\Delta$ with entries successive
powers of a small base gives $[A\mid\Delta A]$ of full row rank
over $\mathbb F_{1009}$. Expand a nonzero maximal minor along the
first block. Some term supplies complementary nonzero row minors,
after stripping off nonzero diagonal factors. The same two minors
are nonzero over the rationals.

## 4. Counting exact signatures with a discount

Write $w=x-\tfrac12\mathbf1$ for the centered mask, $P$ for
orthogonal projection onto the column space of $A$, and $n=253$.
All masks with one fixed formal signature $A^\top w$ have the
same $Pw$. In this class the two restrictions to the independent
row sets are both injective. If two masks agree on the first set,
the difference supported on the second is a linear dependence, and
conversely. Thus the masks form a matching between the two cubes.

For $\lambda$ in the column space, $\lambda^\top w$ is fixed on
the class. Write $M$ for its cardinality. Split
$\exp(\lambda^\top w)$ into the two factors from the partition,
sum over the matching and apply Cauchy–Schwarz. The two squared
sums can be enlarged to their full cubes, giving
$$
       M e^{\lambda^\top w}
       \le\prod_i(2\cosh\lambda_i)^{1/2}
       \le 2^{n/2}e^{\|\lambda\|^2/4}.
$$
The second inequality follows termwise from the series for $\cosh$.
Taking $\lambda=2Pw$ yields
$$
                  M\le 2^{n/2}e^{-\|Pw\|^2}.                      \tag{2}
$$

For each of the two individual ratios, consider the formal matrix
$A_i$ with **all** 254 allowed rows for that pair alone. Give
the row lattice $\Lambda_i$ the norm
$$
      |b|_i^2=\min_{A_i^\top y=b}\|y\|^2.
$$
When evaluating the centered signature $b_i$ of the joint mask,
extend $w$ by zero on the extra row. Extending $Pw$ by zero gives
the same single signature. Thus $|b_i|_i\le\|Pw\|$ for each ratio.
For fixed field ratios each $b_i$ belongs to one translate of the
kernel $K_i\subseteq\Lambda_i$ of the chord logarithm modulo $q$.
The translations include the fixed centering offsets. Inequality (2)
can now be summed over the larger Cartesian product of those translates.
The total number of masks is at most
$$
      2^{253/2}\,\Theta_{K_1}(1/2)\,\Theta_{K_2}(1/2),
       \qquad \Theta_K(t)=\sum_{v\in K}\exp(-t|v|^2).             \tag{3}
$$
Here a translated Gaussian sum is largest at the origin. Indeed,
periodize the Gaussian over the lattice. Its Fourier coefficients
are the Gaussian transform on the dual lattice divided by the
covolume, hence positive. The absolutely convergent Fourier series
is maximized when every phase is one.

## 5. The arithmetic in (3)

Translate the first pole to zero and interchange the two poles if
necessary. The 128 possible remaining displacements are checked
individually. Interchanging the poles negates the signatures and
does not change the norm. The
[verifier](../../../scripts/probes/probe_mca_chord_matching.py)
works as follows.

* Compute an integral basis of the row image by Hermite normal
  form. At displacement 128 the rank is 63. Delete one redundant
  coordinate only after computing the logarithm on the original
  basis. The projected basis is checked to have full rank.
* In these coordinates, the quotient metric is given by
  $(A_i^\top A_i)^{-1}$. This follows by taking the solution in
  the column space. Verify a basis for $K_i$ by integral membership
  in the image lattice, the congruence and the index
  $q/\gcd(q,\ell_1,\ldots,\ell_r)$ where the $\ell_j$ are the
  image-basis logarithms. Reduction of the basis uses a floating
  point approximation only to select an integer change of basis,
  which is checked to have determinant of absolute value one.
* Compute exact Gram–Schmidt data in the quotient metric. With
  squared orthogonal lengths $l_j$, summing one coefficient at a
  time and using the translated Gaussian inequality gives
  $$
       \Theta_K(1/4)\le
       \prod_j\left(1+\frac{2}{\exp(l_j/4)-1}\right).
  $$
  Here the two tails of a one-dimensional sum are bounded by
  geometric series using $k^2\ge k$ for positive integers.
  All exponential lower bounds in the verifier round down the
  argument and truncate its positive series. The factors in the
  product are rounded up.
* Choose an integer $R$ for which the resulting upper bound is
  strictly below $e^{R/4}/10$. The outward-rounded
  [integer enumeration](../../../scripts/probes/probe_lattice_enclosure.cpp)
  checks that the only vector of squared norm at most $R$ is zero.
  The scaling and error bounds are the ones described in the
  [pole-pair certificate](mca-pole-pairs.md). Thus
  $\Theta_K(1/2)-1\le e^{-R/4}\Theta_K(1/4)<1/10$.

In particular (3) is below $2^{253/2}(11/10)^2<B-40$.
This proves the second test and completes the written argument.

## Scope

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaChordMatching.lean)
proves the abstract disjoint packing inequality, the ternary
difference observation, weighted Cauchy–Schwarz for a matching and
the final budget comparison. The kernel checks, the analytic
estimates, and the passage from the received pair to these counting
problems are outside that module. The support hypothesis concerns
the actual denominator. Mixed endpoint and off-grid divisors,
higher degrees and the unrestricted physical problem are separate
questions.
