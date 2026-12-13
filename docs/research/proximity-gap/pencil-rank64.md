# A rank transfer for three partial fibers on 64 sites

Let \(p>2^{158}\) be a prime admitting a primitive 64th root \(z\).
On its order-64 subgroup suppose a rational function of degree at most 15
takes three distinct prescribed values at a total of at least 40 sites.
The targets may be in the algebraic closure. Give the exponents of
the three fibers three colors, and leave all other exponents blank.

**Theorem.** On the corresponding complex 64th roots there are polynomials
\(A,B\) of degree at most 19, not both zero, such that \(A=0\) on the
first color, \(B=0\) on the second and \(A+B=0\) on the third.
Coefficients can be taken in the 64th cyclotomic field. Common roots are
allowed. The same conclusion holds for any coloring with at most
15 of each color for which the matrix below has rank at most 35
after reduction.

This covers all possible 64-site quotient improvements to the first
named quarter-rate MCA bound. In fact an improvement in that quotient
requires degree \(m\le15\) and total hits \(r\) with \(2r-3m>36\)
by the [four-head reduction](quarter-four-heads-64-fibers.md).
Degree at most 12 cannot suffice. At 13 two fibers would be full
and have at least 12 additional equal-ratio sites. The seven-center
theorem there forces their locators to be even, impossible in odd
degree. At 14 or 15 one needs at least 40 or 41 hits respectively.
Neither a second full fiber nor a toric hypothesis is needed here.

The conclusion reduces the allowed colorings. It does not assert that
the same degree works in characteristic zero. A complex interpolant
in the indicated degree range can still have a rank drop on reduction.
The 64-site quotient and unrestricted production thresholds remain open.

## The matrix and its two prime divisors

Write \(q=20\), \(N=64\), \(r_0=2q=40\), and let \(\zeta\) be a
primitive complex 64th root. Form a matrix with one row for each
colored exponent \(s\). Its row is
\[
      e_s\otimes(1,\zeta^s,\ldots,\zeta^{19s}),
\]
using the three row vectors \((1,0),(0,1),(1,1)\) for the three colors.
A constant change of target coordinates over the residue field's
algebraic closure gives a nonzero polynomial pair of degree at most
15 vanishing against these rows at \(z\). Multiplication by
\(1,X,\ldots,X^4\) gives five linearly independent kernel vectors.
The rank over the residue field is therefore at most 35.

Fix any 40 rows. Let \(D\) be their determinant, and suppose it is
nonzero. The prime ideal above \(p\) given by \(\zeta\mapsto z\)
divides \(D\) to order at least five. Indeed elementary row operations
over the local ring make at least five rows zero in the residue
field. The same holds at the distinct prime ideal for \(z^{-1}\),
since reversing the powers changes each row by just a scalar.
The norm of \(D\) is divisible by \(p^{10}\).

Let \(v\) be the normalized valuation above 2, with \(v(2)=1\).
The defining polynomial \(X^{32}+1\) is Eisenstein after shifting
by one, so this prime is totally ramified. For distinct exponents
\(s,t\) we have \(32v(\zeta^s-\zeta^t)=2^{v_2(s-t)}\), by applying
the same fact to the smaller order of the quotient. Consequently
\[
 \frac1{32}\sum_{g\ {\rm odd}\bmod64}\log_2|D(\zeta^g)|-v(D)
       \ \ge\ \frac{10\log_2 p}{32} >49.375.                     \tag{1}
\]
We give an independently checkable upper bound below 49.236.

## Lower bounds at 2

In a Laplace expansion along the first 20 columns, the two groups of
20 rows must separate the first two colors. The third can be assigned
arbitrarily subject to the group sizes. A nonzero term is a product
of two Vandermonde determinants. Any two colors can be fixed on
opposite sides in this argument, by a unimodular change of basis
and row sign changes. For a single side its valuation, multiplied by
32, is the number of pairs on that side plus the sum over
\(j=1,\ldots,5\) of \(2^{j-1}\) times the number of pairs on that
side congruent modulo \(2^j\). This follows by expanding each
\(2^{v_2(s-t)}\).

Here are two lower bounds \(V_1,V_2\) for \(v(D)\).
Write \(C(x)=\binom{x}2\). At level \(j\), in a residue class with
color counts \(a,b,c\), let \(s=a+b+c\) and
\[
   H(a,b,c)=C(x)+C(s-x),\qquad
   x=\max(\lfloor s/2\rfloor,a,b).
\]
This minimizes the two side counts when the first two colors are
kept apart. Write \(H_*(a,b,c)\) for the sum of \(H\) over the
three choices of the free color. Minimizing independently in each
class and averaging over those three choices gives
\[
  V_1=\frac{2C(q)}{32}+
  \frac1{96}\sum_{j=1}^5 2^{j-1}\sum_{\rm classes}H_*(a,b,c).
\]

For \(V_2\), specify the actual number of each color on even exponents.
Let \(w(l)=\sum_{0\le b<a<l}2^{v_2(a-b)}\). Consecutive exponents
minimize the valuation for any given number \(l\) of sites, since
at every level the residue counts differ by at most one. Thus the cost
of a side with \(l\) even sites and \(q-l\) odd ones is at least
\[
     J(l)=2w(l)+2w(q-l)+l(q-l)
\]
in units of \(1/32\). For each choice of free color minimize the sum
of the two \(J\)'s over all feasible even-site splits. Take the
maximum of these three minima and divide by 32 to get \(V_2\).
Both bounds hold for every nonzero determinant.

## An upper bound at infinity

Turn the three target vectors into unit vectors at mutual angles of
120 degrees. This change has determinant of absolute value
\(\sqrt3/2\), and uses a harmless sign change on the third color.
Multiply each frequency column in both blocks by \(\sqrt{w_j}\),
with the 20 positive weights given by
\[
 (223,266,337,456,655,922,1321,1776,1997,2047)/1000
\]
followed by their reverse. The weights sum to \(q\).
Divide the rows by \(\sqrt q\) and remove the central frequency
by a complex phase. In the ordering by powers of the usual
complex root \(e^{2\pi i/64}\), the Gram entry at distance \(d\)
is
\[
   \frac1q\sum_{j=0}^{q-1}w_j\cos((2j-q+1)d\pi/64)
\]
for equal colors, and minus half that for distinct colors.
Thus the original log determinant is
\[
       q\log_2(2q/\sqrt3)-\sum_j\log_2 w_j+\tfrac12\log_2\det G .
\]
Changing the starting point in this circular ordering has no effect
on this expression. The phase choice can be made separately for
each starting point.

For a word \(w\) of at most seven sites, let \(G_w\) be this Gram
matrix on its nonblank positions, and put
\[
 L(w)=\tfrac12\log_2(\det G_{w^-}/\det G_w)
\]
where \(w^-\) deletes the last site and the empty determinant is one.
This is the loss in log volume on adding the last row. It is zero if
that site is blank. Orthogonalizing the full matrix can only increase
this loss compared with using the last six preceding sites. Average
over the 64 starting points. For a cyclic window \(w\) of seven
sites the loss charged to its last position is at least
\[
 f(w)=\frac{58L(w)+\sum_{j=1}^6L(\text{suffix of length }j)}{64}.
\]
The short suffixes handle the cut in the circular order. Averaging
also over all odd multipliers makes the reversal of a window equally
likely. Use \(f_*(w)\), the mean of \(f\) on the window and its reversal.
In particular the sum over positions of the averaged local losses
bounds the mean log determinant from above after subtraction.

## The integer certificate

The [verifier](../../../scripts/probes/probe_pencil_rank64.py)
uses a [dual certificate](../../../scripts/probes/pencil_rank64_dual.json)
of rational weights in units of \(2^{-24}\). It needs only Python.
The original numerical optimization need not be trusted.

Write \(P_d(w)\) for the indicator that the first site and the site
at distance \(d\) in the window are both colored. Let \(C_d(w)\)
be the indicator of the same nonblank color. The certificate gives
the following lower bound on \(f_*(w)\), checked separately on all
2,795 words up to color permutation.
\[
\begin{aligned}
  &c_0+c_1\,1_{w_0\ne0}+
     F(w_0\ldots w_5)-F(w_1\ldots w_6)\\
  &\quad+T(w_0,w_1,w_2)-T(w_0,w_3,w_6)
     +\sum_{d=1}^6(a_d P_d(w)+b_d C_d(w)).
\end{aligned}
\]
The constant \(c_0\) includes the worst rounding correction, three
units downward. The tables \(F,T\) use the canonical word obtained
by naming nonblank colors in order of first appearance.
The \(F\) terms telescope around the circle. The \(T\) terms cancel
on average because multiplication by three permutes the odd steps.

Let \(U_j,W_j\) count all colored pairs and same-color pairs,
respectively, in common residue classes modulo \(2^j\).
On averaging over odd multipliers the sum of the \(P_d\)'s around
the circle is \(2^j(U_j-U_{j+1})/16\) for \(j=v_2(d)\). Each
oriented difference in that valuation class is equally likely.
The \(C_d\)'s have the corresponding formula with \(W\).
Define \(A_j,B_j\) by summing the respective coefficients
\(a_d,b_d\) with \(v_2(d)=j\) and multiplying by \(2^j/16\),
using zero for \(j>2\).

Thus the total discount from the initial archimedean bound is at
least
\[
 64c_0+40c_1+(1-\lambda)V_1+\lambda V_2+
  \sum_{j=0}^2[A_j(U_j-U_{j+1})+B_j(W_j-W_{j+1})],
\]
with \(0\le\lambda\le1\) from the certificate. To verify a uniform
lower bound, split off the supplied two shifts times
\(U_0-U_1,W_0-W_1\). Evaluate them together with \(\lambda V_2\)
and the remaining \(W_0\) term by enumerating the five possible
sorted color sizes and their parity splits. For all other levels
group terms at equal \(j\). Subtract the supplied slope times
\(a+b+c\) at each residue class. Minimize over every sorted triple
fitting that class with each count at most 15. Multiply the minimum
by \(2^j\), and restore the slope times 40. Dropping consistency
between residue classes and levels only weakens the lower bound.

## Rounding and replay

The Gram computation uses \(S=2^{320}\). Starting with twice the
cosine at \(\pi/2\), five half-angle square roots rounded down give
twice the cosine at \(\pi/64\) to within three units of \(1/S\).
The recurrence \(t_{j+1}=t_1t_j-t_{j-1}\), \(t_0=2\), with rounding
down at each step gives \(2\cos(j\pi/64)\) for \(j\le32\).
If errors are measured in units of \(1/S\), the next error is
at most twice the previous one plus the preceding one plus eight.
Here the first approximation is at most two and the exact cosines
are at most two in absolute value. This bounds the errors by
\(3^{j+2}\). Symmetry covers all other indices. Including the final
rounding, Gram entries have error less than \(2^{60}/S\). The
determinant error is below \(2^{82}/S\) by expanding at most \(7!\)
products and changing one entry at a time. The checker uses exact
integer elimination and rejects an interval touching zero.

For a positive integer the binary log is bounded by retaining a
104-bit mantissa rounded down and taking 24 successive squarings,
renormalizing after each. Each rounding incurs log error below
\(2^{-103}\) in that mantissa. Restoring the original scale gives a
geometric sum of these errors and a discarded final fraction of at
most \(2^{-24}\). Hence two units at precision 24 cover the error.

~~~sh
python3 -B scripts/probes/probe_pencil_rank64.py
~~~

The resulting upper bound for the left side of (1) is
\(79299383850/1610612736<49.236\), a contradiction. Every choice
of 40 rows is therefore singular, which gives the asserted
simultaneous interpolation on all the colored sites. This is a
written proof with an exact integer verifier. It has no Lean proof.
