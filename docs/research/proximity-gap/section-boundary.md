# An elementary two-cut bound in five jet slots

This argument replaces the leading-coefficient calculation for the initial
proper section in [filtered incidence](filtered-incidence.md). It applies
to the 268 half-rate triples because each satisfies \(d>w+1\). It does
not establish the subsequent graph or differential-cut estimates.

Let \(C(A,B)\) count monomials in five variables of total degree at most
\(A\) and derivative weight at most \(B\), with weights 0 through 4.
For a prime polynomial of actual degree pair \((d,w)\) and a proper
section of actual pair \((u,z)\), the finite-dimensional bound from
`SectionHilbert.twoCuts` is
\[
  H(A,B)\le \Delta_{d,w}\Delta_{u,z} C(A,B),\qquad
  \Delta_{i,j}C(A,B)=C(A,B)-C(A-i,B-j).
\]
Here \(H\) is the dimension of the image in the coordinate ring.
Take \(d\ge w\), \(A\ge B+d+u\) and \(B\ge w+z+27\).
These last two conditions hold eventually along any ray of slope
\(A/B>1\). Use the actual pairs until after the differences.

## Two elementary counts

For fixed exponents \((k,l,r)\) in slots 2, 3, 4 set
\(m=2k+3l+4r\), \(p=k+l+r\). Define
\[
 T(B)=\#\{(k,l,r):m\le B\},\qquad
 P(A,B)=\sum_{m=B}(A+1-p).
\]
Whenever \(A\ge B\) the contribution to \(C(A,B)\) is
\(\sum_{i=0}^{B-m}(A+1-p-i)\) for \(m\le B\), and zero otherwise.

A diagonal difference \(\Delta_{1,1}\) removes exactly the summand
at \(i=0\) in each contributing triple, since the other summands match
those at \((A-1,B-1)\) after reducing \(i\) by one. A horizontal
difference \(\Delta_{1,0}\) contributes \(B+1-m\) per triple.
Consequently
\[
 \Delta_{1,0}^2 C=0,\qquad
 \Delta_{1,0}\Delta_{0,1}C=\Delta_{1,1}\Delta_{1,0}C=T(B),\qquad
 \Delta_{1,1}\Delta_{0,1}C=P(A,B).
\]
Telescope the first equation into \(w\) diagonal and \(d-w\)
horizontal steps, and the second into \(u\) horizontal and \(z\)
vertical steps. The differences commute and all intermediate points
satisfy the chamber condition. This gives at most
\[
 ((d-w)z+uw)T(B)+wz\max_{B-w-z\le s\le B}P(A,s).
\]
The diagonal decomposition matters here. Dropping a negative difference
before the decomposition would give a larger coefficient.

## Bounding the triangle and its boundary

Write \((k,l,r)=(k_0+6x,l_0+4y,r_0+3t)\), where the residues lie
in \([0,5]\times[0,3]\times[0,2]\). There are 72 classes. Each
has \(x+y+t\le\lfloor B/12\rfloor\), giving
\[
 T(B)\le72\binom{\lfloor B/12\rfloor+3}{3}\le (B+36)^3/144.
\]

On \(m=s\), exactly six classes occur. For each \(r_0\), two choices
of \(l_0\) have the parity of \(s\), and then the congruence
\(2k_0\equiv s-3l_0-4r_0\pmod {12}\) has a unique solution modulo
6. Put \(m_0=2k_0+3l_0+4r_0\le27\), \(p_0=k_0+l_0+r_0\) and
\(N=(s-m_0)/12\ge0\). Each coordinate sum over \(x+y+t=N\)
equals \(\binom{N+2}{3}\), by symmetry and the total coordinate sum.
Hence the class contributes exactly
\[
  (A+1-p_0)\binom{N+2}{2}-13\binom{N+2}{3}.
\]
Writing \(L=B-w-z-27\), we have \(L\le12N\le B\).
Bounding the positive term above and the subtracted term below gives
\[
 P(A,s)\le (A+1)(B+24)^2/48 -13L^3/1728.
\]

## Finite inequality and the graph input

Combining the inequalities gives the following bound with no
quasi-polynomial remainder or unquantified error term.
\[
 1728 H(A,B)+13wz(B-w-z-27)^3
 \le 12((d-w)z+uw)(B+36)^3 +36wz(A+1)(B+24)^2 .
\]
Set \((A,B)=(na,nb)\), \(a>b>0\). Divide by \(288n^3\) and
take the upper limit. The normalized three-dimensional coefficient is
\[
 \limsup_{n\to\infty}\frac{6H(na,nb)}{n^3}
 \le \frac{b^2}{288}\left(12b(dz+uw)+(36a-25b)wz\right).
\]
For the [proper-section estimate](eliminant-population.md), take
\((a,b)=(d,w+1)\). After taking this limit, enlarging the second
pair componentwise preserves the inequality by nonnegativity of both
coefficients. The two terms \(-12bwz\) and \(-13bwz\) from the
diagonal decomposition and the boundary respectively account for the
coefficient \(-25\). This bounds the filtered degree entering the graph construction.

## Lean comparison

[SectionHilbert](../../../ArkLib/Research/ProximityGap/Frontier/SectionHilbert.lean)
proves the two-cut inequality. The finite bounds in
[SectionEnvelope](../../../ArkLib/Research/ProximityGap/Frontier/SectionEnvelope.lean)
use a slightly different rounding. They increase the weight cap to
the next multiple of twelve and allow a fixed shift in the degree
cap. [SectionLeading](../../../ArkLib/Research/ProximityGap/Frontier/SectionLeading.lean)
bounds $1728H(na,nb)$ by the numerator of the displayed rational bound
times $n^3$, plus $C(n+1)^2$. This works even for $a=b$.
[SectionPopulation](../../../ArkLib/Research/ProximityGap/Frontier/SectionPopulation.lean)
then compares the cubic terms at depth $2^{29}+80$. It needs the lower
dimension estimate for the actual population. The
[one-fraction argument](section-interpolation.md) gives sufficient
conditions for that estimate.
