# Six degree-seven pairs at half rate

At the second named prime, a single received pair on any smooth
coset of size \(2^{30}\) yields **2,164,260,867 distinct bad scalars**
at **369,098,752 errors**. The budget is \(2^{31}\). Thus the first
failure at half rate is at most \(11n/32\), reducing the
[earlier ceiling](mca-two-rank-drops.md) by **11,184,811 errors**.
Lean proves this failure at the actual second prime. Matching safety
remains open. Within [rational transforms of this sextuple](septic-substitutions.md)
using power substitutions the threshold is exact.

More generally take \(n=16s\) with \(4\mid s\), \(s\ge4\), dimension
\(k=8s\), and a field of size \(q\) containing the grid. Put
\(M=129s/4+3\). If \(q>\binom M2\), then at least \(M\) labels occur
at \(11n/32\) errors. This holds at every positive interleaving width.

## Six pairs from one word

Scale to the subgroup \(H\). Choose a primitive sixteenth root \(z\),
put \(a=z^2\), and label the fibers \(H_j=\{x\in H:x^s=z^j\}\).
Each has \(s\) points. Use two polynomials \(U,V\) in \(Y\) with the
following coefficients in degrees 15 through 8, zero in lower degrees.
\[
\begin{aligned}
 u&=(-1-a+a^2-a^3,\ 0,\ 2a-2a^2,\ 2-2a+2a^2,\ -1+a-a^2-a^3,\ 2,\ 0,\ 0),\\
 v&=(-1-a^3,\ 0,\ a^3-a^2,\ -a+a^2-a^3,\ 0,\ 0,\ 0,\ 1).
\end{aligned}
\]
For \(i=0,\ldots,5\) define the error sets by their bit masks, with
bit \(j\) standing for site \(z^j\).

| \(i\) | Mask | \(T_i\) |
|---|---:|---|
| 0 | 791 | 0, 1, 2, 4, 8, 9 |
| 1 | 24692 | 2, 4, 5, 6, 13, 14 |
| 2 | 25378 | 1, 5, 8, 9, 13, 14 |
| 3 | 33730 | 1, 6, 7, 8, 9, 15 |
| 4 | 34972 | 2, 3, 4, 7, 11, 15 |
| 5 | 57505 | 0, 5, 7, 13, 14, 15 |

There are six pairs \(U_i,V_i\) of degree at most seven, matching
\(U,V\) at the ten sites outside \(T_i\). Write
\(D_{ji}=(U-U_i,V-V_i)(z^j)\) for \(j\in T_i\).
The 36 discrepancies are nonzero. At each \(j\) their directions
are distinct. Also the direction \(D_{2,4}\) occurs only once, and its
first coordinate is \(\rho=1+a-a^2+a^3\) times its second coordinate.

**Verification.** Put \(L_T(Y)=\prod_{j\in T}(Y-z^j)\), and let
\(\langle L,u\rangle=\sum_r [Y^r]L\cdot u_r\), indexing from zero.
For each \(T_i\), the dot products of \(L_{T_i}\) and \(YL_{T_i}\)
with both rows vanish. These 24 short equations are checked over
\(\mathbb Z[z]/(z^8+1)\).

Indeed the moment vector \((\sum_{j=0}^{15}U(z^j)(z^j)^r/(16(z^j)^{15}))_{r=0}^7\)
is \(u\), and similarly for \(v\). The moment kernel is exactly
the evaluations of degree-below-eight polynomials by root
orthogonality and Vandermonde rank. Inside the eight-dimensional
moment space the six columns \((1,x,\ldots,x^7)^t\), \(x=z^j\)
for \(j\in T_i\), span the simultaneous kernel of the two displayed
locator tests. Thus the discrepancies on this set can supply both
moments, giving the asserted polynomials. Pairing with
\(L_{T_i\setminus\{j\}}\) extracts the direction vector
\[
  \left(\langle L_{T_i\setminus\{j\}},u\rangle,
        \langle L_{T_i\setminus\{j\}},v\rangle\right)
\]
up to the nonzero factor \(L_{T_i}'(x)/(16x^{15})\).
The verifier checks the \(\rho\) identity, then all determinants
between two such vectors at the same site or involving the special
direction. Their integer norms are powers of two. The exponents
11, 12, 13, 14, 16, 17, 18, 19 and 22 occur respectively
4, 4, 8, 4, 20, 4, 15, 4 and 2 times. The norm is computed by
multiplying the eight odd conjugates. In a field containing an
order-sixteen root this product stays nonzero. This proves all
necessary separations, including at the special direction.

## One singular site

Take a monic locator \(J\) with distinct roots at \(s/4-1\) sites
in each of \(H_2,H_7\) and \(s/4\) sites in each of \(H_8,H_{13}\).
Its degree is \(s-2\). Choose \(b\in H_2\) off these roots.
For a parameter \(\lambda\) apply the following transformation to
the center pair and all six pairs, setting \(Y=X^s\) in its inputs.
\[
 (F,G)\ \longmapsto\
 \left(J(X)(X-b)\big(G(Y)+\lambda(F(Y)-\rho G(Y))\big),
       J(X)(F(Y)-\rho G(Y))\right).
\]
Receive the transformed center. The six transformed polynomial pairs
have degree at most \(7s+s-2+1=k-1\). Every non-root site except
\(b\) has an invertible transformation on values. At \(b\) exactly
the special discrepancy vanishes, adding one agreement to pair 4.

Each pair has \(10s\) ordinary matching sites before adding the
roots on its two error fibers among \(2,7,8,13\). Pair 4 has both
smaller root counts, pair 2 both larger counts, and the others one
of each. Including \(b\), their joint core sizes are
\[
        c_i=21s/2-1+\mathbf{1}_{i=2}.
\]

## Separating all scheduled labels

At each site \(x\in H_j\) outside the roots of \(J\) and distinct
from \(b\), use every \(i\) with \(j\in T_i\), except the event
\((j,i)=(2,4)\). If \(D_{ji}=(d_0,d_1)\), the fresh scalar is
\[
       -(x-b)\left(\lambda+\frac{d_1}{d_0-\rho d_1}\right).
\]
The denominator is nonzero. At the same site the scalars are
distinct by the determinant tests. At two different sites the
coefficients of \(\lambda\) differ, eliminating at most one parameter
for each pair of events.

The four selected fiber classes have three discrepancies apiece.
Thus \(36s-3(s-2)=33s+6\) events survive removal of the common
roots. Omit the remaining \(3s/4+1\) special events in \(H_2\)
and the two other events at \(b\). Exactly \(M=129s/4+3\) remain.
The size condition on \(q\) gives one parameter separating them all.

Each label has a folded degree-below-\(k\) message agreeing on the
corresponding core and the fresh site, at least \(21s/2\) sites.
A simultaneous explanation there would equal the two head
polynomials by uniqueness on the core, but the second coordinate
disagrees at the fresh site. This is a literal MCA witness.
Scaling the input variable transports the construction to any
coset. Additional rows may be filled with zeros.

## Reproduction

The [Lean seed](../../../ArkLib/Research/ProximityGap/Frontier/SepticHalfSeed.lean)
uses the sixteenth root obtained by raising the repository's certified
generator to the power \(2^{26}\). It subtracts the first pair and
uses the two coordinates \(V,U-\rho V\). The kernel directly checks
the six pairs on the sixteen quotient sites.
The [physical grid](../../../ArkLib/Research/ProximityGap/Frontier/SepticHalfGrid.lean)
uses one initial interval in each fiber for the roots. It checks all
six core sizes and the cardinality of the fresh schedule. The
[witness proof](../../../ArkLib/Research/ProximityGap/Frontier/SepticHalfWitness.lean)
proves the literal nonjoint agreement event, using the coarser
\(M^2<p\) comparison to separate labels.
The [probability theorem](../../../ArkLib/Research/ProximityGap/Frontier/SepticHalfFailure.lean)
gives the strict failure on every smooth coset and every positive
width in this prime field. The general field statement above uses
the separate written argument.

The [verifier](../../../scripts/probes/probe_septic_half_mca.py)
also interpolates directly at the named prime, independently of the
moment argument. A full 64-site control over \(\mathbb F_{65537}\)
tests every one of the 132 labels on the actual received rows at
22 errors. At \(n=2^{30}\), the maximum number of parameter exclusions
is 2,342,012,549,131,665,411, strictly below the second named prime.

~~~sh
python3 -B scripts/probes/probe_septic_half_mca.py
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SepticHalfFailure
~~~
