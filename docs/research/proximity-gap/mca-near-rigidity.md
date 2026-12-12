# Near the pair-count ceiling all compatible deformations are collinear

The four-rate tests here use uniform lower bounds on hits. See [the BLS half-rate tests](mca-bls-half-pencil.md) for sharper field-specific assumptions and the distinction between failure bounds and fixed test radii.

This written argument uses [simultaneous projection](forced-vandermonde.md).
An [exact verifier](../../../scripts/probes/probe_mca_near_rigidity.py)
checks the four rate calculations. The collinear case remains possible.
Its implications for scalar lists are detailed [separately](mca-scalar-pencil.md).

Take \(n=2^{30}\), \(P=2^{128}\), \(P^2/4\le q<P^2\), \(B=\lfloor q/P\rfloor\), any domain \(D\) of \(n\) distinct points in \(F=\mathbb F_q\), and \(k\) and \(t_0\) as in the table. Write \(d=k-1\), \(s=t_0/n\), \(h=t_0-d\), \(L=\lfloor hs/10\rfloor\), \(\lambda=Ls^2/20\).

| Rate | Minimum hits \(t_0\) | \(h\) | \(L\) | \(\lfloor\lambda/4\rfloor\) |
|---|---:|---:|---:|---:|
| 1/2 | 553648132 | 16777221 | 865075 | 2874 |
| 1/4 | 281018368 | 12582913 | 329318 | 281 |
| 1/8 | 146800640 | 12582913 | 172032 | 40 |
| 1/16 | 73400320 | 6291457 | 43008 | 2 |

Let \(B<R\le B+2^{27}\) distinct degree-below-\(k\) scalar polynomials \(f_i\) each agree with a common center \(y\) on marked sets \(S_i\) of size \(t\ge t_0\). They may have more true hits. Write \(Rt=bn+r\), \(0\le r<n\), and
\[
 J=(n-r)\binom b2+r\binom{b+1}2,\qquad
 \Lambda=d\binom R2-J-(R-B)(q-n).
\]

**Theorem.** Suppose MCA is safe at \(t\) hits, meaning that every received pair has at most \(B\) bad scalars. Then \(\Lambda\ge0\). If also \(\Lambda\le\lambda R^2\), every compatible degree-at-most-\(k\) deformation \((y',(g_i))\) on the original marks satisfies
\[
 g_i=A f_i+C\quad\text{for every }i,\qquad A,C\in F(X).
\]
This also holds separately for every family of marks obtained by choosing **one common pivot** \(a\in D\), retaining marks already containing it and replacing any one hit by \(a\) on each remaining row. The line may depend on the deformation and on the chosen marks. Noncollinearity is certified by a nonzero three-row determinant of the columns \(1,f,g\) in \(F[X]\).

## A simultaneous root deduction

Fix one allowed family \(S'_i\), either original or exchanged. Let \(W\) be the space of all compatible tuples on it. In the original case \(W\) contains the given polynomials. For the exchange it contains their simultaneous multiples by \(X-a\), with center \((X-a)y\). At an external \(z\), group rows if every tuple in \(W\) evaluates them equally there. There are at most \(B\) groups by the subspace avoidance and quotient argument, since \(B(B+1)\le q\).

Let \(r_{ij}\) count the external points with forced equality of rows \(i,j\). Then \(\sum_{i<j}r_{ij}\ge(R-B)(q-n)\). All these forced equalities are zeros of \(f_i-f_j\) in both cases, since the pivot multiplier cannot vanish externally. Put \(a_{ij}=|S_i\cap S_j|\) on the **original** marks and \(e_{ij}=d-a_{ij}-r_{ij}\). These are nonnegative. For \(m_x=\#\{i:x\in S_i\}\), summation gives
\[
 \sum_{i<j}e_{ij}+\left(\sum_x\binom{m_x}2-J\right)\le\Lambda .
\]
Both summands are nonnegative. On writing \(p_x=m_x/R\), subtraction of the balanced integer variance yields
\[
 \sum_x(p_x-t/n)^2
 \le (2\Lambda+r(1-r/n))/R^2\le 2\lambda+1 .
\]
The last inequality uses \(R>2^{126}\).

## Many neighbors on each low-degree line

Call an edge good if \(e_{ij}\le L\), and a row typical if at most \(sR/5\) incident edges are not good. The number of atypical rows is at most \(10\lambda R/(Ls)=sR/2\) by summing degrees. Fix any compatible deformation \(g\). The distinct points \(P_i=(f_i,g_i)\) in \(F(X)^2\) all have distinct first coordinates. On every good edge the slope
\[
 A_{ij}=(g_i-g_j)/(f_i-f_j)
\]
has reduced numerator degree at most \(L+3\) and denominator degree at most \(L+2\), allowing zero numerator. The differences share the \(r_{ij}\) forced external roots and at least \(a_{ij}-2\) original common marked roots after the two possible removals.

Fix a typical \(i\) and a good neighbor \(j\). The set
\[
 T=\{x\in S_j:f_i(x)\ne y(x)\}
\]
has at least \(h\) points because \(f_i-f_j\) has at most \(d\) roots. By Cauchy–Schwarz the average number of hits in \(T\) per row is at least
\[
 |T|\left(s-\sqrt{(2\lambda+1)/h}\right)\ge 0.9s|T|.
\]
This counts only the original marks. For each row \(l\) count the sites of \(T\cap S_l\) retained by both \(j\) and \(l\). At most two sites are lost per row. If the edge \(il\) is good and this count exceeds \(2L+5\), then \(A_{ij}=A_{il}\). Indeed both denominators are nonzero at these sites, both slopes evaluate to \((g_i(x)-y'(x))/(f_i(x)-y(x))\), and the cross-product difference has degree at most \(2L+5\). The row \(i\) itself has no such marked hits. Thus the fraction of rows on the good slope through \(i,j\) is at least
\[
 0.9s-s/5-(2L+7)/h > 0.49s .
\]
Here and below the rational inequalities use the table controls. Distinct good slopes through a typical point therefore number at most \(1/(0.49s)\).

There is a typical point with a good neighbor by the above counts. Take its resulting line containing at least \(0.49sR\) points. Any typical point off that line would see more than \(0.29sR\) of those points along good edges, all on distinct slopes. This is impossible since \(0.29sR>1/(0.49s)\). Hence every typical point belongs to a single line \(g=A f+C\), where \(A=N_0/D_0\) has the degree bounds of a good edge. The intercept satisfies \(D_0 C=D_0g_j-N_0 f_j\) for one point on the line, so it is polynomial after clearing \(D_0\), of degree at most \(k+L+2\).

## Recovering even the exceptional rows

There are at most \(16(2\lambda+1)/s^2\) columns with \(p_x<3s/4\), by the variance bound. Every other column has at least \(sR/4\) typical hits. At most \(4/s\) such columns can lose **all** typical hits under the exchange, since the total number of removed marks is at most \(R\). On all columns having a retained typical hit one has \(D_0 y'=N_0y+D_0 C\), including at roots of \(D_0\) by using the cleared equation.

For each row \(i\) the polynomial \(D_0g_i-N_0f_i-D_0 C\) of degree at most \(k+L+2\) vanishes on at least
\[
 t-1-16(2\lambda+1)/s^2-4/s > k+L+2
\]
sites, using the retained original marks. This proves the assertion for every row.

## Quantitative interpretation

At \(t=t_0\) let \(g\) be the largest integer \(a\in[0,2^{27}]\) with \(\Lambda(B+a)\ge0\). The balanced occupancy cost increases with \(R\), and the total cost \(d\binom R2-J\) also increases throughout this range. For the latter claim the increase of \(J\) is at most \(t_0( Rt_0/n+2)\) by distributing an additional \(t_0\) units to the smallest occupancies, and \(d-t_0^2/n>10^6\). The increase in total cost is at most \(dR<q-n\), so \(\Lambda\) decreases. The same holds for \(\Lambda-\lambda R^2\). At \(a=2^{27}\) slack is negative by the ordinary rate-specific transfer arithmetic, or by the elementary bound below.

Let \(m=\lfloor\lambda/4\rfloor\). Every \(a\) from \(g-m+1\) through \(g\), with \(a\ge1\), has \(\Lambda(B+a)<m(q-n)\le\lambda(B+a)^2\), using \(q<(B+1)P\le4(B+1)^2\) and \(\Lambda(B+g+1)<0\). Larger actual \(t\) only decreases slack. Thus any noncollinear compatible tuple, on the original marks or after one exchange, rules out safety at these sizes. For a larger family one may retain a noncollinear triple and restrict to any needed intermediate size.

| Rate | BLS pair allowance | BLS allowance if noncollinearity is available | Gain |
|---|---:|---:|---:|
| 1/2 | 56921738 | 56916530 | 5208 |
| 1/4 | 44126960 | 44126450 | 510 |
| 1/8 | 25845526 | 25845453 | 73 |
| 1/16 | 14058860 | 14058856 | 4 |

For the elementary endpoint check put \(c=2^{27}\), \(R=B+c\), and \(\alpha=(d-t_0^2/n)/2\). Then \((d\binom R2-J)/B\le\alpha(P+2c+c^2)+n(1+c)/2<c(P-n)\), by \(1\le B<P\) and the four fixed table inequalities. This gives the required negative slack. The result leaves open the fully collinear case and the much smaller list size \(B+1\).

## Actual interleaved lists and a degree-seven direction

The rank alternative gives an unconditional structural restriction for an interleaved list, without first finding any auxiliary center. Suppose the vector polynomials \(F_i\) are distinct, each component has degree at most \(d\), and all joint supports have size at least \(t\). There is a constant scalar linear combination of components giving distinct scalar polynomials \(f_i\). Each pair forbids at most a proper subspace, and \(\binom R2<q\) since \(R^2\le B(B+2^{28}+2^{54})<2BP\le2q\). The original vector components supply compatible deformations on those marks. Consequently under the theorem's safe-point and slack hypotheses all \(F_i\) lie on one affine line over \(F(X)\). A single noncollinear triple of vector polynomials suffices to obtain the improved allowance.

More precisely, write
\[
 F_i=F_1+P_i H
\]
where \(H\) is obtained by dividing \(F_2-F_1\) by the gcd of its components. Its components have gcd one. A polynomial Bézout combination of them gives one, so applying that combination to \(F_i-F_1\) shows that every \(P_i\) is polynomial. If \(w\) is the maximum component degree of \(H\), then \(\deg P_i\le d-w\). At every finite point at least one component of \(H\) is nonzero, so the original joint hits give scalar hits for the distinct \(P_i\) to a common center. Indeed at any marked site the value of \(P_i\) is determined by that component of the vector center. Using the external evaluation bound for the scalar \(P_i\) now gives
\[
 w\binom R2\le\Lambda .
\]
This extra inequality also holds for any such line representation without the near-equality assumption.

At the last pair allowance \(R=B+g\), slack is strictly below \(q-n\) using \(t_0\), hence also for every larger \(t\). The rank alternative applies because \(\lambda>4\). Since \(q<(B+1)P\le4B(B+1)\le4R(R-1)\), one has **\(w\le7\)** throughout the large-field range. At the BLS scalar field the exact degree caps are **2, 4, 1, 3** in the four respective rows, as checked by the same script. The remaining scalar-list obstacle is real since taking identical rows always yields a constant direction.
