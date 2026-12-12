# A single squarefree external product on the full rectangle

This written refinement retains \(n\) distinct exact anchors and more than \(3\cdot 2^{104}\) distinct exact common neighbors. All cross-edge external factors are **pairwise coprime across the entire rectangle**, even for edges with four distinct endpoints and different equality values. The [exact checker](../../../scripts/probes/probe_mca_disjoint.py) verifies all rational comparisons. This is a [different test point](mca-split-biclique.md) from the near-ceiling examples. It assumes safety and the indicated list size at **476241586 errors**. Neither assumption has been established.

Use the BLS scalar field, \(n=2^{30}\), \(d=n/2-1\), \(t=597500238\), \(g=46276840\), \(R=\lfloor q/2^{128}\rfloor+g\). Suppose a scalar list of size \(R\) has at least \(t\) hits per row, with at least \(g\) evaluation losses at each external finite point as required by safety via the [supported evaluation argument](forced-vandermonde.md). All polynomials are distinct and have degree at most \(d\). Denote the total number of common true hits summed over unordered pairs by \(J'\), and its balanced lower bound for \(Rt\) hits by \(J\). Put
\[
 \Lambda=d\binom R2-J-g(q-n).
\]

At each external point \(z\), retain **exactly** \(g\) edges of a spanning forest in the evaluation classes. Call a pair complete if common true hits and assigned edges charge all \(d\) roots of its difference. Each uncharged external equality, counted as a point and an unordered pair, spends at least one unit of the uncharged degree budget \(\Lambda-(J'-J)\). At most \(\Lambda\) pairs are incomplete. If \(W_h\) counts length-two paths in the selected forests having \(h\) as an endpoint, summed over all external points, then
\[
 \sum_h W_h\le2\Lambda.
\]
Indeed the endpoints form an uncharged equality at that point and the forest admits only one path between them.

Write \(M\) for the number of exact rows. The total excess hits over \(Rt\) is at most \(\Lambda/\lfloor Rt/n\rfloor\) by the balanced pair cost. Hence \(M\ge M_0=0.999999989 R\). For the total true hit counts \(m_x\), expansion about \(Rt/n\) gives
\[
 \sum_x(m_x/R-t/n)^2\le (2\Lambda+n/4)/R^2<0.001^2.
\]
Thus among the exact rows both the hit fraction and the miss fraction are below \(0.56\) at every site.

Sample \(n\) exact anchors independently with replacement. For an exact row \(h\), let \(D_h\) be its complete degree among the exact rows, and \(x_h=D_h/M\). It survives as a common neighbor with probability \(x_h^n\). Conditional on this event of positive probability the anchors are independent uniform draws from its complete neighborhood.

Join two distinct surviving neighbors by a conflict edge when an external root is shared by a cross-edge of one and a cross-edge of the other. Put \(C=0.99M_0\). For \(D_h\ge C\) the conditional expectation of the conflict degree of \(h\) is at most
\[
 y_h=\frac{nW_h}{C}+\frac{2n^2dgR}{C^2}.
\]
Indeed a shared anchor gives a length-two forest path with endpoint \(h\), and the chance of sampling the middle vertex is at most \(n/C\). For distinct anchors there are at most \(dR\) assigned edge-point incidences involving \(h\). At each point there are at most \(2g\) oriented choices of a second forest edge. Sampling the two specified distinct anchors costs at most \(n^2/C^2\). This counts possible conflicts even before requiring survival of the other neighbor.

In any conflict graph an independent set of size at least the sum of \(1/(1+\deg h)\) exists by taking vertices earlier than all their neighbors in a random ordering. Conditional Jensen for this reciprocal shows that the expected independence number is at least
\[
 \sum_h\frac{x_h^n}{1+y_h}-M(0.99)^n,
\]
extending the formula for \(y_h\) to all exact rows and paying for the omitted small degrees. The function \(x^n/(1+y)\) is jointly convex on the nonnegative quadrant. Its Hessian has nonnegative diagonal and determinant \(n(n-2)x^{2n-2}/(1+y)^4\). The means satisfy
\[
 1-\overline x\le 1/M+2\Lambda/M^2 <12.116/n,\qquad
 \overline y\le\frac{2n\Lambda}{CM_0}+\frac{2n^2dgR}{C^2}<12.24.
\]
Thus the sum is at least \(M_0(1-12.116/n)^n/(1+\overline y)\).

Discard outcomes with repeated anchors or unanimous columns, costing at most \(\binom n2+Mn(0.56)^{n-1}\) in expectation. In the other outcomes, remove neighbors with a shared external root against two different anchors. For each pair of anchors there are at most \(d\) possible external points and at each such point at most one offending common neighbor by acyclicity. Thus this costs at most \(d\binom n2\). For the numerical lower bound the checker uses Bernoulli on \(2^{16}\) blocks of \(n/2^{16}\) factors. The two exponential losses together cost less than \(2R/2^{200}\) since \(0.99^{100}<1/2\) and \(0.56^2<1/2\). The checker gives over \(3\cdot2^{104}\) retained neighbors after all losses.

Writing \(A,H\) for the retained anchors and neighbors, and \(a_x,h_x\) for their respective hit counts, the conclusion is
\[
 0<a_x<n,\qquad
 \frac{\prod_{f\in A,\,g'\in H}(g'-f)}
      {\prod_{x\in D}(X-x)^{a_xh_x}}
 \quad\bigg|\quad\frac{X^q-X}{\prod_{x\in D}(X-x)}.
\]
Each cross-edge difference has degree exactly \(d\) and splits simply. Its only physical roots are the common hits. The right side has enough degree for this product, so this condition alone gives no degree-count contradiction.
