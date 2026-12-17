# Different anchor pairs force a strict gap below one quarter

Let $A,C$ be disjoint $N$-sets in the projective line over an odd prime
field, $4N^2\le p$, and $N\ge p^{3/16+\gamma}$ for fixed $\gamma>0$.
On uniform ordered distinct $a,r\in A$, $b,s\in C$, set
$$
       X=\frac{(a-b)(r-s)}{(a-s)(r-b)},\qquad Y=1-X.
$$
Use determinants for projective labels. For any $|H|\le\sqrt p$ and
$P(y)=\sum_{\theta\in H}c_\theta\theta(y)$ with $|c_\theta|\le1/\sqrt p$,
$$
                 \limsup_{p\to\infty}\mathbb E |P(Y)|
                       \le \frac14-6\cdot10^{-6}.                         \tag{1}
$$
All choices can depend on $p$. This improves the [one-quarter
bound](paley-fixed-triangles.md) for the mean absolute value and thus
also for a signed contribution from any such block of weak frequencies.
For the actual Jacobi coefficients first multiply by $(p-1)/p$ and
then restore the factor $p/(p-1)$, which does not affect (1).
This is a written proof. It does not give a power saving or a strict
gap for the density at a vanishing threshold.

## A compatibility condition on four directed edges

Define a bipartite graph on the ordered pairs in $A^2$ and $C^2$.
Use the threshold $p^{-\eta}$ of the
[quarter estimate](paley-fixed-triangles.md), with $\eta$ decreased
if necessary to be at most half the exponent of the two-orientation
bound with parameter $1/48$. Its edge indicator $E(a,r;b,s)$ is one when $a\ne r,b\ne s$ and
$$
  |P(Z)|\ge p^{-\eta},\qquad
  Z=1-X^{-1}=\frac{(a-r)(b-s)}{(a-b)(r-s)}.
$$
Thus $Z$ is the other orientation, equidistributed with $Y$.
Let $U(a,r;b,s)$ be the indicator of the union of the two directions.
It is symmetric within either pair. Throughout the proof expectations
use independent uniform draws including repeats. Invalid edges are zero.
Changing to distinct draws costs $O(1/N)$ for bounded quantities.
Delete both directions whenever the reverse edge is present. The
[reciprocal-edge estimate](paley-fixed-triangles.md) makes the deleted
density $o(1)$, so bounded averages change by $o(1)$. Write $E,U$
for the trimmed graph and its undirected union.

Take two row vertices $(a_i,r_i)$ and two column vertices $(b_j,s_j)$.
Call the four-edge event $K$, and write $X_0=X(a_1,a_2;b_1,b_2)$
and $X_1=X(r_1,r_2;s_1,s_2)$ when the sites are distinct.
Call $K$ clean when neither $U(a_1,a_2;b_1,b_2)$ nor
$U(r_1,r_2;s_1,s_2)$ holds. Then
$$
             (\mathbb E |P(Y)|)^4\le\Pr[K\text{ clean}]+o(1).        \tag{2}
$$

Indeed, let $W(q,v)$ be the indicator of the edge multiplied by
the conjugate phase of $P(Z)$, where $q=(a,r)$, $v=(b,s)$.
Set $F_\theta(q,v)=W(q,v)\theta(Z)$ on valid edges and zero elsewhere.
For any complex $F$, two applications of Cauchy give
$$
 |\mathbb E F|^4
 \le\mathbb E F(q_1,v_1)F(q_2,v_2)
          \overline{F(q_1,v_2)F(q_2,v_1)}.
$$
Multiply by $|c_\theta|$ and sum over $\theta$ with $F=F_\theta$.
By the triangle inequality and Jensen, since $\sum |c_\theta|\le1$,
the sum of left sides is at least $|\mathbb E W P(Z)|^4$.
This is $(\mathbb E|P(Y)|)^4+o(1)$ since small entries cost at most
$p^{-\eta}$ and the two orientations are equidistributed.

For the sum of right sides discard repeated sites at cost $O(1/N)$.
Cancellation on $K$ gives
$$
                 Z_{11}Z_{22}/(Z_{12}Z_{21})=1/(X_0X_1).
$$
Thus the averaged integrand has magnitude
$\mathbf1_K |G(X_0 X_1)|$, with
$G(x)=\sum_{\theta\in H}|c_\theta|\theta(x)$.
This is at most one. Fix the four labels of $X_1$.
If $U(a_1,a_2;b_1,b_2)$ holds, one of $P(1-X_0)$ and $P(1-1/X_0)$
is large. In the latter case view $G(X_0X_1)$ as a polynomial in
$1/X_0$ by inverting the characters. In either case the
[field-level simultaneous bound (6)](paley-two-orientations.md)
with parameter $1/48$ at $z,1-z$ shows that at most
$O(p^{1/3+1/72})$ values of $X_0$ allow $|G(X_0X_1)|\ge p^{-\eta}$ as
well, uniformly in $X_1$. By
[the four-site collision estimate](paley-active-pair-types.md)
their total probability is $O(p^{1/6+1/144}/N)=o(1)$.
This bounds the contribution of this additional edge by $o(1)$.
Exchange the roles for the other edge, obtaining (2).

## The cuts supplied by near equality

Write $d=\mathbb E E$, $e=\mathbb E U$, and $\delta=6\cdot10^{-6}$.
The [triangle and reciprocal-edge estimates](paley-fixed-triangles.md)
give $e=2d+o(1)$ and $d\le1/4+o(1)$. The mean triangle probabilities
in both families of links of $U$ are $o(1)$, since exchanging the
two colors preserves $X$. Suppose on a subsequence $\mathbb E |P(Y)|\ge1/4-\delta-o(1)$.
Since $|P|\le1$, this implies $d\ge1/4-\delta-o(1)$.

Put $\alpha=1-2U$. On three independent columns with the row pair
fixed, the product of the three edge signs of $\alpha$ has expectation,
after averaging the row pair, at least
$$
                   1-6e+12e^2-o(1).
$$
Indeed expanding gives a two-edge term equal to twelve times the mean
square of the normalized undirected degrees, and the three-edge term
is minus eight times the triangle probability. Thus the probability
of a negative product is at most $3e-6e^2+o(1)\le6\delta+o(1)$.
The same bound holds with rows and columns exchanged.

It follows that some sign matrix $h:A\times C\to\{1,-1\}$ satisfies
$$
  \Pr\big[\alpha(a,r;b,s)\ne h(a,b)h(a,s)h(r,b)h(r,s)\big]
                      \le18\delta+o(1).                             \tag{3}
$$
Indeed choose auxiliary $t\in A,v\in C$ independently and set
$h(a,b)=\alpha(a,t;b,v)$. Use one triangle on $a,r,t$ followed by
two on $b,s,v$ for row pairs $(a,t)$ and $(r,t)$. A union bound
and averaging give (3).

The mean of the product of the four $h$ entries in (3) is at most
$1-2e+36\delta+o(1)\le40\delta+o(1)$. It is the sum of fourth powers
of the singular values of $h/N$. Consequently
$$
             \|h/N\|_{\rm op}\le(40\delta)^{1/4}+o(1)=:\rho+o(1).   \tag{4}
$$

## Counting the same rectangles from a corner

Let $D_R,D_C$ be the normalized row and column degrees of $E$.
The undirected row degree $D_U$ (density on ordered column pairs)
satisfies $\mathbb E D_U^2\le e/2+o(1)$ by the per-link Mantel
inequality in the quarter bound. The mean reciprocal-edge count is
$o(1)$ after normalization, so $D_R=D_U/2+o(1)$ in mean square.
It follows that
$$
 \mathbb E (D_R-1/4)^2,\ \mathbb E (D_C-1/4)^2
                       \le\delta/4+o(1).                             \tag{5}
$$

Fix the second corner $q_2=(a_2,r_2)$, $v_2=(b_2,s_2)$ of an edge.
On its neighbor rectangle $E(q_1,v_2)E(q_2,v_1)=1$, where
$q_1=(a_1,r_1),v_1=(b_1,s_1)$, impose also $E(q_1,v_1)=1$.
On clean rectangles, by (3), up to total probability $36\delta+o(1)$ after
averaging the second corner, each of the following equalities holds:
$$
 \begin{aligned}
 h(a_1,b_1)&=h(a_1,b_2)h(a_2,b_1)h(a_2,b_2),\\
 h(r_1,s_1)&=h(r_1,s_2)h(r_2,s_1)h(r_2,s_2).
 \end{aligned}
$$
Also the product of the four $h$ entries on $(q_1,v_1)$ must be
negative except for another $18\delta+o(1)$ total error.
Expand the three sign indicators on the neighbor rectangle. Before
the factor $1/8$, the constant term contributes $D_R(q_2)D_C(v_2)$.
The three tests give independent formal sign monomials on the four
entries of $h$ on $(q_1,v_1)$, since two use opposite single entries
and the last uses all four. The seven nonconstant terms comprise two
single entries, two opposite pairs, two triples and the full product.
Each term also has separate row and column factors of absolute value
one on the neighbor rectangle and zero outside it.

### Five terms cost the square of the norm

Normalize operators on the pair spaces by $1/N^2$. The two
opposite-entry pairs have norm at most $\rho^2+o(1)$ by the tensor
product formula. The two three-entry patterns have the same bound.
After permuting labels each has form $h(a,b)h(a,s)h(r,s)$.
Acting on an array indexed by $(b,s)$, first apply $h/N$ to the $b$
coordinate, multiply entrywise by $h(a,s)$, then apply $h/N$ to the
$s$ coordinate. This costs at most $\|h/N\|_{\rm op}^2$ in Frobenius norm.

For the full product $H(a,r;b,s)=h(a,b)h(a,s)h(r,b)h(r,s)$, the
normalized row Gram kernel has entries
$$
   \mathbb E_{b,s} H(a,r;b,s)H(a',r';b,s)
   =(\mathbb E_b h(a,b)h(r,b)h(a',b)h(r',b))^2.
$$
Each entry is nonnegative. The mean of a row over $a',r'$ is
$$
 \mathbb E_{b,s} H(a,r;b,s)(\mathbb E_x h(x,b)h(x,s))^2
 \le \mathbb E_{b,s}(\mathbb E_x h(x,b)h(x,s))^2\le40\delta+o(1).
$$
The symmetric row-sum bound gives operator norm at most
$\rho^2+o(1)$ for the normalized $H$. Thus each of the five terms
is at most $(\rho^2+o(1))\sqrt{D_R(q_2)D_C(v_2)}$ in magnitude.

### The two single entries share a bound

At fixed $v_2$, let $f_1(a),f_2(r)$ be the two marginals of
$E(a,r;v_2)$, averaging over the other row label, and define
$g_1(b),g_2(s)$ similarly for $E(q_2;b,s)$ at fixed $q_2$.
The first single-entry term uses the factor
$h(a_1,b_1)h(a_1,b_2)h(a_2,b_1)h(a_2,b_2)$.
Only the neighbor indicators depend on $r_1,s_1$. After those
averages it costs at most $(\rho+o(1))\|f_1\|_2\|g_1\|_2$ by (4)
using probability norms. The other single entry has the same
estimate with index two.

For a directed link of density $D$, the sum of its two marginals
is the undirected degree function since reciprocal edges are absent.
The mean square of that function is at most $D+T/2$ for undirected
triangle density $T$. Indeed on each undirected edge the sum of
the endpoint degrees is at most one plus their common neighborhood
density. Multiply by the edge indicator and average. Nonnegativity
gives $\|f_1\|_2^2+\|f_2\|_2^2\le D_C(v_2)+T_C(v_2)/2$ and the
same for $g$ with $D_R,T_R$. Hence by Cauchy the sum of the two
costs is at most
$$
 (\rho+o(1))\sqrt{(D_R+T_R/2)(D_C+T_C/2)}.
$$
The triangle terms change its average by $o(1)$, even with the
additional indicator $E(q_2,v_2)$, by boundedness and the triangle
estimate.

Finally use the lower bound (2).
The proof of (5) gives $\mathbb E D_R^2,\mathbb E D_C^2\le d/4+o(1)$.
Consequently
$$
 \mathbb E E\sqrt{D_R D_C}\le
 \mathbb E E(D_R+D_C)/2\le d/4+o(1),\qquad
 \mathbb E E D_R D_C\le d/16+\delta/4+o(1).
$$
For the latter expand the two degrees about $1/4$. The linear
terms are bounded above by $o(1)$ by the second-moment bound;
the product of deviations costs at most $\delta/4+o(1)$ by (5).
Averaging the corner estimate now yields
$$
 (\mathbb E |P(Y)|)^4\le\Pr[K\text{ clean}]+o(1)\le
     d/128+\delta/32+(\rho+5\rho^2)d/32+54\delta+o(1).
$$
The limiting lower bound $(1/4-6\cdot10^{-6})^4$
exceeds $0.00390$, whereas $\rho<0.125$ makes the upper bound less
than $0.00388$. This proves (1).

## Scope and checks

The [complex box inequality](../../../ArkLib/Research/ProximityGap/Frontier/PaleyComplexBox.lean)
checks both Cauchy steps and the weighted fourth-power inequality in
Lean. The [degree estimates](../../../ArkLib/Research/ProximityGap/Frontier/PaleyQuarterDensity.lean)
check the marginal comparison and the final numerical contradiction.
The finite-field incidence and asymptotic arguments remain written.

The [finite replay](../../../scripts/probes/probe_paley_quarter_gap_box.py)
checks the strict numerical comparison, the four-cycle identities,
and the sign tests. The [phase lemma](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCornerPhase.lean)
also gives a pointwise variant. If the four individual mean projections
of the phases, after rotation and conjugation, are each at least
$0.94$, the mean real part of their product is at least $0.04$.
This is weaker than averaging first in (2).

The [rational construction](paley-corner-obstruction.md) explains why
the forbidden edge patterns alone still permit positive density.
For product weights and signed sums, the
[weak-matrix bound](paley-block-equivalence.md) applies to larger blocks.

The [four-entry estimate](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCornerOperator.lean)
checks Gram nonnegativity and the row sum bound for any finite real
matrix with entries of absolute value at most one.
