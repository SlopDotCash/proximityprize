# Rounding short integer Reed–Solomon lifts

The [integral lift criterion](paley-integral-rs.md) tests squared norm $pn$. Another available parameter is the sum of absolute values. Small sum of absolute values has a strong consequence independent of the support of the Paley expansion. This argument isolates a possible obstruction at the square-root scale. The [periodic staircase proof](paley-periodic-staircase.md) rules it out independently for every fixed absolute sum budget.

Fix $K\ge1$ and let $p$ be a sufficiently large odd prime. Use the symmetric Paley matrix $C$ on $I=\mathbf P^1(\mathbb F_p)$ as in that criterion. Let $f\in\Lambda_p$ have $\|f\|_1\le Kp$, with no requirement of centered representatives. Round $2f_i/p$ to its nearest integer $v_i$ and put
$$
         y=2f-pv=Ca,\qquad a=Cy/p,\qquad h=\sum_i a_i^2 .
$$
Then $a$ is integral and
$$
 \|v\|_1\le4K,\qquad \sum_i v_i\equiv0\bmod2,\qquad
 \|a\|_\infty\le 2K,\qquad h\ll_K\sqrt p.
$$
In fact either $h\le 24K^2$ or $h\asymp_K\sqrt p$. In the latter case there are two sets of sizes $\asymp_K\sqrt p$ with absolute relative quadratic discrepancy $\gg_K1$.

Thus even an $o(1)$ relative discrepancy bound uniform on rectangles with both side lengths comparable to $\sqrt p$ would imply that **every** such $f$ has the form
$$
                         f=(pv+Ca)/2
$$
with both $v$ and $a$ of bounded support and bounded coefficients, with bounds depending only on $K$. No such unrestricted $o(1)$ assertion is assumed below.

## An integrality test by a characteristic function

Write $b=f/p$. At every finite $t$,
$$
              b_\infty+\sum_{u\in\mathbb F_p} b_u\chi(t+u)
                    =(Cb)_t\in\mathbb Z .
$$
Exponentiate with $2\pi i$ and average over all $t$. We obtain
$$
                  1=e^{2\pi i b_\infty}\prod_{u\in\mathbb F_p}
                             \cos(2\pi b_u)+O_K(p^{-1/2}).               \tag{1}
$$
To see the error, use $\theta_u=2\pi b_u$ and replace each finite exponential by
$\cos\theta_u+i\sin\theta_u\,\chi(t+u)$. All factors have modulus at most one. The change at the single shift $t=-u$ costs at most $|1-\cos\theta_u|\le|\theta_u|$, so the mean error is at most $2\pi K/p$. Expand the modified product. For every nonempty subset $S$ the corresponding complete character average is at most $4|S|/\sqrt p$ in absolute value by the [squarefree estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean). The sum of $|S|$ times the absolute coefficients is at most
$$
                \sum_u |\sin\theta_u| \prod_{v\ne u}(1+|\sin\theta_v|)
                   \le 2\pi K e^{2\pi K}.
$$
This proves (1) even for unboundedly many occupied coordinates.

The real part of (1) bounds the product of the **absolute** cosines over all $I$ below by $1-O_K(p^{-1/2})$. For $|s|\le1/2$ we have $\cos(\pi s)\le e^{-2s^2}$ by $1-\cos(\pi s)=2\sin^2(\pi s/2)\ge2s^2$. Therefore
$$
                   \sum_i |2b_i-v_i|^2\ll_K p^{-1/2}.
$$
By (2) of the [lattice theorem](paley-integral-rs.md#an-orthogonal-integer-basis), $y$ is a lift, $a$ is integral and $ph=\|y\|_2^2\ll_K p^{3/2}$. Rounding gives $|v_i|\le4|b_i|$ and $|y_i|\le2|f_i|$. Hence $\|a\|_\infty\le\|y\|_1/p\le2K$. Since $a=2Cf/p-Cv$, an odd coordinate sum of $v$ would force $a$ to be odd at all but at most $4K$ sites, contradicting $h\ll_K\sqrt p$ for large $p$.

## The gap in squared lengths

The same character bound gives
$$
         \sum_{t\in I} y_t^4 \le 3p h^2+21\sqrt p\,h^4.
$$
Indeed among the ordered four-tuples of column indices, those with all multiplicities even contribute at most $3p h^2$ by the three pairings. Each has a zero in at least one row. Otherwise remove the even multiplicities, at cost at most two missing finite rows. There is at least one odd finite index by parity, even if infinity is present. Its product with all other odd finite factors gives a nonconstant squarefree character sum of degree at most four. Include the infinity row at cost at most one and use $\|a\|_1\le h$ from integrality.

For $h>0$, Hölder gives the reverse bound
$$
       \sum_t y_t^4\ge\frac{\|y\|_2^6}{\|y\|_1^2}
                          \ge\frac{p h^3}{4K^2}.
$$
Consequently if $h>24K^2$ then $h\ge\sqrt p/(168K^2)$. This leaves a critical range of order $\sqrt p$, regardless of how many terms were in the original expansion.

## A genuine rectangle in the remaining range

Let $B=\{t:|y_t|\ge h/(4K)\}$. The energy off $B$ is at most $ph/2$ by the absolute sum bound. Since $|y_t|\le\|a\|_1\le h$,
$$
                   \frac p{2h}\le|B|\le \frac{8K^2p}h .
$$
Thus $|B|\asymp_K\sqrt p$ and $\sum_{t\in B}|y_t|\ge p/2$. Remove infinity from rows and columns at cost $O_K(\sqrt p)$. Split $B$ by output sign, and the columns by the integer value of $a_u$, of absolute value at most $2K$. One of the boundedly many unweighted rectangle sums must have magnitude $\gg_K p$. Each side has size $O_K(\sqrt p)$ since $|\operatorname{supp}a|\le h$, so both sides also have size $\gg_K\sqrt p$. Reflection converts the entries to differences.

The use of (1) is specific to integral lifts. An arbitrary signed input of size $n$ has only $\|f\|_1\le\sqrt{(p+1)pn}$ from Cauchy–Schwarz. The exponential dependence on $K$ in the complete character expansion precludes substituting $K$ of order $\sqrt n$ for polynomial $n$. Even for fixed $K$, no exclusion of the critical range is proved here.
