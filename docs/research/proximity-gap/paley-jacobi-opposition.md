# Both Jacobi signs occur on every sufficiently large frequency difference set

Let $Y$ have any law $\nu$ on $\mathbb F_p^\times$, with $p$ odd.
Use the quadratic character $\chi$, set $m=p-1$, and write
$$
 c_\theta=m^{-1}\sum_{u\ne0}\chi(1-u)\bar\theta(u),
 \qquad b_\theta=c_\theta\mathbb E\theta(Y),\qquad
 C=\sum_y\nu(y)^2 .
$$
In particular the mixed-ratio law on two disjoint $N$-sets has
$C\ge1/(N(N-1))^2$. A simultaneous swap of both pairs actually
gives $C\ge2/(N(N-1))^2$.

For any nonempty set $B$ of multiplicative characters take
$w_\theta=|B\cap\theta B|/|B|$. For either sign we have
$$
 \boxed{\quad
 \sum_\theta w_\theta(\pm\operatorname{Re} b_\theta)_+
 \ge \frac{\sqrt p |B| C}{4m}-1-\frac1{2\sqrt p}.
 \quad}                                                        \tag{1}
$$
The net weighted sum has magnitude at most one. Each weight is at
most one and is supported on $BB^{-1}$. Thus every such difference
set with $|B|\ge p^{1/2+\epsilon}N^4$ contains polynomially large
mass of **both signs**, even grouping inverse characters together.
This includes subgroups and progressions centered at the identity
(obtained from a progression of half the length). The estimate is
uniform on the original rectangle. It does not require thinning.
For $B$ the whole group, (1) is nontrivial in the guaranteed range
$N\le p^{1/8-\epsilon}$. The proof also applies over odd finite fields.

## Proof

Write $K(t)=(m|B|)^{-1}|\sum_{\beta\in B}\beta(t)|^2$.
This is a probability law on the multiplicative group and
$w_\theta=\mathbb E_{t\sim K}\theta(t)$ by orthogonality.
Thus $\sum w_\theta b_\theta=\mathbb E_{t,Y}\chi(1-tY)$.
For independent copies $Y,Z$, put $M=\mathbb E K(Y/Z)\ge |B|C/m$.
The two exceptional Jacobi frequencies $1,\chi$ have coefficient
modulus $1/m$, and all others have modulus $\sqrt p/m$. Hence
$$
 \sum_\theta w_\theta |b_\theta|^2
 =\frac{pM-1-w_\chi|\mathbb E\chi(Y)|^2}{m}.
$$

For every $x\ne0$, character orthogonality also gives
$$
 \sum_\theta c_\theta^2\theta(x)
 =m^{-1}\sum_{u\ne0}\chi(u(1-u)(u-x)).
$$
For $x=1$ the inner sum is $-\chi(-1)$. Otherwise the cubic is
squarefree, so the Hasse bound for its elliptic curve gives
absolute value at most $2\sqrt p$. Average at $x=tYZ$ to obtain
$|\sum w_\theta b_\theta^2|\le 2\sqrt p/m$.
The identity $2(\operatorname{Re} b)^2=|b|^2+\operatorname{Re}(b^2)$
and $|\operatorname{Re} b|\le\sqrt p/m$ now give
$$
 2\sqrt p\sum w_\theta|\operatorname{Re} b_\theta|
 \ge pM-2-2\sqrt p.
$$
Splitting by sign and using the net bound proves (1), with $M$
in place of $|B|C/m$.

## Limits of the argument

When $B$ is the full character group, the two-anchor laws have
$C=O(1/p)$ and can have essentially no negative mass. Actual sparse
rectangles must instead exhibit both signs. The net signed difference
can still be order one, so (1) does not settle Paley discrepancy.

The [finite replay](../../../scripts/probes/probe_paley_jacobi_opposition.py) tests these identities and
bounds for 2,228 cubics and 744 weighted rectangles over 31 primes.
The [Lean algebra](../../../ArkLib/Research/ProximityGap/Frontier/PaleyJacobiOpposition.lean) gives the finite algebra for the signed
square expansion and the mass bound from supplied arithmetic estimates,
as well as the coherent two-anchor numerator comparison.
