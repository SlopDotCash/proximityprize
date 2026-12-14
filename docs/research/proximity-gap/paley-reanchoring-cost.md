# The cost of replacing a Paley column by an auxiliary column

For fixed distinct anchors $a,r$ put $u(c)=(a-c)/(r-c)$ and
$X=u(b)/u(s)$. Then for a uniform projective $t$ off $a,r$,
$Z=u(b)/u(t)$ is uniform on the multiplicative group and
$$
 \chi(X)=\chi(Z)\chi(X/Z).
$$
Thus each factor is again an actual cross-ratio sign. With the
[Jacobi expansion](paley-mixed-ratio-spectrum.md), define
$$
 c_\theta=J(\chi,\bar\theta)/(p-1),\quad
 P_H(z)=\sum_{\theta\in H}c_\theta\theta(1-z),\qquad
 f_H(z)=\chi(z)-P_H(z),\quad m_H=\sum_{\theta\in H}|c_\theta|^2 .
$$
Extend all multiplicative characters by zero at zero, so $f_H(1)=1$.
One may delete any $o(p)$ frequencies per factor at $o(1)$ cost,
uniformly in the original four labels. However the signed average of
the surviving product retains exactly the following quadratic component.
$$
 \mathbb E_Z f_H(Z) f_J(X/Z)
 =(1-m_H)(1-m_J)\chi(X)+R(X),\qquad
 \|R\|_\infty\le\sqrt{m_H(1-m_H)m_J(1-m_J)}.                    \tag{1}
$$
For fixed families $R$ is orthogonal to $\chi$. The pointwise
bound also applies to families chosen after seeing $X$ but before
drawing the auxiliary site. Thus for $|H|,|J|\le p^{1-\eta}$,
the right side differs from $\chi(X)$ by $O(p^{-\eta})$ uniformly.
Any saving on the signed rectangle average of this residual product
still has to address the original character.

Indeed, on nonzero $z$ use the normalized counting inner product.
Then $\langle P_H,\chi\rangle=m_H$ by the Jacobi definition
(the omitted $z=0$ summand vanishes).
Also $\|P_H\|_2^2=m_H-|\sum_{\theta\in H}c_\theta|^2/(p-1)$ by
orthogonality on $1-z$, subtracting $1-z=1$.
Hence $f_H=(1-m_H)\chi+g_H$ with $g_H\perp\chi$ and
$\|g_H\|_2^2\le m_H(1-m_H)$. The same holds for $J$. Multiplicative
convolution kills the cross terms and Cauchy gives (1). Finally
$m_H\le p|H|/(p-1)^2$ by the Jacobi bound.

A sparse auxiliary set still works for this deletion step. For fixed
families and $0<\eta<1$, take $M=\lceil p^{1-\eta/2}\rceil$
distinct projective sites off the anchors and any sampling law whose
largest atom is $O(1/M)$. The $L^2$ norm of either deleted part on the
sample is at most $O(\sqrt{p m_H/M})$ or $O(\sqrt{p m_J/M})$ by
injectivity, giving absolute product error $O(p^{-\eta/4})$ by
expansion and Cauchy. This still approximates the original sign
pointwise. It gives no signed cancellation by itself.

The [finite probe](../../../scripts/probes/probe_paley_reanchoring_cost.py)
tests the identity and the norm bound on 7,474 ratios using
floating-point complex arithmetic. The [two-orientation estimate](paley-two-orientations.md)
keeps the four original labels.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAuxiliaryColumn.lean)
checks the unnormalized projection formula over any commutative ring,
given orthogonality, and the squared Cauchy bound over the reals.
The Jacobi coefficients, complex norm estimate and application to
the auxiliary site are written arguments.
