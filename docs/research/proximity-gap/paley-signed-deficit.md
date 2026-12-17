# The fourth trace below 0.614 at the square-root scale

For arbitrary subsets of sizes $m,n\ge4$ in an odd prime field, put $M_{ij}=\chi(i-j)$ on the rectangle. Then
$$
 \boxed{\displaystyle
 T=\frac{\operatorname{tr}((MM^\top)^2)}{m^2 n^2}\le 0.613995+2e,\qquad
 e=\left(\frac{p-1}{2mn}-\frac12\right)_+
       +\frac{1}{2\min(m,n)}+\frac{1}{\min(m,n)^2}.}
$$
Thus $\limsup T\le0.613995$ if both sizes diverge and $\liminf mn/p\ge1$. For graph primes and a principal set of size $(1+o(1))\sqrt p$, [four-site counting](paley-four-site-rank.md) gives a limiting singular ternary proportion at most $0.71049625$. This improves the [integrated estimate](paley-integrated-mean.md) by keeping the sign in the comparison of two prefix means, including the entire terminal interval. It does not imply a power saving.

The proof is written. The [certificate](../../../scripts/probes/probe_paley_signed_deficit.py) verifies the numerical inequalities, including pointwise quadratic minima and an integral bound by rational arithmetic.

## Preliminary bounds on the maximizing signs

Use the orientation and notation of the [joint trace](paley-joint-trace.md) and [integrated mean](paley-integrated-mean.md) proofs, with $\lambda=1/2$. All operator responses below use uniform probability measures. Let
$$
 a=0.6567,\quad K(t)=4(t-1/2)(1-t),\quad k=K(a),\quad
 w(t)=4t-2-k,\quad p_0(t)=\min(1,1/(2t)),\quad
 q_0(t)=1/2+k/(2w(t))\quad(t\ge a).
$$
Here $p_0$ denotes the unsquared comparison profile, so $D(z)=e+\int_0^z(p_0^2-q^2)$. The variable $q$ is the decreasing profile of switched nonnegative row means. Put $L=Q'+1/4$ and assume $T\ge0.613995+2e$. Write $\delta=0.614092431-0.613995=0.000097431$.

As in (1) of the integrated argument, the previous tangent bound yields
$$
                 0.14(0.75-Q')+\int_a^L w(q-q_0)^2<\delta.            \tag{1}
$$
The certificate checks the absorption and terminal constants at the new cutoff. In particular $Q\ge Q'>0.7493$, $L>0.9993$. Fix
$$
                  b=0.555,\qquad c=0.645,\qquad \theta=0.46.
$$
We have $q\ge c$ almost everywhere up to $a$. Otherwise $q\le c$ thereafter, while the integral of $w(q_0-c)_+^2$ over $[a,0.8]$ exceeds $0.000129$ by a lower sum, contradicting (1).

The following coarse tail bounds suffice:
$$
        \int_a^1 q^2<0.146,\qquad
        \int_a^1 q<0.223,\qquad \int_a^1 q>0.1967.
$$
Indeed $\|q-q_0\|_{L^2[a,L]}<0.016$ and the corresponding $L^1$ norm is below $0.010$ by (1). The integral of $q_0$ from $a$ to $x$ is $(x-a)/2+(k/8)\log(w(x)/w(a))$. The certificate bounds it above by $0.212$ at one and below by $0.2067$ at $0.999$. Also $\int_a^1 q_0^2<0.365^2$ as in the integrated argument. The omitted interval costs at most $0.0007$.

Thus $\int_0^a q^2\ge Q-0.146>0.603$. Since $1-q\le(1-q^2)/(1+c)$ there, $\int_0^a q>0.624$. For $b\le u\le c$ the threshold prefix $S_u=\{i:q_i\ge u\}$ has mass $z=z(u)\ge a$. As in the [coordinate optimality argument](paley-prefix-mean.md#how-the-opposite-orientation-pays-for-this-mean), its opposite response $W_z=M^*\mathbf1_{S_u}$ satisfies
$$
       W_z\ge-z+2\int_0^z q-\int_0^1 q
          \ge-a+\int_0^a q-\int_a^1 q>-0.26.
$$
The second inequality uses $q\ge b>1/2$ up to $z$. If also $z\ge L$, the first lower bound is at least $-1+\int_0^1 q-(1-z)>-0.18$.

## Keeping the signed deficit and charging the tail

Use the **full** energy deficit
$$
             G_*(u)=e+F(z)-\|W_z\|^2\ge (z-L)_+
$$
rather than subtracting the lower opposite cap from it. Here $F(z)=z^2-(z-1/2)_+^2$. Define $E(z)=\int_0^z(p_0-q)+e/2$. By the positive-part comparison of the [integrated estimate](paley-integrated-mean.md#a-lower-bound-on-the-energy-deficit), $E(z)\le s G_*(u)$ whenever $W_z\ge-r$ with $0\le r<1/2$ and $s=1/(1/2-r)$. Indeed the line of slope $s$ below $1/4$ joins $(-r)^2,-r$ to $1/4,1/2$ on the graph of the comparison function. The terminal derivative $1/2$ accounts for $e/2$ exactly.

For $u\in[b,c]$ we may therefore charge $\theta E(z)$ against $2G_*(u)$. On $z\ge L$ this costs at most $1.5G_*(u)$ by the stronger lower bound. For all other $u$ the same terminal reserve is free. Consequently
$$
      2\int_0^1 G_*(u)\,du\ge\theta\int_b^c E(z(u))\,du
                                  +\frac12\int_L^1 q(t)\,dt .
$$
The square-root tangent on $[0,a]$ gives
$$
        E(a)\ge a D(a)-\int_{1/2}^a D(t)\,dt .
$$
Use $z(u)\ge a$ on $[b,c]$, keep **both signs** of $p_0-q$ beyond $a$, and interchange the integrations. With $P(x)=\min(c-b,(x-b)_+)$ this gives
$$
 \int_b^c E(z(u))\,du\ge
 (c-b)\left(aD(a)-\int_{1/2}^a D\right)+\int_a^1(p_0-q)P(q).
$$

Return to the joint trace tangent proof **before** spending the terminal reserve. Keeping the full prefix deficit and the square for all $t\ge a$ gives
$$
 T-2e+2\int_0^1G_*+\int_a^1w(q-q_0)^2+
 0.06\int_{1/2}^a K'D \le C+k(0.75-Q).
$$
Here $C<0.614092431$ as before. The certificate verifies that $94\%$ of the derivative term absorbs the original $A$, and $0.06K'(a)>\theta(c-b)$. Substitute the two preceding estimates and
$$
 D(a)=0.75-Q-\int_a^1(p_0^2-q^2).
$$
Putting $j=k-\theta a(c-b)>0$ we obtain
$$
 \begin{aligned}
 S(t,x)&=w(t)(x-q_0(t))^2
       +\theta\left[(p_0(t)-x)P(x)-a(c-b)(p_0(t)^2-x^2)\right],\\
 \int_a^1 S(t,q(t))\,dt+\frac12\int_L^1 q(t)\,dt
     &<\delta+j(0.75-Q)\le\delta+j(1-L).                            \tag{2}
 \end{aligned}
$$

## Pointwise lower certificate

At grid points $t$ of spacing $h=10^{-4}$ on $[a,1]$, the script minimizes $S(t,x)$ on $[0,1]$ by splitting at $b,c$. Each piece is quadratic, so it checks both endpoints and the clamped vertex for positive leading coefficient. At every grid point from $0.999$ onward the minimum of $S(t,x)+x/2$ is at least the minimum of $S(t,x)$ plus $j$. Thus this extra cost can be included on the entire interval $[L,1]$.

To justify interpolation fix $x$. The second derivative in $t$ of either function is at most
$$
             8k^2/w(a)^3+\theta(c-b)/a^3<7.
$$
Indeed the first square is $w(t)(x-1/2)^2-k(x-1/2)+k^2/(4w(t))$ and the negative multiple of $p_0^2$ is concave. The function therefore lies above its chord minus $7h^2/8$, using either function separately at both endpoints even in a grid cell containing $L$. Round each grid minimum of $S$ down to a multiple of $10^{-15}$. The trapezoidal sum of those rounded minima minus $h^2$ equals
$$
                  \frac{98735055133617}{10^{18}}>\delta .
$$
The terminal interval pays an additional $j(1-L)$, contradicting (2).

## Formal scope

[PaleySignedDeficit](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedDeficit.lean)
proves the finite signed-mean inequality with a variable slope, the
terminal reserve inequality and the last scalar comparison. The
projective determinant input, sign optimization, integrations and
numerical quadrature remain separate steps.
