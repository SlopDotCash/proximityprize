# Integrating the opposite prefix constraint

For arbitrary sets of sizes $m,n\ge4$ in an odd prime field, the [prefix-mean comparison](paley-prefix-mean.md) improves to
$$
 \boxed{\displaystyle
 T\le 0.614056+2e,\qquad
 e=\left(\frac{p-1}{2mn}-\frac12\right)_+
     +\frac1{2\min(m,n)}+\frac1{\min(m,n)^2}.}
$$
Here $T$ is the normalized fourth trace, equal to $L$ for two anchors in the [independent histogram comparison](paley-cubic-cross-gram.md). In particular the limiting bound at $\liminf mn/p\ge1$ improves by $0.000036431$ over the [joint trace estimate](paley-joint-trace.md). It gives no power saving. This is a written argument with [an exact integer and rational certificate](../../../scripts/probes/probe_paley_integrated_mean.py) for the scalar calculations and the integral lower bound.

Instead of trapping all selected thresholds between two common prefixes, keep the actual prefix mass at each threshold. After switching the order of integration, the new cost couples to the previous tangent slack **pointwise**, allowing joint optimization in one variable.

## Numerical budget

Use the notation and signed orientation of [the prefix-mean argument](paley-prefix-mean.md), with
$$
 a=0.6567,\quad k=4(a-1/2)(1-a),\quad
 w(t)=4t-2-k,\quad
 q_0(t)=\begin{cases}\min(1,1/(2t)) & t\le a,\\
             1/2+k/(2w(t)) & t>a.
           \end{cases}
$$
Assume $T\ge R+2e$, $R=0.614056$, and write $\delta=0.614092431-R$. Put $L=Q'+1/4$, so $L\ge R+1/4>0.864$. Retaining the square on the entire interval $[a,L]$ in the joint trace calculation gives
$$
 0.14(0.75-Q')+2\int_0^1G(u)\,du+
 0.05\int_{1/2}^{a} K'(t)D(t)\,dt+
 \int_a^L w(t)(q(t)-q_0(t))^2\,dt <\delta.                          \tag{1}
$$
Indeed the only change in the constants of that calculation is using the present $R$ for the absorption and terminal charges. The certificate verifies the same comparisons. The old constant $C<0.614092431$ depends only on $a$ and $\lambda=1/2$. The terminal charge uses $[L,1]$, disjoint up to a point from the retained square.

We have $Q'\ge0.7497$ and $1-L\le0.0003$. The squared norm of $q_0$ on $[a,1]$ is
$$
 \frac{1-a}4+\frac k8\log\frac{w(1)}{w(a)}
        +\frac{k^2}{16}\left(\frac1{w(a)}-\frac1{w(1)}\right)<0.133.
$$
Since $w(a)>0.41$, (1) gives $\int_a^1 q^2\le(0.365+0.010)^2+0.0003<0.141$. Consequently $\int_0^a q\ge\int_0^a q^2>0.608+e$, whereas $\int_0^1 q\le\sqrt{0.75+e}\le0.867+e$.

## A lower bound on the energy deficit

Fix $b=0.60$, $c=0.67$, $v=0.82$, $f=0.864$, $\theta=0.35$. Take $u\in[b,c]$, $z=z(u)=|S_u|/m$ in the chosen orientation (use its actual row count if transposed). When $a\le z\le f$, coordinate optimality as in the prefix-mean proof gives
$$
 W_z\ge-z+2\int_0^z q-\int_0^1 q
       \ge -a+2\cdot0.608-0.867 > -0.325,
$$
since $q\ge b$ up to $z$. Use $\phi(x)=\sqrt{x}$ on $[1/4,1]$ and the linear extension of slope $s=2/\theta$ below $1/4$. Then $\phi(x^2)\le x$ on $[-0.325,1]$, by factoring on $[-0.325,1/2]$. The total downward change of its derivative up to one is exactly $s-1/2$. Thus the positive-part comparison of the same proof gives
$$
        \int_0^z q\ge \frac12(1+\log(2z))-sG(u)+e/2                 \tag{2}
$$
because the energy cap here is $F(z)+e$, and the positive-part losses are at most $(s-1/2)e$.

Let $\Gamma$ be absolutely continuous, supported in $[a,f]$, with
$$
                  \Gamma(z)\le\tfrac12(1+\log(2z))-\int_0^z q_0
                  \qquad(a\le z\le f).
$$
Write $g=\Gamma'$ and $Y=q-q_0$. On the first part of a prefix,
$\int_0^a Y\le e/2+\int_{1/2}^a D$ by the same square-root tangent. Equation (2) gives
$$
 2G(u)\ge\theta\left(\Gamma(z)-\int_{1/2}^a D
              -\int_a^f \mathbf1_{t\le z}Y(t)_+\,dt\right).
$$
This inequality also holds outside the specified prefix interval because the right side is then nonpositive. Integrate over $u\in[b,c]$. For almost every $t$ the measure of these $u$ satisfying $t\le z(u)$ is $P(q(t))$, where $P(x)=\min(c-b,(x-b)_+)$. Use $\Gamma(z)=\int_0^z g$ and $0.05K'(a)\ge\theta(c-b)$ to absorb the deficit term into (1). We obtain
$$
 \int_a^f\left[w(t)Y(t)^2+
      \theta(g(t)-Y(t)_+)P(q_0(t)+Y(t))\right]dt<\delta.             \tag{3}
$$

## Rational lower certificate

On the grid of width $1/10000$ from $a$ to $v$, set $g$ on each cell $[x,y]$ to the positive part of $1/(2y)-q_0(x)$ rounded down to a multiple of $10^{-15}$. This lies below $1/(2t)-q_0(t)$ throughout since that derivative is nonnegative up to $v<1.5-a$. Start with $\Gamma(a)=0$. From $v$ to $f$ take the constant slope $-\Gamma(v)/(f-v)$ returning to zero. Its magnitude exceeds $q_0(v)-1/(2f)$, so $\Gamma$ stays a minorant there as well.

For every grid cell replace $w(t)$ by $w(x)$ and minimize over $q_0(t)\in[q_0(y),q_0(x)]$ and $Y\in[-1,1]$. At fixed $Y$ one endpoint suffices by monotonicity of $P$. At each endpoint $q_*$ split $[-1,1]$ at $0,b-q_*,c-q_*$. On each resulting interval the function is a quadratic with leading coefficient at least $w(a)-\theta>0$. Use its vertex clamped to the interval. Rounding each resulting cell minimum down to a multiple of $10^{-15}$ and multiplying the sum by the cell width gives
$$
                  \frac{184529037130861}{5000000000000000000}
                           >0.000036431=\delta .
$$
This contradicts (3).
