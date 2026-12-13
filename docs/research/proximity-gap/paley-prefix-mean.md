# A prefix mean deficit in the fourth trace

Let $T$ and $e$ be the normalized fourth trace and the finite error of the [joint trace argument](paley-joint-trace.md), with $\lambda=1/2$, sizes $m,n\ge4$ and arbitrary sets in an odd prime field. Then
$$
                T\le0.614091+2e,\qquad
 e=\left(\frac{p-1}{2mn}-\frac12\right)_++\frac1{2\min(m,n)}+\frac1{\min(m,n)^2}.
$$
In particular $\limsup T\le0.614091$ when $\liminf mn/p\ge1$ and both sizes diverge. This improves the previous limiting bound $0.614092431$ by a small amount. The finite error term stays unchanged. Here $T$ is precisely $L$ for $r=2$ in the [two-sample calculation](paley-cubic-cross-gram.md). The result bounds the remaining singular value at this scale, without a power saving.

The new ingredient is to use the **signed mean** of a response to a prefix, in addition to its squared norm. The putative maximizing profile has a prefix mean too low for the energy assigned to it. The argument below is written. The [rational checks](../../../scripts/probes/probe_paley_prefix_mean.py) only certify the numerical comparisons.

## Keeping two losses in the joint trace estimate

Assume $T\ge R+2e$, $R=0.614091$, and put $\delta=0.0000015$. Use the orientation, sign switches, decreasing nonnegative row means $q$, energies $Q\ge Q'$, prefix deficit $D$, and notation $F,H_\lambda$ of [the joint trace proof](paley-joint-trace.md#signed-prefixes). In particular
$$
 Q=\int_0^1 q^2-e,\quad Q'\ge T-e,\quad
 D(z)=e+\int_0^z (p_0-q^2)\ge0,\qquad p_0(t)=\min(1,1/(4t^2)).
$$
Use $a=0.6567$, $K(t)=4(t-1/2)(1-t)$ and $k=K(a)$. The reference profile is
$$
 q_0(t)=
 \begin{cases}
 \sqrt{p_0(t)}&t\le a,\\
 (4t-2)/(2(4t-2-k))&t>a .
 \end{cases}
$$
For the threshold set $S_u=\{i:q_i\ge u\}$ of mass $z=z(u)$ put $W_z=M^*\mathbf1_{S_u}$ in the switched coordinates with uniform probability weights, and
$$
                    G(u)=e+\min(F(z),Q')-\|W_z\|_2^2\ge0.
$$
Keeping the discarded nonnegative terms in [inequality (5)](paley-joint-trace.md#a-common-tangent-and-the-prefix-deficit) gives
$$
 \begin{aligned}
  0.14(0.75-Q')+2\int_0^1 G(u)\,du
     &+0.05\int_{1/2}^a K'(t)D(t)\,dt\\
     &+\int_a^{0.84}(4t-2-k)(q-q_0)^2\,dt <\delta.                  \tag{1}
 \end{aligned}
$$
Indeed $2\int G$ is exactly the unused prefix cap in the chord step. On $[a,0.84]$ the square is the tangent slack in (4) there, disjoint from the terminal interval starting at $L=Q'+1/4\ge0.864091$. With the new $R$, $J-k>0.14$. The constant $C$ of (5) still satisfies $C<0.614092431<R+\delta$ since it depends only on $a,\lambda$. With $H=(1-R)/2$ and $\eta=(a-1/2)/H$, the coefficient of $D_0^2$ in the lower bound for $\int K'D$ is $2\eta-4\eta^2 H-4\eta^3 H/3>0.977$. Only $95\%$ of this is needed to absorb $A$ since $\sqrt{2R-1}>0.477$ and $2/(1.477)^2<0.917$. Finally $T-2e\ge R$. These give (1).

## A low signed mean

For every $0.61\le u\le0.62$, (1) forces $0.73\le z(u)\le0.84$. Otherwise either $q\le0.62$ throughout $[0.73,0.745]$ or $q\ge0.61$ throughout $[0.825,0.84]$. In the first interval $q_0>0.64$ and the weight is above $0.7$. In the second $q_0<0.60$ and the weight is above $1.08$. Either square cost exceeds $\delta$.

On the first part of a prefix the tangent to the square root gives
$$
 \int_0^a(q-q_0)\le -\int_0^a \frac{D'}{2q_0}
 = e/2-aD(a)+\int_{1/2}^a D
 \le e/2+28\delta
$$
using $K'(a)>0.74$. On $[a,z]$, Cauchy gives an upper bound $\sqrt{(0.84-a)\delta/0.41}$ by (1). The sum is less than $e/2+0.00087$. Meanwhile
$$
 \frac12(1+\log(2z))-\int_0^z q_0
 =\frac12\log(z/a)-\frac{z-a}2-\frac k8\log\frac{4z-2-k}{4a-2-k}
 >0.00179 .
$$
Indeed the right side increases on this interval since $K(z)>k$, and the numerical check is at $z=0.73$. Therefore
$$
             \mathbb E W_z=\int_0^z q
               <\frac12(1+\log(2z))+e/2-0.00092.                        \tag{2}
$$

## How the opposite orientation pays for this mean

The maximizing column signs become $\mathbf1$ after switching. Flipping one coordinate cannot increase their squared response, so $M^*q\ge0$ pointwise by expansion of the square. Since $q$ decreases and $\int q\ge Q\ge Q'>0.749$, this implies
$$
 W_z\ge-\|\mathbf1_{S_u}-q\|_1
     =-z+2\int_0^z q-\int_0^1 q
     \ge-z+(2z-1)\cdot0.749\ge-0.4
$$
for the indicated prefixes. Define the concave increasing function $\phi(x)=\sqrt{x}$ for $x\ge1/4$, continued below $1/4$ by $\phi(x)=1/2+10(x-1/4)$. Then $\phi(w^2)\le w$ throughout $[-0.4,1]$.

The signed target-subset estimate (1) of the joint trace proof says the decreasing rearrangement of $W_z^2$ has every prefix integral bounded by that of $b(t)=\min(z^2,1/(4t^2))$ plus $e$. Indeed $\int_0^y b=H_{1/2}(z,y)$ and concavity gives the bound between grid points. Thus for every height $s$,
$$
           \mathbb E(W_z^2-s)_+\le\int_0^1(b-s)_+ +e,
$$
by taking the supremum over prefixes. Write $\phi(x)=\phi(0)+10x-\int(x-s)_+\,d\nu(s)$ on $[0,1]$, where $\nu$ is the nonnegative downward change of derivative and has mass $10-1/2$ since the left derivative at one is $1/2$. Since $F(z)=\int b\le Q'$ here,
$$
 \mathbb E W_z\ge\mathbb E\phi(W_z^2)\ge \int\phi(b)+e/2-10G(u)
                   =\frac12(1+\log(2z))+e/2-10G(u).
$$
Here the linear term gains $10e$ while the positive-part integrals cost at most $(10-1/2)e$. This retains precisely the $e/2$ needed in (2). In the last step $b\ge1/4$ throughout. Comparing with (2) gives $G(u)>0.000092$ on an interval of length $0.01$. This costs more than $\delta$ in (1), a contradiction.

## Finite signed-mean comparison in Lean

[PaleyPrefixMean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPrefixMean.lean)
proves the discrete inequality used above with slope ten. Sort the
responses $w_i$ by decreasing square. Take $c_i$ to be the root mean
square of $\sqrt b$ on the corresponding cell. Then $c_i\ge1/2$, and
the sum of the $c_i$ dominates the corresponding integral in counting
measure. With prefix excess at most $E$ and total excess at least
$E-G$ for $w_i^2-c_i^2$, the proof gives
$$
             \sum_i w_i\ge\sum_i c_i + E/2 - 10G .
$$
Here $E$ and $G$ scale by the number of cells. The proof uses summation
by parts and a supporting line chosen at each actual response.
Extend finite sequences constantly after the last cell. The
determinant estimate and the integral argument are separate inputs.
[Integrating over thresholds](paley-integrated-mean.md) gives a
stronger written bound using a different slope.
