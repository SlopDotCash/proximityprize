# Coupling the two signed response energies

Let $M=(\chi(i-j))_{i\in A,j\in B}$ for arbitrary sets in odd prime
fields, allowing overlap. Put $m=|A|$, $n=|B|$ and suppose both tend to
infinity. At $\liminf mn/p\ge1$ we obtain the written bound
$$
       \limsup T\le 0.614092431,\qquad
       T=\frac{\operatorname{tr}((MM^\top)^2)}{m^2n^2}.
$$
At graph primes this gives at most $0.71056932325+o(1)$ singular ternary
four-site minors on a principal set of size $(1+o(1))\sqrt p$ by the
[four-site formula](paley-four-site-rank.md).

For each row of the table there is also a **finite bound**. Write
$d=(p-1)/2$, $b=\min(m,n)>0$. Then
$
  T\le R+2e,\qquad
  e=\left(\frac d{mn}-\lambda\right)_+ +\frac1{2b}+\frac1{b^2}.
$
In particular $mn\ge p$ gives $T\le0.614092431+1/b+2/b^2$.
The table improves all nine thresholds of the [weighted trace argument](paley-weighted-trace.md)
and adds four more.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyJointTrace.lean)
proves the scalar chord, tangent, tail and final comparison lemmas.
The [rational certificates](../../../scripts/probes/probe_paley_joint_trace.py)
check the parameters and enclose the integrals. The determinant input
and integration of the decreasing step functions are written arguments.

| $\lambda$ | Required $\liminf mn/p\ge1/(2\lambda)$ | Cutoff $a$ | Upper bound $R$ on $\limsup T$ |
|---:|---:|---:|---:|
| 0.5 | 1 | 0.656700 | 0.614092431 |
| 0.5095 | $1000/1019$ | 0.662242 | 0.625708439 |
| 0.525 | $20/21$ | 0.671443 | 0.644635147 |
| 0.55 | $10/11$ | 0.686665 | 0.674966565 |
| 0.6 | $5/6$ | 0.718240 | 0.734125299 |
| 0.65 | $10/13$ | 0.750975 | 0.790015660 |
| 0.7 | $5/7$ | 0.784600 | 0.841332507 |
| 0.75 | $2/3$ | 0.819000 | 0.886962299 |
| 0.8 | $5/8$ | 0.854060 | 0.925943294 |
| 0.85 | $10/17$ | 0.889735 | 0.957436243 |
| 0.9 | $5/9$ | 0.925970 | 0.980702220 |
| 0.95 | $10/19$ | 0.962740 | 0.995085484 |
| 0.99 | $50/99$ | 0.992488 | 0.999800671 |

## Why use both orientations?

A single row has the signs of a possible input to the matrix. Applying
the matrix to all such inputs and averaging their squared responses
gives $T$. Choose a sign vector maximizing the squared response and
order the rows by how closely they agree with it. The interval of
possible inner products between two rows gives a linear upper bound
on the square of each inner product. Its slope is twice the smaller
of the two agreements, measured as signed means. Summing the linear
terms requires only prefix sums of rows.

A prefix sum is itself a response in the **opposite orientation**.
It cannot exceed the largest full sign response there. This observation
lets the estimate recover the loss incurred if the original maximizing
sign vector fails to saturate the determinant bound. The argument also
measures the cost of partially intersecting negative neighborhoods.

## Signed prefixes

The result is immediate from $T\le1$ if $b\le3$, so take $b\ge4$.
Use uniform probability spaces and write $M$ also for the averaging
operator. Retain all zeros. Define the two maxima with the same
subtracted error,
$$
 Q=\max_{W\in\{\pm1\}^n}\|MW\|_2^2-e,\qquad
 Q'=\max_{V\in\{\pm1\}^m}\|M^*V\|_2^2-e .
$$
Transpose if necessary to have $Q\ge Q'$. By convexity the unsubtracted
maxima bound all inputs in the respective unit cubes. The mean squared
response on the actual rows in the first orientation and on the actual
columns in the second is $T$. Thus $T\le Q'+e$.

For either orientation let $r,s$ be the source and target dimensions.
Take a signed indicator $f$ supported on $j$ sources, $z=j/r$, and any
target subset $E$ of mass $y>0$. Then
$$
  \int_E |Mf|^2\le H_\lambda(z,y)+e,\qquad
  H_\lambda(z,y)=yz^2-(yz-\lambda)_+^2/y .                         \tag{1}
$$
Counting suffices for $yz\le\lambda$. For $r\le d+1$ the
[finite signed estimate](paley-signed-square-root.md#finite-row-estimate)
with width $x$, $1\le2x<j$, bounds the left side by
$$
  y(z-X)^2+2\lambda_* X+2X(z-X)/s,\qquad
  X=2x/r,\qquad \lambda_*=\max(\lambda,d/(rs)).
$$
We dropped the minority correction and used $j-2x\ge1$ at a possible
zero site. This also holds for $x=0$ by counting. Round
$r(z-\lambda_*/y)_+/2$ to the nearest integer. Positive choices have
$2x<j$ since $r\lambda_*/y\ge2$. The first two terms have continuous
minimum $H_{\lambda_*}(z,y)$ with rounding cost at most $1/r^2$.
The last term is at most $1/(2s)$. The derivative in the parameter of
$H$ is $2(z-\lambda_*/y)_+\le1$ throughout the comparison. This gives
(1). If $r>d+1$, complete quadratic character orthogonality bounds the
left side by $pj/(sr^2)<2z/s\le z/2$ on the nontrivial branch. Here
$H_\lambda(z,y)=2\lambda z-\lambda^2/y\ge z/2$.

For full targets put $F(z)=z^2-(z-\lambda)_+^2$ and
$F_1=2\lambda-\lambda^2$. Switch columns by a maximizing $W$, then
switch and sort rows to have decreasing nonnegative means $q(t)$,
a step function on $[0,1]$. Signed estimates are invariant under these
operations. Applying (1) to full inputs and to prefixes of targets gives
$$
 Q'\le Q=\int_0^1 q^2-e\le F_1,\qquad
 D(t):=e+\int_0^t(p_0-q^2)\ge0,\qquad
 p_0(t)=\min(1,\lambda^2/t^2).                                    \tag{2}
$$
Here $p_0(0)=1$. Its prefix integral equals $H_\lambda(1,t)$ for
$t>0$. This function is concave, so the bound at grid points implies
the bound everywhere by linear interpolation. Also $D(1)=F_1-Q$.
In the rest of the proof assume $T\ge R+2e$, so $Q'\ge R$.

## A chord with an overlap term

At finite size let $g_{ij}$ be the mean product of rows $i,j$, with
means $x,y$. Define $d_i$ as the mean of $(1-M_{ib})/2$ over columns $b$
and $H_{ij}$ as the mean of the product of these two factors for
rows $i,j$. With no zeros these are negative neighborhood and
intersection masses. We have
$$
 g_{ij}^2+16H_{ij}(\min(d_i,d_j)-H_{ij})
 =2\min(x,y)g_{ij}+(1-x-y)(1-|x-y|).
$$
Indeed $g_{ij}=1-2d_i-2d_j+4H_{ij}$. Denote the mean of the nonnegative
second term on the left by $\Sigma$.

For $S_u=\{i:q_i\ge u\}$ of mass $z(u)$, the mean linear term on the
right is $2\int_0^1\|M^*\mathbf1_{S_u}\|_2^2\,du$. The squared norm
is at most $e+\min(F(z(u)),Q')$. For the second cap, extend the
indicator by independent uniform signs on the complement and apply
Jensen. Put
$$
             L=\frac{Q'+\lambda^2}{2\lambda},\qquad
             L_0=\frac{R+\lambda^2}{2\lambda}.
$$
Our parameters satisfy $\lambda<a<L_0\le L\le1$. Thus the cap
equals $e+F(z)-2\lambda(z-L)_+$. Integrating gives an upper bound
on the mean linear term of
$$
      2e+4\int_0^1\min(t,\lambda)q(t)\,dt-4\lambda\int_L^1 q(t)\,dt .
$$
To justify this directly, write the cap minus $e$ as the integral of its
piecewise constant or linear derivative over $[0,z(u)]$ and interchange
the integrals. The constant $e$ contributes $2e$.

For the remaining term use
$\mathbb E|x^j-y^j|=2\int_0^1(1-2t)q(t)^jdt$ for $j=1,2$ by sorting.
Consequently
$$
 T-2e+\Sigma+4\lambda\int_L^1q
 \le 1+\int_0^1\left(2(1-2t)q^2-4(1-t-\min(t,\lambda))q\right)dt.   \tag{3}
$$

## A common tangent and the prefix deficit

Up to $\lambda$ the integrand in (3) is
$2(1-2t)((1-q)^2-1)$. Its integral is at most
$-2\lambda+2\lambda^2+A$, where
$$
       A=2\int_0^{1/2}(1-2t)(1-q(t))^2dt .
$$
For $t>\lambda$ write
$$
 w=4t-2,\quad c=\frac{2(t+\lambda-1)}w,\quad
 K(t)=\frac{2(t-\lambda)(1-t)}{\lambda},\quad k=K(a).
$$
The integrand there is $wc^2-w(q-c)^2$. For $0\le s<w$,
$$
  w(q-c)^2\ge s q^2-\frac{swc^2}{w-s} .                           \tag{4}
$$
This follows by completing a square. Use $s=K(t)$ up to $a$, and
$s=k$ thereafter. In the first interval equality holds at $q=\lambda/t$
since $(w-K(t))\lambda=wct$. The slopes increase up to $a$ since
$a<(1+\lambda)/2$. Also $k<w(a)$.

On $t\ge L$ the slack in (4) plus $4\lambda q$ is at least $wc^2$,
since
$$
   (w-k)q^2+(4\lambda-2wc)q+\frac{kwc^2}{w-k}\ge0 .
$$
Here $wc\le2\lambda$. The function $wc^2$ increases on $t>\lambda$
by differentiation. Put
$$
    J=\frac{4(L_0+\lambda-1)^2}{2\lambda(4L_0-2)} .
$$
Thus the total extra saving is at least
$2\lambda J(1-L)=J(F_1-Q')$.

Replacing $q^2$ by $p_0-D'$ in the tangent terms and integrating by
parts gives
$$
 T-2e+\Sigma\le C+A-\int_\lambda^a K'(t)D(t)\,dt
             +k(F_1-Q)-J(F_1-Q'),                                  \tag{5}
$$
where evaluation at $p_0$ gives
$$
 \begin{aligned}
 C={}&1-2\lambda+2\lambda^2\\
 &+\int_\lambda^a
       \left(4\lambda-\frac{4\lambda}{t}+\frac{2\lambda^2}{t^2}\right)dt\\
 &+\int_a^1\left(\frac{4(t+\lambda-1)^2}{4t-2-k}
                          -\frac{k\lambda^2}{t^2}\right)dt .
 \end{aligned}
$$

It remains to absorb $A$. Let $D_0=D(1/2)-e$, $H=(1-R)/2$.
Monotonicity gives $0\le D_0\le(1-Q)/2\le H$ and
$q(t)\ge\sqrt{2R-1}$ on the first half, up to endpoints. Since $1-q$
is increasing, on $0<t<s<1/2$ we have
$(1-q(t))^2\le(1-q(t))(1-q(s))$. Integrating on this triangle yields
$$
 A\le2\left(\int_0^{1/2}(1-q)\right)^2
      \le\frac{2D_0^2}{(1+\sqrt{2R-1})^2}.
$$
Also $D(\lambda)\ge 2\lambda D_0$ since $1-q^2$ is increasing.
For $0\le x\le a-\lambda$,
$$
 D(\lambda+x)\ge 2\lambda D_0-\frac{x^2}{\lambda+x}
                 \ge 2\lambda D_0-\frac{x^2}{\lambda}.
$$
Take $\eta=(a-\lambda)/H$. Integrate this last bound against
$K'(\lambda+x)=2(1-\lambda-2x)/\lambda$ up to $\eta D_0$. Dropping
the positive cubic term in the integrand and using $D_0\le H$ gives
$$
 \int_\lambda^a K'D\ge
 D_0^2\left(4(1-\lambda)\eta-4\eta^2H-
              \frac{2(1-\lambda)\eta^3 H}{3\lambda^2}\right).
$$
For every row of the table the parenthesis exceeds
$2/(1+\sqrt{2R-1})^2$. Hence $A$ is absorbed.

## Checking the constants

With $h=1/2+k/4$, $j=\lambda+h-1$, the last integrand defining
$C$ is $t-h+2j+j^2/(t-h)-k\lambda^2/t^2$. Thus
$$
 \begin{aligned}
 C={}&1-2\lambda+2\lambda^2+4\lambda(a-\lambda)
        -4\lambda\log(a/\lambda)-2\lambda^2(1/a-1/\lambda)\\
    &+((1+a)/2-h+2j)(1-a)+j^2\log((1-h)/(a-h))
        -k\lambda^2(1/a-1).
 \end{aligned}
$$
The probe certifies the rational inequalities above, $k<J$, and
$R-10^{-9}<C<R$. For each logarithm it uses the first $48$ terms of
the series $2\sum_{i\ge0} u^{2i+1}/(2i+1)$ at $u=(x-1)/(x+1)$,
bounding the remainder by $2u^{97}/(97(1-u^2))$. It also checks the
chord and prefix identity on $640$ sign tables without assuming (1).

Finally (5) gives
$$
     T-2e+\Sigma+(J-k)(F_1-Q')+k(Q-Q')\le C<R,
$$
contradicting $T\ge R+2e$. This proves the table. As $mn/p$ decreases
to $1/2$, the signed determinant estimate loses its saving. In the
sparse regime even a constant table passes these separate tests.
The coupling uses the same input and leaves that regime open.
