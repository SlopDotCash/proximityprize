# Two consecutive character moments against one target

Let $A,B\subseteq\mathbb F_p$ be arbitrary nonempty sets of sizes $m,n$,
possibly overlapping. Let $p$ be an odd prime and $\chi$ its quadratic
character, extended by zero. Allow arbitrary real weights $|w_x|\le1$ on
the first set and put
$$
       \Delta=\frac1{mn}\left|\sum_{x\in A,y\in B}w_x\chi(x-y)\right|.
$$
There is a gain in the leading constant where two complete character
moment estimates give the same power. It comes from using the
**same** subset of $B$ as a test vector for both estimates.

**Consecutive orders.** Fix $k\ge1$ and constants $c,d>0$. Suppose
$$
 \frac1{2(k+1)}<\alpha<\frac1{2k},\qquad
 \theta=k(k+1)\alpha-k/2,\qquad \gamma=1/4-k\alpha/2,\qquad
 m\sim c p^\alpha,\quad n\sim d p^{1-\theta}.
$$
For $Z=p^\gamma\Delta$ we obtain
$$
             d\left(\frac{c^k}{k!}Z^{2k}
                       +\frac{Z^{2k+2}}{2k}\right)\le1+o(1).        \tag{1}
$$
For example at $m\sim p^{1/3}$ and $n\sim p^{5/6}$ this gives
$$
        \Delta\le(\sqrt{\sqrt3-1}+o(1))p^{-1/12}.
$$
The leading constant is below $0.8556$. Using the two squared norms
separately gives constants $1$ and $2^{1/4}$.

**At a fixed ratio to the square root.** If $m\sim\sqrt p/10$
and $n\sim50\sqrt p$, we obtain
$$
                          \limsup\Delta<0.3973 .                      \tag{2}
$$
The [signed determinant inequality](paley-signed-square-root.md#finite-row-estimate)
by itself gives $\sqrt{0.19}+o(1)$ at these sizes.
Neither estimate supplies a new power below the square-root threshold.

These are written results. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyConsecutiveMoments.lean)
checks a finite projection inequality, the recurrence step given its
coefficients, the quartic comparison and numerical implications.
The [exact verifier](../../../scripts/probes/probe_paley_consecutive_moments.py)
tests 15,231 Gram estimates and 1,795 positive rows and checks the
constants. The analytic inputs and limiting arguments are external.

## The finite Gram estimate

It suffices to take $w_x=\pm1$ by convexity. Reverse all signs if
necessary so $f(y)=m^{-1}\sum_{x\in A}w_x\chi(x-y)$ has average
$\Delta$ on $B$. With $P_0=1$, set
$$
       P_j(y)=\binom mj^{-1}\sum_{S\subseteq A,\ |S|=j}
                       \prod_{x\in S} w_x\chi(x-y).
$$
In particular $P_1=f$. Use counting measure on the field. For
$1\le j\le m$ we have
$$
 \|P_j\|_2^2\le U_j=\frac p{\binom mj}+(2j-2)\sqrt p+1,\qquad
 |\langle P_k,P_{k+1}\rangle|\le 2k\sqrt p\quad(k<m).                 \tag{3}
$$
Indeed the identical subsets cost at most $p$ each before averaging.
For two different $j$-subsets with intersection size $l$, remove
the $l$ repeated roots at a cost at most $l$. The $2j-2l$ remaining
linear factors give a complete sum of modulus at most
$(2j-2l-2)\sqrt p+1$. This follows by sending one root to infinity
as in the [sixth moment calculation](paley-distinct-transfer.md#splitting-and-the-operator-norm)
and applying the [Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14).
The degrees $k,k+1$ instead leave $2k+1-2l$ distinct roots, for a
bound $(2k-2l)\sqrt p+l\le2k\sqrt p$. These estimates are unchanged
by the constant signs of the two subsets.

## A common set of large positive responses

Take $k<m$, $0<q\le1$ and $mq^2\ge8k$. Put $e=4k/(mq^2)\le1/2$.
Where $f\ge q$,
$$
              P_j\ge(1-e)^{j-1} f^j,\qquad 1\le j\le k+1.            \tag{4}
$$
To see this, let $z=\mathbf1_A(y)$. The unnormalized elementary
symmetric sums $E_j$ have generating polynomial
$G(T)=\prod_{x\in A}(1+Tw_x\chi(x-y))$. Its logarithmic derivative
gives $(1-T^2)G'=(mf-(m-z)T)G$. Comparing coefficients and dividing
by binomial factors yields
$$
 P_{j+1}=\frac{mf}{m-j}P_j
          -\frac{j(m-z-j+1)}{(m-j)(m-j+1)}P_{j-1}.
$$
The second coefficient in absolute value is at most $2k/m$ for
$j\le k$. Starting with $P_1=f$, if $P_j\ge f P_{j-1}/2>0$,
the subtracted term costs at most $4kP_j/(mf)\le efP_j$.
Thus $P_{j+1}\ge(1-e)fP_j$, proving (4).

Set $B'=\{y\in B:f(y)\ge q\}$ and $h=\mathbf1_{B'}/\sqrt n$.
The truncated function $f\mathbf1_{B'}$ has mean at least
$(\Delta-q)_+$ on the **whole** of $B$. Applying Jensen there gives
$$
 \left\langle h,\frac{P_j}{\sqrt{U_j}}\right\rangle
   \ge b_j:=\sqrt{\frac n{U_j}}(1-e)^{j-1}(\Delta-q)_+^j
                 \qquad(j=k,k+1).
$$
The same $h$ appears in both inequalities and $\|h\|_2\le1$.
Expand the nonnegative squared distance between $h$ and
$b_kP_k/\sqrt{U_k}+b_{k+1}P_{k+1}/\sqrt{U_{k+1}}$.
Inserting (3) gives the finite inequality
$$
       b_k^2+b_{k+1}^2
       \le1+\frac{4k\sqrt p}{\sqrt{U_kU_{k+1}}}b_kb_{k+1}.            \tag{5}
$$
Each $b_j$ separately is at most one.

In the range of (1) we have $U_k\sim k!p/m^k\gg\sqrt p$ with
$U_k/\sqrt p\to\infty$, and $U_{k+1}\sim 2k\sqrt p$. Thus the
error term in (5) tends to zero. Choose
$q=p^{-\gamma}/\log p$. Then $mq^2\to\infty$ because
$\alpha-2\gamma=(k+1)\alpha-1/2>0$. The two factors
$n p^{-2j\gamma}/U_j$ tend to $dc^k/k!$ and $d/(2k)$ respectively.
In particular $Z$ is bounded, and (5) gives (1).

## Retaining the energy outside the target

Now suppose $m\sim c\sqrt p$ and $n\sim d\sqrt p$ with fixed $c,d>0$.
By quadratic orthogonality $\|f\|_2^2=p/m-(\sum w_x)^2/m^2$.
Also $f^2=(1-1/m)P_2+(m-z)/m^2$ with the last term of bounded
$L^2$ norm. Using (3) for $P_1,P_2$ and Cauchy–Schwarz on that error,
$$
  \sum_y f(y)^2\sim\sqrt p/c,\qquad
  \sum_y f(y)^3\le(2+o(1))\sqrt p,\qquad
  \sum_y f(y)^4\le(2+o(1))\sqrt p.                                  \tag{6}
$$
For each fixed $0<v<1$ take $x=\lfloor(1-v)m/2\rfloor$
in the [finite row estimate](paley-signed-square-root.md#finite-row-estimate)
on the reflected field variable, with the given signs.
Dropping the degree improvement, and using $m-z-2x\le m-2x$,
gives
$$
 \sum_y\big(f(y)^2-(1-2x/m)^2\big)_+
            \le \frac{4x((p-1)/2+m-2x)}{m^2}.
$$
Changing the threshold to $v^2$ costs $o(\sqrt p)$, since only
$O_v(\sqrt p)$ terms have $|f|\ge v$ by (6). Subtracting from
the second moment gives
$$
            \liminf\frac1{\sqrt p}\sum_y\min(f(y)^2,v^2)\ge v/c .   \tag{7}
$$

Set $t=3/2$, $u=1/10$, $r=(3/23)^2$ and
$$
 Q(y)=y^2((1+ty)^2+r),\qquad
 H(s)=w^2((1-tw)^2+r),\quad w=\min(\sqrt s,u)\quad(s\ge0).
$$
We claim $Q(y)\ge H(y^2)$. The smaller sign is negative and the
only issue is $|y|\ge u$. Put $x=t|y|$ and $a=tu=3/20$.
For $a\le x\le1$ use
$$
 \begin{aligned}
 &(x+a)\left[x^2((1-x)^2+r)-a^2((1-a)^2+r)\right]\\
 &\qquad=(x-a)\left[(x+a-x^2-ax-a^2)^2+r(x+a)^2-a^2x^2\right]\ge0.
 \end{aligned}
$$
Here $ax\le(3/23)(x+a)$ follows from $x\le1$. For $x\ge1$ the
first cost is at least $r>a^2((1-a)^2+r)$.

On $0\le v<u$, $H'(v^2)=1+r-3tv+2t^2v^2$ is positive and
decreasing, and past $u$ the derivative is zero. Hence $H$ is a
nonnegative mixture of $s\mapsto\min(s,v^2)$ for $0<v\le u$.
Explicitly use the measure with density $3t-4t^2v$ on $(0,u)$
and atom $1+r-3tu+2t^2u^2$ at $u$, as is seen by differentiation.
Applying (7) and Fatou to this fixed measure gives
$$
 \liminf\frac1{\sqrt p}\sum_y H(f(y)^2)
 \ge\frac1c\int_0^u(1+r-3tv+2t^2v^2)\,dv
 =\frac{(1+r)u-3tu^2/2+2t^2u^3/3}{c}.                             \tag{8}
$$

On $B$ use $Q(f)\ge Q(f_+)$ and Jensen for the increasing convex
polynomial $Q$ on nonnegative arguments. This costs at least
$nQ(\Delta)$. Outside $B$ retain (8) less at most $nH(u^2)$.
The complete cost by (6) is at most
$((1+r)/c+4t+2t^2+o(1))\sqrt p$. Therefore
$$
 dQ(\Delta)\le
 \frac{1+r}c+4t+2t^2
 -\frac{(1+r)u-3tu^2/2+2t^2u^3/3}c+dH(u^2)+o(1).
$$
At $c=1/10$, $d=50$ the constant on the right is
$8562553/423200<50Q(0.3973)$, proving (2).

For the sparse problem the obstacle is already visible in (3).
The complete cost of order $k+1$ still includes $2k\sqrt p$.
When $n=o(\sqrt p)$ even a unit response on the whole target fits
within that cost. Using two orders together does not remove it.
