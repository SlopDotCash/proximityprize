# Filling the reserved fiber with reciprocal pairs

The [deleted-site argument](paley-deleted-center.md) gives $tm+m-1$
agreements on a grid of $h$ power values with $m$ points over each
value. Can the last site agree too? For a specific family the answer
is yes. The extra equation at the pole normally involves a derivative
that varies with the support. Here inversion symmetry determines
that derivative from the same scalar used at all ordinary sites.

Take either [named prime](new-quotient.md#the-two-named-prime-fields),
a subgroup $H$ of order $h=2^{30}$, any $z\in H$ and
$h/16\le t\le15h/16$. Work on a grid with $m$ preimages under
$X\mapsto X^m$ for each value in $H$. The conclusions are conditional
on such a grid existing, with $m=1$ always allowed.

* In dimension $(t-2)m$ a single pair of received rows has at least
  $0.49h^2$ distinct bad scalars at **$(h-t-1)m$ errors**.
  This exceeds $p/2^{128}$ on either field. The improvement of one
  agreement is relative to the preceding pole construction. Other
  families already fail earlier at the named sponsor rates.
* For two such constructions on one field with distinct centers
  $-2z_i^{t_i-1}$, the normalized Paley operator norm is below
  $0.81$ on the scalar laws from uniform paired supports. The gap
  from one on the uniform laws on the two complete bad-scalar sets
  exceeds $2^{-43}$ and $2^{-44}$ on the two fields respectively.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyReciprocalFiber.lean)
checks the polynomial identities, including the folded value at
the pole. The counting, character and operator estimates are written.
The [verifier](../../../scripts/probes/probe_paley_reciprocal_fiber.py)
checks the numerical comparisons by rational arithmetic and the
identities on 25,864 smaller supports.

## A fixed value of the folded polynomial

The involution $x\mapsto z^2/x$ on $H$ has fixed sites $z,-z$.
Choose $\lfloor t/2\rfloor$ of its two-element orbits and include
$-z$ exactly when $t$ is odd. Their union $S$ has size $t$,
avoids $z$, and has product $(-1)^tz^t$. Its monic locator satisfies
$$
              L_S(0)=z^t,\qquad 2zL'_S(z)=t L_S(z).
$$
Indeed each pair $x,y$ with $xy=z^2$ gives the second identity for
its quadratic factor with $t=2$. The factor $X+z$ gives it with
$t=1$. The product rule adds the two degrees.

As in the [list construction](paley-locator-exchange.md#the-coding-interpretation), put
$$
 u(Y)=\frac{Y^t+z^t}{Y},\qquad
 f_S(Y)=\frac{Y^t+z^t-L_S(Y)}Y,\qquad
 a=-f_S(z)=\frac{L_S(z)}z-2z^{t-1}.
$$
Then $f_S$ is a polynomial of degree at most $t-2$ and
$Q_S=(f_S+a)/(Y-z)$ has degree at most $t-3$. The identity
$$
                 Y((Y-z)Q_S-a)=Y^t+z^t-L_S(Y)
$$
gives
$$
                         2zQ_S(z)=(2-t)a .                            \tag{1}
$$
Indeed the right side satisfies the same derivative identity as
$L_S$ by linearity. Differentiate the left side and use $z\ne0$.

At $Y=x^m\ne z$ take $U(x)=u(Y)/(Y-z)$ and $W(x)=1/(Y-z)$.
Over $Y=z$ set $U(x)=0$, $W(x)=(2-t)/(2z)$.
The polynomial $Q_S(X^m)$ has degree at most $(t-3)m$ and agrees
with $U+aW$ on **every** site over $S\cup\{z\}$ by (1).
A common explanation at that many sites would give a polynomial
$q$ of degree below $(t-2)m$ fitting $W$ at at least $tm$ sites
off the pole. Then $(X^m-z)q(X)-1$ has more roots than its degree,
although it cannot vanish identically. This proves badness even
if the common explanation is free to use a different support.
Repeating entries gives the same assertion at every positive width.

## Counting pair labels without an independence assumption on the sites

There are $h/2-1$ eligible pairs on $E=H\setminus\{z,-z\}$.
The contribution of a pair to $L_S(z)$ is
$$
           v(x)=(z-x)(z-z^2/x)=-z(z-x)^2/x.
$$
For a multiplicative character $\theta$ the average of $\theta(v)$
over pairs equals, up to $\theta(-z)$, the average over $E$ of
$\theta^{-1}(x)\theta^2(z-x)$. Thus every pair frequency tested
here occurs in the [deleted-site spectrum](paley-deleted-center.md#character-count-when-the-two-grids-coincide),
with at most two preimages since the second character is $\theta^2$.

Write $N=p-1$, $M=N/h^2$, $\eta=7.8\cdot10^{-7}$. The number of
pair characters whose mean has modulus at least $0.97$ is below
$228M$. At modulus at least $1-\eta$ the bound is $2M/0.996$ by
[the small-spectrum argument](paley-distinct-transfer.md#nearly-constant-characters-on-the-retained-grid)
with the deleted-site cap. The possible extra quadratic character
in the kernel accounts for the factor two.

For uniform selection of the prescribed number of pairs use
[the angular integral](paley-distinct-transfer.md#keeping-the-angular-integral)
directly on the pair population. Also split the population into two
uniform complementary parts of sizes as equal as possible and choose
the prescribed number of pairs split as equally as possible between
them. Before any conditioning this gives the same law of the union.
There is no grid-product conditioning left, since every selection
already has the prescribed product.

For the whole or a part with $n$ available pairs and $r$ drawn, let
$V=r(n-r)/n$. We have $V\eta>24$ for the whole and $V\eta>12$ on
each part. The prefactor at mean modulus at least $0.97$ is at most
$6\sqrt{\pi/(8\cdot0.97)}<4$. On the other characters use
$3\sqrt n\le10^5$ and $0.03V>400$. Let $R$ be the sum of absolute
Fourier coefficients of the conditional product law outside the
$1-\eta$ range, divided by $M$. For the whole population and each
random part respectively,
$$
        R_{\rm whole}<10^{-7},\qquad
        \mathbb E R_{\rm part}<0.0057 ,
$$
using $228\cdot4e^{-24}$ or $228\cdot4e^{-12}$ plus
$10^5 h^2 2^{-400}$. By inversion every whole-law atom is at most
$(2/0.996+10^{-7})/h^2<1/(0.49h^2)$, proving the label count.
The possible factor $2z$ from $-z$ and the affine changes of variables
preserve the atom bounds.

## Averaging the cost of the split

For two independent partitions, let $R_*$ be the sum of the four
part tails $R$. Conditional on the partitions the parts are
independent. If $R_*\le3$, each factor has atom bound $1/s$ with
$$
 s=\left\lfloor\frac{h^2}{2.009+R_*}\right\rfloor
       \ge \frac{h^2}{2.01+R_*}\ge h^2/6.
$$
Use the [independent factor argument](paley-distinct-transfer.md#splitting-and-the-operator-norm)
at the distinct affine centers. We still have $s^2<p$,
$\log s<42$, $15p/s^3<1/2$. For the conditional norm $D_*$ this gives
$$
 \begin{aligned}
 D_*^6&\le1/s+\sqrt{17\cdot1050\,p/s^3},\\
 D_*^2&\le10^{-5}+0.452\sqrt{2.01+R_*}.
 \end{aligned}
$$
Here $(17\cdot1050\,p)^{1/6}<0.452h$. For $R_*>3$ the second
bound holds trivially since its right side exceeds one. Thus the
[mixture estimate](paley-grid-partition.md#an-explicit-sixth-moment)
and concavity give a squared norm at most
$10^{-5}+0.452\sqrt{2.01+4\cdot0.0057}<0.81^2$.
Finally [the change of law](paley-distinct-transfer.md#changing-the-label-law)
with $u=0.49h^2$ gives the claimed gaps on arbitrary uniform supersets,
including both full bad-scalar sets.
