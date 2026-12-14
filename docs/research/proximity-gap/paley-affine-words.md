# An affine product proof by conditioning on the slope

This is a second proof of the [affine case](paley-direction-mixing.md#directions-sharing-a-fixed-point)
of the two-direction estimate. It identifies the collision
event in a direct Fourier approach. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineWords.lean)
checks the formula for composition and the unique letter
in a collision. The probability and Fourier arguments below
are written.

Write $D_a(x)=ax$. Let $A\subseteq\mathbb F_p^\times$ and
let $B$ consist of translations or of dilations about one.
Suppose $|A|,|B|\ge p^\alpha$ with $0<\alpha<1$. On the
mean-zero functions on $\mathbb F_p$ take the representation
$\pi(g)f(x)=f(g^{-1}x)$ and the average
$$
                     K=\mathbb E_{a\in A,b\in B}\pi(bD_a^{-1}).
$$
We show $\|K\|\ll_\alpha p^{-\sigma}$ for some $\sigma>0$.

## Two products with the same slope

Take $\ell=\lceil2/\alpha\rceil$. A product of $\ell$ independent
factors of $K^*K$ has the underlying affine map
$$
        L=\prod_{i=1}^\ell D_{a_i} b_i^{-1}b_i'D_{c_i}^{-1},
$$
in composition order, outermost first. Here $a_i,c_i$ are
independent uniform on $A$ and $b_i,b_i'$ on $B$.
Write $b_i^{-1}b_i'(x)=d_i x+u_i$. For translations $d_i=1$,
and for dilations about one $d_i=1-u_i$. In either case
$u_i$ has maximum atom at most $1/|B|$ since for fixed $b_i$
the map from $b_i'$ to the translation parameter is injective.

Condition on $\prod_i a_i$ and all the other variables
$c_i,b_i,b_i'$. This fixes the slope $s_L$. Resample just
the $a_i$ independently from their conditional joint law,
giving $L'$ with the same slope. For the translation terms
we have
$$
              \Pr[t_L=t_{L'}]\le(p-1)|A|^{-\ell}+|B|^{-1}.           \tag{1}
$$
This probability averages over the conditioning data too.
Indeed the two $a$-tuples coincide with probability equal to
the number of nonempty product fibers divided by $|A|^\ell$,
by uniformity within each fiber.

Otherwise absorb $c_{i-1}^{-1}$ into $a_i$ for $i>1$, writing
the resulting multipliers as $z_i$. The final $D_{c_\ell}^{-1}$
has no effect on the translation. Put $P_i=\prod_{j\le i}z_j$.
Expanding the two compositions gives
$$
             t_L-t_{L'}=\sum_{i=1}^\ell
                   (P_i-P_i')\left(\prod_{j<i}d_j\right)u_i .
$$
The prefix products determine the tuple, so take the last
$i$ with $P_i\ne P_i'$. All later terms vanish, and earlier
terms are independent of $u_i$. Its coefficient is nonzero.
The two $a$-tuples together are independent of all the
$B$ variables, since their joint law uses only the product
constraint. Thus after fixing all but this letter, at most
one value of $u_i$ works. This proves (1).

## Use an independent inner product of maps

Let $R$ be a fresh copy of the whole random product,
independent of the preceding data. Thus
$(K^*K)^{2\ell}=\mathbb E\pi(LR)$. In the orthonormal
additive Fourier basis, for $g(x)=s_g x+t_g$,
$$
         \widehat{\pi(g)f}(\xi)=e_p(-t_g\xi)\widehat f(s_g\xi).
$$
Average first in the conditional law of the outer
$a$-tuple, keeping $R$ fixed. Apply Jensen outside that
average, use Parseval, and expand the square with $L'$.
The term $s_L t_R$ cancels since the slopes agree.
Changing frequency to $\eta=s_Ls_R\xi$ yields
$$
 \|(K^*K)^{2\ell} f\|_2^2
      \le\sum_{\eta\ne0}|\widehat f(\eta)|^2
           \mathbb E e_p\left(-\eta\frac{t_L-t_{L'}}{s_Ls_R}\right).
$$

On a collision use (1). Otherwise condition on the outer
variables and on all inner variables except the $\ell$
choices of $c_i$ in $R$. The reciprocal $s_R^{-1}$ is a
fixed nonzero factor times their product. The frequency is
nonzero and $|A|^\ell\ge p^2$. Thus
[Bourgain, Theorem A](https://www.math.ias.edu/files/avi/Bourgain_expon2.pdf#page=1)
with parameter $\alpha/2$ saves a power in the inner
expectation. This makes $\|K\|^{8\ell}$ power-small,
as required.

Equal slopes alone do not force equal translations. Conversely,
if both families fix zero, every translation in the calculation
vanishes and the collision probability is one. In that case
the centered indicator of zero is invariant under all the maps,
so the operator norm on mean-zero functions really is one.
