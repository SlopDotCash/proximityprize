# Derivative weights change the entropy threshold

At $n=2^{30}$, $k=2^{29}$ and **549453955 agreements** there
exists a nonzero simultaneous interpolant on every received word,
using any injective grid and any field. One can take the highest
Hasse derivative to be 524200000 and the contact order to be
1790800000000000. This is a dimension statement. Even at this one
agreement above the BLS construction, bounding the number of
solutions remains necessary to prove safety.

The contrast with the [undiscounted obstruction](entropy-jets.md)
comes from a large derivative weight. Index $i$ costs $D-i$ in
the global degree, where $D=k-1$. The cost at the origin is
unchanged. The [simultaneous counting argument](entropy-jets.md#an-upper-bound-by-averaging-the-cap)
allows us to compute the saving by differentiating one product.

## Paying for the last degrees

Keep the notation of that argument. Average over monomials of
degree $t\le v$ with probability proportional to $q^w$, where $w$
is the derivative weight. Independently take $E$ with probability
$(1-q)q^e$ at $e\ge0$ and put $W=w+E$. This is precisely the
measure obtained by summing each monomial over all caps containing
it. The averaged surplus, in units of $n$ per monomial, is at least
$$
 \mathbb E\left[m(R+\delta)-Rt+\frac wn
           -(j-E)_+-(m-t+E-j)_+\right],                       \tag{1}
$$
where $R=D/n$ and $\delta=(A-D)/n$. A positive result gives an
integer cap with a positive dimension surplus. As before one can
discard all nonpositive widths after the comparison.

Write $q=\exp(-1/b)$, $u=\exp(1/b)$, $v=Lb$, $j=pb$, $J=(p+c)b$,
$m=(L-c)b$, taking integral $v,j,J,m$. Here $p$ is a real parameter.
For $d=v-t$ let
$$
 \theta=\frac{1-q^v}{1-q^{v+s}},\qquad
 Z=(u-1)\frac{\theta}{1-\theta}.
$$
The tail $T_i=\Pr(d\ge i)$ satisfies $T_{i+h}\le\theta^hT_i$
by the successive ratios of the Gaussian binomial coefficients.
When $Z<1$,
$$
 \mathbb E u^d-1\le\frac{u-1}{1-Z}\mathbb E d.
$$
Indeed put $S=\sum_{i\ge0}u^iT_{i+1}$. Expanding each $u^i$
as $1+(u-1)\sum_{h<i}u^h$ gives $S\le\mathbb E d+ZS$, and
$(u-1)S=\mathbb E u^d-1$.

At fixed $d$ the two expected local costs in (1) sum to at most
$$
             j+\frac{q^j-1+q^Ju^d}{u-1}.
$$
For $d\le J$ this is equality. For $d>J$ use
$u^{d-J}\ge1+(d-J)(u-1)$ on the linear branch. Consequently if
$e^{-p-c}\le R(1-Z)$, the credit $R\mathbb E d$ covers the whole
increase over the cost at $d=0$. Dividing (1) by $b$, it suffices
that
$$
  \delta(L-c)-p-Rc-\frac{e^{-p}+e^{-p-c}-1}{b(u-1)}
                          +\frac{\mathbb E w}{bn}>0.           \tag{2}
$$

## Lower bound on the saving and an upper cutoff

Applying $q\,d/dq$ to the logarithm of $C_t$ gives
$$
  \frac{\mathbb E(w\mid t)}b
       =\sum_{i=1}^s\left[G(i/b)-G((t+i)/b)\right],\qquad
                 G(x)=\frac{x}{e^x-1}.
$$
This function decreases from one and is at least $1-x$. Since
$\theta^{6b}\le\exp(-6/(Z+1/b))$, if the latter is below $10^{-10}$
then $t/b\ge L-6$ except on a set of probability below $10^{-10}$.
Thus
$$
        \mathbb E w/b\ge s(1-s/b-G(L-6)-10^{-10}).
$$

For $0<\eta<1$, the exponential moment of $W/b$ at $\eta$ is at
most $(1-\eta)^{-s-1}$. Indeed replacing $q$ by $q^{1-\eta}$ in
each $C_t$ decreases the numerator factors, and each reciprocal
denominator grows by at most $1/(1-\eta)$ by concavity of
$1-e^{-x}$. The independent $E$ costs the same additional factor.
Consequently
$$
 \Pr(W>(1+\eta)(s+1)b)\le
 \exp\left(-(s+1)\left[\eta^2-\frac{\eta^2}{2(1-\eta)}\right]\right)
$$
by Markov's inequality and the series for $-\log(1-\eta)$.
The positive part of the integrand of (1) divided by $b$ is at
most $mA/(bn)\le L$ since $w\le Dt$ and $c\ge0$ in the examples.
A margin larger than $L$ times this probability guarantees a
successful integer cap below or at the cutoff.

Use $b=10^{14}$, $p=0.69315$, $\eta=1/2000$, and even the smaller
slack $\delta=3/256$ in (2).

| $s$ | $L$ | $c$ | $W/m$ at most | Margin in (2) above |
|---:|---:|---:|---:|---:|
| 524200000 | 18.05 | 0.142 | 29287000 | 0.000063 |
| 529000000 | 18.53 | 0.238 | 28935000 | 0.000755 |

The [rational verifier](../../../scripts/probes/discounted_jets.py)
uses $Z\le(e^L-1)/(s(1-1/b)(1-s/(2b)))$ by
$u-1\le1/(b-1)$ and $1-e^{-x}\ge x-x^2/2$.
It bounds exponentials using 110 terms beyond the constant and a
geometric majorant on the tail. In both rows the cutoff loses less
than $10^{-20}L$.

    python3 -B scripts/probes/discounted_jets.py

## The leading term with a weight cap

Suppose $D/n\to R_0\in(0,1/2]$, $s\le D$, $s/n\to\sigma>0$,
and $0<\kappa\le1$. In the rational local rank test with finite
widths $(mA-Dt+w)_+$ and supports closed under deleting $Y_0$,
impose $W\le\kappa ms/\log s$. The infimum sufficient slack above
$D/n$ is
$$
             \frac{H(R_0)-\kappa\sigma+o(1)}{\log s}.
$$

For necessity take $\lambda=\lceil s(\log s)^2/(n-2)\rceil$,
$H_*=\lceil\kappa s/\log s\rceil$. The
[thick monomial transfer](entropy-jets.md#transferring-just-the-thick-monomials)
would produce an interpolant at $N=\lambda(n-2)$, $D'=\lambda D$,
$A'=\lambda A+(\lambda-1)H_*$. With $B=A'+1$ and a power of two
$N<Q\le2N$, the same binomial estimate gives
$\log\mu/N\ge H(R_0)-\delta\log s-\kappa\sigma-o(1)$ when
$\delta=O(1/\log s)$. The other inequality in (4) of the companion
proof holds since the ratio is $O(1/\log s)$. This excludes any
smaller leading coefficient. The necessity also holds if the cap
is imposed only on the mean weight of thick monomials.

For sufficiency use only slots through
$r=\lfloor\kappa s(1-3\log\log s/\log s)\rfloor$ and take $b=s^3$,
$v=\lfloor b(\log r-\log\log r)\rfloor$,
$j=\lfloor-b\log(1-R)\rfloor$, $J=\lfloor-b\log R\rfloor$,
$m=v+j-J$, with $R=D/n$. Now $\theta/(1-\theta)=O(b/\log r)$
using $r$ instead of $s$. The expected cost at $t=v$ is $j+O(1)$.
The increase is at most $\mathbb E d=o(b)$, since positive parts
are 1-Lipschitz. Also $\Pr(d>v/2)=o(1)$, so the formula for $G$
gives $\mathbb E w=br(1-o(1))$. Thus (1) divided by $b$ is at
least $\delta m/b-H(R_0)+\kappa\sigma-o(1)$. The cutoff with
$\eta=1/\log s$ loses $o(1)$ since $m/b=O(\log s)$, and
$(1+\eta)(r+1)b\le\kappa ms/\log s$ for large $s$.
Rounding $A$ up costs $o(1/\log s)$ in slack. This proves the
matching upper bound. The same upper bound works with closure
under deleting any factor.

At half rate with $s/n\to1/2$ the leading coefficient for
$\kappa=1$ becomes $\log 2-1/2$. Derivative weight of this size
can change feasibility. The argument supplies no upper bound
on the size of a list on the resulting differential equation.
