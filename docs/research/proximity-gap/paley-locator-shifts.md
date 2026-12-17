# Full locator and MCA label sets at almost every shift

Let $H\le\mathbb F_p^\times$ have order $h=2^{30}$, with $p$ prime,
$p\ge h^2$. Write $D=H$ or $D=H\setminus\{a\}$ for any one $a\in H$.
For $z\in\mathbb F_p^\times\setminus H$, choose $S$ uniformly among
the subsets of $D$ with $|S|=t$ and $\prod S=C$. Put
$$
 L_S(z)=\prod_{x\in S}(z-x),\qquad h/16\le t\le15h/16,\qquad C\in H.
$$

* **Every shift.** Every atom of $L_S(z)$ has probability at most
  $30/h^2$. There are at least **38,430,716,820,228,233** distinct
  values, improving the [eight-slot estimate](paley-locator-exchange.md#two-explicit-bounds-at-length-230).
* **Almost every shift.** If $p<2^{256}$, more than 98% of the
  permitted shifts satisfy
  $$
   \frac{0.9999}{p-1}<\Pr(L_S(z)=y)<\frac{1.0001}{p-1}
                    \qquad(y\in\mathbb F_p^\times).                   \tag{1}
  $$
  For $p\le2^{160}$ the fraction exceeds 99%. This includes
  [both named primes](new-quotient.md#the-two-named-prime-fields).
  The same good shifts work **simultaneously** for all $D,t,C,y$.

For the full grid the [partition argument](paley-grid-partition.md)
improves the universal count and gives an explicit norm bound at
every pair of shifts with distinct centers and uniform support laws.

Thus (1) gives the full nonzero field as the label set. By the
[locator identity](paley-locator-exchange.md#the-coding-interpretation)
the unpadded MCA pair has exactly $p-1$ bad scalars at $h-t$ errors
when $D=H$. Its affine center is the sole missing scalar.
For a padded lift one can transfer the labels corresponding to
supports avoiding the reserved site. Exhaustiveness after padding
does not follow from the identity.

For two good shifts, even the same shift, put arbitrary nonconstant
affine maps on their locator values. For any mixture of the two
conventions of counting supports or distinct values, the normalized
Paley operator norm is at most
$$
                        \frac{1.0001\sqrt p}{p-1}.
$$
Indeed the full matrix $(\chi(x-y))_{x,y\in\mathbb F_p}$ has row
Gram matrix $pI-\mathbf1\mathbf1^*$ by quadratic orthogonality.
Multiplication on each side by square roots of the corresponding
atom probabilities gives the bound. This allows coincident affine
centers. For distinct values on both sides omit the factor $1.0001$.

The distinction between the two results is important. At an
individual shift we control the **number** of characters nearly
constant on $(x,z-x)$. Averaging over shifts rules out even one
such nontrivial character at most shifts. The latter argument
uses the equal-product constraint twice, once for counting and
once to remove a root from the locator comparison.

These are written proofs. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyLocatorShifts.lean)
checks the root and collision inequalities, the exceptional-count
transfer and the final numerical comparisons. The [probe](../../../scripts/probes/probe_paley_locator_shifts.py)
certifies the rational constants, using lower Taylor bounds for
the exponentials, and checks 57,952 ordered tuple pairs in small
fields. The character, incidence and Fourier arguments are external.

## From individual sites to subsets

On $G=H\times\mathbb F_p^\times$ use characters $\xi=(\psi,\tau)$.
Write $n=|D|$, $v_x=(x,z-x)$,
$$
 m_\xi(D)=n^{-1}\sum_{x\in D}\xi(v_x),\qquad
 F_\xi(D)=\binom nt^{-1}[u^t]\prod_{x\in D}(1+u\xi(v_x)).
$$
The latter is the Fourier coefficient of the joint law of the two
products before prescribing $C$. With $R=t/(n-t)$ the arithmetic
mean of $|1+u\xi(v_x)|^2$ on the sites at any $|u|=R$ is at most
$(1+R)^2-2R(1-|m_\xi(D)|)$. Bound the geometric mean by this
arithmetic mean and use the coefficient estimate on the circle.
Since $\binom nt R^t$ is a largest binomial term,
$$
 |F_\xi(D)|\le(n+1)\exp[-T(1-|m_\xi(D)|)],\qquad
             T=\frac{t(n-t)}{n}\ge62\,914\,559.                       \tag{2}
$$

## Almost every shift

First use $D=H$, abbreviate the one-site coefficient to $m_\xi(z)$
and set $Q=p-1-h$. For an integer $r\ge3$ let
$E_r(z)=\sum_{\xi\ne1}|m_\xi(z)|^{2r}$. Average over the $Q$ allowed
shifts. Then
$$
 \mathbb E_z E_r(z)
 \le (p-1)\left(\frac{r!}{h^{r-1}}+\frac{r-2}{Q}\right)-1.            \tag{3}
$$
In fact, adding the trivial character and expanding by orthogonality
counts ordered tuples $x,y\in H^r$ with
$$
            \prod x_i=\prod y_i,\quad
            \prod(z-x_i)=\prod(z-y_i)
$$
with prefactor $h(p-1)/h^{2r}$. The first equality leaves $h^{2r-1}$
pairs. At most $r!h^r$ pairs have identical multisets. For every
other pair the difference of their monic locators is nonzero of
degree at most $r-1$, with a root already at zero. This proves (3).

Use $\eta=6\cdot10^{-7}$ and the following rational comparisons.

| Field bound | $r$ | Upper bound on $\mathbb E E_r$ | Cutoff $M$ |
|---|---:|---:|---:|
| $p\le2^{160}$ | 7 | 4.005 | 475 |
| $p<2^{256}$ | 11 | 8.00001 | 425 |

If $|m_\xi(z)|>1-\eta$, choose its mean phase $\omega$. The mean
squared distance from $\xi(v_x)$ to $\omega$ is less than $2\eta$.
Raising to an integer power $j$ increases distance by at most
$|j|$, so
$$
                 |m_{\xi^j}(z)|\ge1-j^2\eta.                          \tag{4}
$$
If $\tau$ has order greater than 600, the 600 powers with
$1\le|j|\le300$ are distinct and nontrivial. In the two rows
respectively,
$$
                  E_r(z)\ge2\sum_{j=1}^{300}(1-j^2\eta)^{2r}>M.
$$

For $\tau$ of order $2\le d\le600$, (4) forces $\psi^d=1$, since a
nontrivial pure grid character has zero mean. The case $\tau=1$
therefore requires no exclusion. For every fixed $\tau\ne1,\psi$,
$$
               \mathbb E_z |m_{\psi,\tau}(z)|^2\le p/(hQ).
$$
Extend $\tau$ by zero and sum squares over the entire field. The
diagonal inner sums are $p-1$ and the off-diagonal ones are $-1$
by the fractional-linear change of variable $(z-x)/(z-y)$.
Dropping shifts only decreases the sum. For each $d$ there are at most
$\varphi(d)\gcd(d,h)$ possible pairs, while a single near-unit
coefficient forces all $\varphi(d)$ primitive powers to have
magnitude at least $1-600^2\eta=0.784$. Thus the exceptional
fraction from these orders is at most
$$
        \frac{p}{hQ\,(0.784)^2}\sum_{d=2}^{600}\gcd(d,h)
        =\frac{3139p}{hQ\,(0.784)^2}<0.000005.
$$
Excluding also $E_r(z)\ge M$ by Markov costs at most $4.005/475$
or $8.00001/425$, respectively. The totals are below 1% and 2%.

On the remaining shifts, deletion of one site changes every
one-site mean by at most $2/(h-1)$. At most $475/0.99^{22}$
nontrivial characters had original magnitude at least $0.99$.
By (2) the sum of their absolute subset coefficients is at most
$$
 \frac{475(h+1)}{0.99^{22}}
    \exp[-62\,914\,559(\eta-2/(h-1))]<0.000029 .
$$
All other nontrivial coefficients together contribute less than
$2^{286}(h+1)\exp(-400)<0.000001$ by (2). Inversion gives every
joint atom relative error below $0.00003$ from uniform. Summing
over the locator values bounds the marginal error by the same
fraction. Dividing the two estimates proves (1).

### Grids of arbitrary polynomial size

More generally, fix $0<\beta<1$, $0<a<1/2$ and $A>0$.
For a proper subgroup $H$ with $h\ge p^\beta$, outside a fraction
$h^{-1/2+o(1)}$ of the permitted shifts, (1) holds with relative
error $O(p^{-A})$ simultaneously for $ah\le t\le(1-a)h$, all
prescribed products and all deletions of at most one site.

Indeed $Q\gg p$ for proper subgroups. Fix $r>1+1/\beta$, so
(3) is bounded by a constant. Take $\eta=K\log(p)/h$ for sufficiently
large fixed $K=K(a,A)$ and put $J=\lfloor1/(2\sqrt\eta)\rfloor$.
If the order of $\tau$ exceeds $J$, then the first $J$ positive
powers are distinct and nontrivial. By (4) each has magnitude at
least $3/4$, hence the exceptional fraction is $O_r(1/J)$.
For smaller orders the preceding second-moment argument costs
$$
 \ll h^{-1}\sum_{d\le J}\gcd(d,h)
 \le h^{-1}\sum_{e\mid h} e\lfloor J/e\rfloor
 \le h^{-1}J\,h^{o(1)}
$$
by the divisor bound. Both costs are $h^{-1/2+o(1)}$ or smaller.
After one deletion the remaining gap is at least $\eta/2$ and
$T\gg_a h$. Take $K$ large enough in (2) to sum absolute errors
over at most $p^2$ characters. Invert and condition as before.

## A bound at every shift

Return to $h=2^{30}$ and $p\ge h^2$. Fix any $D,z$ as above. Let
$\mathcal R$ be the $s$ characters satisfying
$|m_\xi(D)|>1-1/700000$. This includes the trivial character.
Set $\omega_\xi=m_\xi(D)/|m_\xi(D)|$. Averaging over $x\in D$,
$$
   \mathbb E_x\frac1s\sum_{\xi\in\mathcal R}
      |\xi(v_x)-\omega_\xi|^2<2/700000.
$$
By Markov there is a set $X$ of more than $0.988h$ of the vectors
$v_x$ on which the inner mean is at most $1/64^2$.

### Growth in the group of pairs

Write $N_j=|X^j|$ for product sets with repetition in $G$.
These sizes are nondecreasing. Also $N_2\ge0.48h^2$, since
$(xy,(z-x)(z-y))$ determines both $xy$ and $x+y$ for $z\ne0$.
We claim
$$
                           N_{13}\ge h^3/28.5.                        \tag{5}
$$
Otherwise write $l=N_j$, $m=N_{j+1}$ for $2\le j<13$.
For each $(a,b)\in X^j$ the products with $X$ lie on the line
$Y=bz-(b/a)U$ in coordinates $(U,Y)$. The lines are distinct because
the intercept determines $b$ and the slope then determines $a$.
Each carries more than $0.988h$ points of $X^{j+1}$. Here
$lm\le h^6\le p^3$, so the small-product case of
[Lewko's Theorem 1, equation (3)](https://arxiv.org/pdf/2609.27023#page=2)
gives
$$
 0.988hl\le3(ml)^{2/3}+m+l\le3.001(ml)^{2/3}.
$$
For the latter inequality use $0.48h^2\le l\le m<h^3/28.5$.
Indeed $m/l^2<(0.00099)^3$ and $l/m^2<(0.00001)^3$.
Cubing gives $N_{j+1}^2\ge h^3N_j/28.1$. Eleven steps now yield
$$
 N_{13}\ge\frac{h^3}{28.1}
   \left(\frac{0.48\cdot28.1}{h}\right)^{1/2048}>h^3/28.5,
$$
which proves (5).

### Bounding the number of near-constant characters

For $g\in X^{13}$ use any factorization into thirteen vectors.
The triangle inequality in normalized Euclidean norm over
$\mathcal R$ bounds the distance from $(\xi(g))_\xi$ to
$(\omega_\xi^{13})_\xi$ by $13/64$, by telescoping the product.
Taking real parts therefore gives
$$
 \left|s^{-1}\sum_{\xi\in\mathcal R}
            \overline{\omega_\xi}^{13}\xi(g)\right|\ge 1-169/8192.
$$
The mean square over $G$ is $1/s$. Thus
$$
              s/|G|\le\frac{28.5}{h^3(1-169/8192)^2}
                       <29.714/h^3 .
$$
Every other coefficient in (2) is smaller than $0.002/h^3$.
Fourier inversion bounds each joint atom by $29.716/h^3$.
For a nontrivial pure grid character the one-site mean has
magnitude at most $1/(h-1)$. The same tail bound summed over
these characters gives every grid product probability above
$0.999/h$. Conditioning proves the $30/h^2$ bound.

At arbitrary sets of shifts the average in (3) no longer gives
a small exceptional fraction. In particular it still permits a
whole prescribed set of polynomial size to be exceptional. The
near-constant characters detect concentration of this particular
family of locator values. They give no test yet that excludes bias
for general Paley rectangles.
