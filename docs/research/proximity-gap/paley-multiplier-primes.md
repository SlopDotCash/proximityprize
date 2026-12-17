# A coefficient multiplier tested at auxiliary primes

This gives the formal series obstruction used in the
[moving-center proof](paley-moving-center.md). The parameter of the
multiplier lives in characteristic zero here. An ideal argument at the
end transports the obstruction to the original finite fields at a
fixed, unspecified truncation order.

## Statement

Let $K$ be a field of characteristic zero and $\xi\in K\setminus\mathbb Q$.
Put $\epsilon\in\{0,1\}$, $W=1+\epsilon w$ and let $U$ be the unique
formal solution of
$$
                  WU'=1+\nu U,\qquad U(0)=0 .
$$
For polynomials $A,B$ over $K$ with $A(0)=0,\ A'(0)=B(0)=1$, write
$H=A(U)/w$. Suppose for some $\alpha,\beta\in K$ one has
$$
      f=\frac{W^\alpha}{B(U)},\qquad
      g=W^\beta H^\xi=\mathcal T_\xi f,\qquad
      [w^j]\mathcal T_\xi f=\frac{(3/2)_j}{(\xi+1)_j}[w^j]f.           \tag{1}
$$
Use the formal binomial expansion on units of constant term one.

* For $\epsilon=0$ one must have $\nu=0,\ A(T)=T,\ B(T)=1$.
* For $\epsilon=1$ one must have $\nu=1/k$ for an integer $k$ with
  $1\le|k|\le\deg A$.

The reason to look at other primes is that the original exponent $m$
lies in its prime field. At suitable auxiliary primes the parameter
$\xi$ is moved by Frobenius. We can then distinguish the logarithmic
derivative multiplied by $\xi$ from an ordinary logarithmic derivative.

## Choosing an auxiliary prime

Take the finitely generated subring of $K$ containing all parameters
and coefficients. We may enlarge it by finitely many elements and
inverses of nonzero elements. For arbitrarily large primes $q$ there
is a specialization to $\overline{\mathbb F}_q$ with
$\bar\xi^q\ne\bar\xi$.

Indeed, if $\xi$ is transcendental include it in a transcendence basis
of the fraction field. All generators are integral over the polynomial
ring in the basis over $\mathbb Z$ after inverting a single nonzero
polynomial. This follows by clearing the finitely many denominators of
monic equations. Specialize $\xi$ outside $\mathbb F_q$, avoiding the
finitely many values that annihilate all coefficients of the inverted
polynomial in the other variables. Then choose the remaining values
away from its zeros. The specialization extends to the integral algebra
by [lying over](https://stacks.math.columbia.edu/tag/00GQ), since the
residue field extension can be embedded in the algebraic closure.

If $\xi$ is algebraic, clear a fixed integer denominator to make it
integral. In the normal closure choose a Galois element moving this
algebraic integer. By the [Chebotarev density theorem, Theorem 28.9](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf#page=6)
infinitely many unramified rational primes have this Frobenius conjugacy
class. At each such prime choose a place giving the specified element,
omitting the finitely many primes at which the element and its image
coincide after reduction or the denominator vanishes. The residue of
$\xi$ is then outside the prime field. Use the same integral-extension
argument with a transcendence basis over $\mathbb Q(\xi)$, inverting
a polynomial with algebraic integer coefficients. A fixed nonzero
coefficient can reduce to zero only above primes dividing its norm.

## Recovering ordinary power series over the local ring

Localize the parameter ring at the kernel of this specialization,
writing $\mathcal O$ for the local ring. We take $q$ odd. All derivatives
of $U$ at zero lie in $\mathcal O$, since
$$
 U^{(n)}(0)=\prod_{j=1}^{n-1}(\nu-j\epsilon)\qquad(n\ge1).
$$
The same holds for $W^\alpha$ and for $f$ by the product rule and
recursion for the reciprocal of a unit with constant term one.
Ordinary Taylor coefficients need not be integral at this stage.

However
$$
            \frac{(3/2)_n}{n!}=\frac{(2n+1)\binom{2n}n}{4^n}
$$
belongs to $\mathcal O$ and every factor of $(\xi+1)_n$ is a unit there.
Thus $[w^n]g$ is integral for **all** $n$, by multiplying the displayed
quantity by $f^{(n)}(0)/(\xi+1)_n$.

Put $Z(T)=A(T)/((1+\nu T)A'(T))$. Logarithmic differentiation of (1)
gives
$$
 Z(U)=\left(\frac{Wg'/g-\epsilon\beta}{\xi}+\frac Ww\right)^{-1}
           \in w+w^2\mathcal O[[w]] .
$$
Since $Z(T)=T+O(T^2)$ over $\mathcal O$, its inverse under composition
is defined over the same ring by recursion without division. Hence
$U\in w\mathcal O[[w]]$ and $H\in1+w\mathcal O[[w]]$. This justifies
reduction of both logarithmic derivatives below.

## The Frobenius test

In characteristic $q$ a formal unit $L$ satisfies
$$
       \partial^{q-1}(L'/L)+(L'/L)^q=0,\qquad \partial=d/dw .
$$
For polynomials, factor into linear terms over the algebraic closure
and differentiate $1/(w-a)$, using $(q-1)!=-1$ in the field.
For series, truncate the input far enough for any prescribed coefficient.

Reduce $g'/g=\epsilon\beta/W+\xi H'/H$ and apply this identity to
$g,H,W$. Subtraction leaves
$$
      (\bar\xi^q-\bar\xi)(H'/H)^q
         +\epsilon(\bar\beta^q-\bar\beta)W^{-q}=0
$$
in the residue field. The [Lean lemma](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneDefect.lean)
`frobenius_test` checks the scalar deduction with $u=g'/g$, $v=H'/H$,
the reciprocal of $W$ and the constant coefficient of $v$.
Thus $WH'/H$ reduces to a constant, zero when
$\epsilon=0$. The same is true in characteristic zero. Otherwise
adjoin the inverse of a nonzero offending coefficient to the original
parameter ring and repeat the construction. Its image cannot be zero.

For $\epsilon=0$ we get $H=1$. Differentiating $A(U)=w$ and using
injectivity of substitution by $U=w+O(w^2)$ gives
$(1+\nu T)A'(T)=1$. Thus $\nu=0,\ A(T)=T$. All multiplier coefficients
are nonzero, so $g=1$ forces $f=1$ and $B(T)=1$.

For $\epsilon=1$ write $WH'/H=r$, giving
$A(U)=wW^r=W^{r+1}-W^r$. Let $\mathcal L=(1+\nu T)d/dT$. Since
$W\,d/dw$ on polynomials in $U$ acts by $\mathcal L$,
$$
                    (\mathcal L-r-1)(\mathcal L-r)A=0 .
$$
When $\nu=0$, differentiation on polynomials of bounded degree is
nilpotent. Either both factors are invertible or the kernel of their
product consists only of constants. Both possibilities contradict
$A'(0)=1$. For $\nu\ne0$, the basis $(1+\nu T)^i$ diagonalizes
$\mathcal L$ with eigenvalues $i\nu$. Both eigenvalues $r$ and $r+1$
must occur in $A$, since each basis vector has constant term one
and $A(0)=0$. Their difference gives $(i-j)\nu=1$ for two indices
between zero and $\deg A$. This proves the assertion.

## Determining both powers

For $\epsilon=1$ one can identify the output exponent as well.
The diagonalization just used gives
$$
 A(U)=W^{i\nu}-W^{j\nu},\qquad (i-j)\nu=1,\qquad r=j\nu
$$
for $0\le i,j\le\deg A$. Indeed $A(U)=W^{r+1}-W^r$ and the two
eigenvalues are distinct. Set
$$
 V=1+\nu U,\quad k=i-j,\quad D(V)=B((V-1)/\nu),\quad
 \rho=\beta+j\nu\xi .
$$
Then $W=V^k$, $f=V^{k\alpha}/D(V)$ and $g=W^\rho$.

Write $h=3/2$. Comparing successive coefficients in (1) gives
$(n+1)(n+h)f_{n+1}=(\rho-n)(\xi+1+n)f_n$ for $f_n=[w^n]f$.
Equivalently
$$
 w(1+w)f''+(h+(\xi+2-\rho)w)f'-\rho(\xi+1)f=0 .                      \tag{2}
$$
Divide by $f$. This is a rational identity in $V$ since
$$
  f'/f=\frac{1}{kV^{k-1}}\left(\frac{k\alpha}{V}-\frac{D'(V)}{D(V)}\right),
  \qquad f''/f=(f'/f)'+(f'/f)^2 .
$$
Expansion at $V=1$ is injective on rational functions. At any nonzero
root $v$ of $D$ of multiplicity $a>0$, $w-w_0=V^k-v^k$ is a local
parameter, where $w_0=v^k-1$. The leading terms of the two quotients
are $-a/(w-w_0)$ and $a(a+1)/(w-w_0)^2$. For $w_0\ne0$ the double
pole in (2) cannot cancel. For $w_0=0$ the simple pole has coefficient
$a(a+1-h)\ne0$. Thus $D(V)=V^b$ since $D(1)=1$.

Consequently $f=W^\delta$ for $\delta=\alpha-b\nu$. Either $\delta=0$
and $\rho=0$, or the first two comparisons give
$$
       h\delta=(\xi+1)\rho,\qquad
       (h+1)(\delta-1)=(\xi+2)(\rho-1).
$$
They imply $(\xi+1-h)(\rho+h)=0$. The first factor is nonzero.
This step is the Lean lemma `output_power`. The two possibilities are
exactly $(f,g)=(1,1)$ or $(W^{-\xi-1},W^{-3/2})$, both of which
satisfy (1) by binomial expansion. In particular
$$
            \beta+\frac{j\xi}{i-j}\in\{0,-3/2\}.                    \tag{3}
$$

## Why finitely many coefficients suffice

Fix bounds $d_A,d_B$ for the degrees. Form the polynomial ring over
$\mathbb Q$ on all free coefficients and parameters, normalizing the
three specified coefficients of $A,B$. The equations
$$
 F_j=(\xi+1)_j[w^j]\,(W^\beta H^\xi)
                 -(3/2)_j[w^j]\,(W^\alpha/B(U))=0
$$
are polynomial because the series recursion only divides by fixed
integers. To express a violation when $\epsilon=1$ put
$L=\prod_{k=1}^{d_A}(1-k^2\nu^2)$. To transfer (3) use instead
$$
 L=\prod_{\substack{0\le i,j\le d_A\\i\ne j}}
 \big((i-j)\beta+j\xi\big)\big(2(i-j)\beta+2j\xi+3(i-j)\big).
$$
For $\epsilon=0$ use in turn
$L=\nu$, a coefficient of $A$ above degree one, or a nonconstant
coefficient of $B$.

Adjoin a variable $z$ and localize at the multiplicative set generated
by nonzero rational linear polynomials in $\xi$. The ideal generated
by $zL-1$ and all $F_j$ is the unit ideal. Otherwise a maximal ideal
above it would produce a characteristic-zero field with $\xi$ outside
$\mathbb Q$ violating the assertion just proved. Clearing denominators
in a finite expression for one gives a polynomial identity with
integer coefficients, after clearing the fixed rational denominators
of its finitely many $F_j$. Its left side is a nonzero integer times
a product of fixed nonzero linear integer polynomials in $\xi$, and
the right side belongs to the ideal generated by those equations and
$zL-1$.

Consequently at the original prime $p$ with $\xi=m\asymp\sqrt p$,
the same violation is impossible for large $p$ as soon as (1) holds
through a sufficiently large fixed order. All fixed integer denominators
are then units and each linear factor is nonzero modulo $p$ by size.
This is an existence proof for the order. No numerical truncation
cutoff is claimed.
