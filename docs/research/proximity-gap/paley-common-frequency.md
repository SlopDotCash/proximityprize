# A common frequency for two progression steps

A small step ratio can be a problem for the
[optimized difference estimate](paley-optimized-steps.md). The same
differences occur many times. Those repetitions are useful in a
different way. They organize the matrix into convolution blocks
with a common frequency. Summing over the residues **before**
estimating each symbol saves enough to treat all step ratios when
the progressions intersect.

This is a written conditional result for the **specified prime**.
The analytic input is nonvanishing of every nonprincipal Dirichlet
$L$-function for $\Re s>1/2$. See the [existing analytic input and
derivation of the growth bound](paley-short-twisted-intervals.md#analytic-input-and-verification-scope).
The [Dedekind zeta paper in the December release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex)
also gives the required open-strip assertion by taking cyclotomic
fields, as in its corollary on finite-order Hecke characters. On
$\Re s=1$ one uses the classical nonvanishing theorem. We have not
kernel-checked the external results here.

## Two consequences

Write $\chi$ for the quadratic character modulo an odd prime $p$,
extended by zero. Use the complex Euclidean operator norm.

* For two arithmetic progressions of lengths $m,n\le p$ and any
  nonzero steps, suppose they have a point in common, the lengths
  are both at least $p^\epsilon$, and
  $mn\min(m,n)\ge p^{1/2+\epsilon}$. Then for some $\delta>0$
  depending only on $\epsilon$,
  $$
        \|(\chi(x-y))_{x\in A,y\in B}\|
                       \ll_\epsilon \sqrt{mn}\,p^{-\delta}.           \tag{1}
  $$
  In particular $m=n=H\ge p^{1/6+\epsilon}$ suffices.
* For positive integers $v,a,b<p$ with $(a,b)=1$, $|c|\le p/2$
  integral, let $X=\max(|c|,vam,vbn)$. For every $\xi>0$,
  $$
   \|(\chi(c+vai-vbj))_{0\le i<m,\ 0\le j<n}\|
                         \ll_\xi p^\xi(vXmn)^{1/4}.                   \tag{2}
  $$
  For instance take $v=1,c=0$, $m=n=H=\lfloor p^{1/10}\rfloor$,
  $a=\lfloor H^{3/4}\rfloor$, $b=a-1$. The relative norm is
  $O_\xi(p^{-1/160+\xi})$. This is below the length threshold in
  (1). The ambient interval of length about $aH$ loses too much
  in the [single-step estimate](paley-short-twisted-intervals.md).

Both bounds allow arbitrary complex weights of unit Euclidean norm
on each side. They are stable under simultaneous projectivity with
homogeneous determinant signs, since it contributes only row, column
and global signs.

## How a repeated difference supplies short steps

First deduce (1) from (2). Decrease $\epsilon$ if needed so that
$0<\epsilon\le1/8$. Denote $|A-B|$ by $s$ and the minimum of
$|A-\lambda B|$ over nonzero $\lambda$ by $s_*$. We have
$s_*\le m+n$ by matching the steps. Both doubling constants are at
most two, so the [optimized two-step theorem](paley-optimized-steps.md)
applies whenever $mns/s_*\ge p^{1/2+\epsilon/4}$. In particular
we may assume $mn<p^{1/2+\epsilon/4}$, hence $2mn<p$ for large $p$.

If every difference has at most $1+p^{\epsilon/2}$ representations,
then $s\ge mn/(1+p^{\epsilon/2})$, whence
$$
          mns/s_*\ge \frac{mn\min(m,n)}{2(1+p^{\epsilon/2})}.
$$
This is sufficient. Otherwise a difference has $d+1$ representations,
$d>p^{\epsilon/2}$. Regard them as points of the $m$ by $n$ index
grid. Displacements lie on one line modulo $p$. The determinant of
any two is divisible by $p$ and smaller than $2mn$ in absolute value,
so they are collinear over the integers. Reverse the indices on one
side if needed so the primitive direction is $(b,a)$ with $a,b>0$.
Neither component vanishes. Consequently
$$
                     db<m,\qquad da<n.
$$
If the two field steps are $\alpha,\beta$, then $\alpha b=\beta a$
since passing to a primitive direction only divides by an integer
less than $p$. Multiply both field progressions by the common scalar
taking their steps to $a,b$. It changes the matrix only by a global
sign. A point of intersection now gives an integer offset
$c=bj_0-ai_0$ with $|c|\le\max(am,bn)$. Taking the least absolute
representative modulo $p$ can only decrease it. Equation (2) with
$v=1$ gives a relative norm $\ll_\xi p^\xi d^{-1/4}$, sufficient
with $\xi=\epsilon/16$. This proves (1).

## The local second moment

For (2) the trivial norm bound $\sqrt{mn}$ suffices when $vX\ge mn$.
In the other case put
$$
 T=vab,\qquad W=2v\max(am,bn),\qquad Y=\max(W,|c|),\qquad
 L=\lceil\min(m/b,n/a)\rceil.
$$
Here $m>b$, $n>a$, $TL\le W$, $2vmn\le WL\le4vmn$, $Y\le WL$
and $L\le p$. All parameters are polynomial in $p$ and $p\nmid T$.

Let $e(u)=\exp(2\pi i u)$. Take a smooth function $w$ supported on
$[-2,2]$ and identically one on $[-1,1]$. Define
$$
 F_z(\theta)=\sum_{k\equiv z\bmod T}
          \chi(k) w((k-c)/W)e(\theta k/T),\qquad
 M(\theta)=\sum_{z\bmod T}|F_z(\theta)|^2 .
$$
The sum over $k$ uses integers of both signs. The function $M$ has
period one. For every interval $I$ of length $1/L$ we claim
$$
                 L\int_I M(\theta)\,d\theta
                           \ll_\xi p^\xi\sqrt{YWL}.                   \tag{3}
$$
Only the displayed size and divisibility conditions on $T,W,Y,L$
will matter for this estimate.

### A localized Mellin transform

For a nonprincipal Dirichlet character $\rho$ of polynomial modulus,
a positive integer $g$ of polynomial size and $\tau=\pm1$, write
$$
 D(\theta)=\sum_{j\ge1}\rho(j)
                   w((\tau gj-c)/W)e(\tau\theta gj/T).
$$
Uniformly for $|\beta|\le 2$ we first prove
$$
 \int_{-1/(2L)}^{1/(2L)} |D(\beta+u)|^2\,du
                  \ll_\xi \frac{p^\xi}{g}\big(Y/L+|\beta|W\big).     \tag{4}
$$
The polynomial size bounds here and below have fixed absolute
exponents. Use duality with a smooth test function $f$ supported
inside the interval, of $L^2$ norm one. Put
$$
 G(x)=\int f(u)e(\tau ugx/T)\,du,\qquad
 U(x)=w((\tau gx-c)/W)e(\tau\beta gx/T)G(x),\quad x>0.
$$
Fourier Plancherel gives $\|G\|_2^2=T/g$ and
$\|G'\|_2^2\ll (g/(TL))^2 T/g$ on the real line. Set
$$
 B=1+Y/W+Y/(TL)+|\beta|W/T,\qquad
 \widehat U(s)=\int_0^\infty U(x)x^{s-1}\,dx.
$$
For $\sigma=1/2+\nu$ with $0<\nu<1/4$, Plancherel on the logarithmic
axis gives
$$
 \int_{\mathbb R}
 \left(1+\frac{|t+2\pi\beta c/T|^2}{B^2}\right)
 |\widehat U(\sigma+it)|^2\,dt \ll p^{O(\nu)}T/g.                    \tag{5}
$$
Indeed $x\ll Y/g$ on the support. Apply $x\,d/dx-2\pi i\beta c/T$
to $x^\sigma U(x)$. The phase derivative now costs only
$O(|\beta|W/T)$ because $|\tau gx-c|\le2W$. Differentiation of the
cutoff costs $O(Y/W)$, and the term with $G'$ costs $O(Y/(TL))$
in norm by the preceding Plancherel bound. The weight $x^{2\nu}$
is at most $p^{O(\nu)}$.

Mellin inversion of $\sum_j \rho(j) U(j)$ on real part two and a
shift to $\sigma$ cross no pole. Repeated differentiation on the
logarithmic axis gives rapid vertical decay, even when the cutoff
meets zero, since the real part is positive. The analytic input gives
$|L(\sigma+it,\rho)|\ll_\nu(\operatorname{mod}(\rho)(2+|t|))^\nu$
as in the [short interval proof](paley-short-twisted-intervals.md#analytic-input-and-verification-scope).
Apply Cauchy–Schwarz with (5). The reciprocal weight integrates
against $|L|^2$ to $O_\nu(Bp^{O(\nu)})$, by changing variables
to $(t+2\pi\beta c/T)/B$. Thus the squared pairing is at most
$O_\nu(p^{O(\nu)}BT/g)$. As $TL\le W\le Y$, one has
$BT\ll Y/L+|\beta|W$. Taking $\nu$ small enough and using density
proves (4).

### Refining all the residue classes together

Approximate the center of $I$ by $A/q+\beta$ with
$1\le q\le Q=\sqrt{WL/Y}$ and $q|\beta|\le1/Q$, by Dirichlet
approximation. We have $1\le Q\le\sqrt L<p$. For
$|u|\le1/(2L)$ split each residue into $q$ classes modulo $Tq$.
The rational phase is constant on each new class, so
$$
 M(A/q+\beta+u)
 \le q\sum_{z\bmod Tq}
  \left|\sum_{k\equiv z\bmod Tq}\chi(k)
       w((k-c)/W)e((\beta+u)k/T)\right|^2 .
$$
Split the signs of $k$ at cost two, discarding zero. For each sign
$\tau$ group by $g=(k,Tq)$ and put $k=\tau gj$, $d=Tq/g$.
The classes for $j$ are the units modulo $d$. Multiplicative Parseval
on those units replaces their sum of squares by
$$
 \frac1{\varphi(d)}\sum_{\psi\bmod d}
 \left|\sum_{j\ge1}\chi(j)\psi(j)
 w((\tau gj-c)/W)e((\beta+u)\tau gj/T)\right|^2.
$$
The omitted factor $\chi(\tau g)$ has absolute value one. By
$p\nmid Tq$ and the Chinese remainder theorem **every** $\chi\psi$
is nonprincipal. Apply (4) to all terms and use
$\sum_{g\mid Tq}1/g\ll\log(2Tq)$, shrinking the auxiliary exponent
to absorb the logarithm. This gives
$$
 L\int_I M\ll_\xi p^\xi(qY+q|\beta|WL)
             \le 2p^\xi\sqrt{YWL},
$$
with the implied constant understood. This proves (3).

## Recovering the operator

Split $i=r+bu$, $j=s+at$, for $0\le r<b$ and $0\le s<a$.
The argument of the character is $c_{rs}+T(u-t)$ with
$c_{rs}=c+var-vbs$. The $ab$ residues $c_{rs}\bmod T$ are
distinct by reducing $a(r-r')-b(s-s')$ modulo $b$ and $a$.

Insert the cutoff $w$, which is one on all required entries. The
Fourier symbol of the block as a convolution on the integers is
$$
 K_{rs}(\theta)=e(-\theta c_{rs}/T)F_{c_{rs}\bmod T}(\theta).
$$
Indeed the coefficient of $e(\theta(u-t))$ gives exactly its
entry. In particular $\sum_{r,s}|K_{rs}(\theta)|^2\le M(\theta)$.
Zero-extend the two vectors of norm one in the bilinear pairing
and apply Fourier transformation in the remaining index of each
block. By Parseval the transformed vectors have $L^2$ norm one.
One of them, $V$, has all components of degree less than $L$.
Cauchy–Schwarz pointwise in the two block indices and then in the
integral bounds the squared pairing by
$$
                       \int_0^1 M(\theta)\|V(\theta)\|^2\,d\theta .
$$
On each of the $L$ intervals of length $1/L$ use a point where
$\|V\|^2$ is at most its interval average and integrate its derivative
to the maximum. Summing gives
$$
 \sum_I\sup_I\|V\|^2\le L\|V\|_2^2+2\|V\|_2\|V'\|_2\ll L
$$
by Parseval again. Thus (3) bounds the squared pairing by
$O_\xi(p^\xi\sqrt{YWL})$. As $Y\le2X$ and $WL\le4vmn$, taking
square roots proves (2).

The argument also works if the retained blocks use each residue at
most $R$ times, at cost $\sqrt R$ on the norm. For example take
$A=\{r+Ti:r\in S,\ 0\le i<H\}$, with $TH<p$ and
$S\subseteq[0,T)$ of size $s$ having distinct nonzero ordered
differences modulo $T$. For the off-diagonal blocks use $L=H$,
$W=Y=2TH$, $c=0$ and $R=1$. The remaining block-diagonal operator
has norm at most $H$. This gives
$$
 \|P_{A,A}\|/|A|\ll_\xi 1/s+p^\xi\sqrt T/(sH^{1/4}).
$$
For any odd prime $\ell$, take $T=4\ell^2$ and
$S=\{2\ell j+(j^2\bmod\ell):0\le j<\ell\}$.
The differences lie strictly between $-T/2$ and $T/2$. Equality
first determines the difference of indices by rounding after division
by $2\ell$, then their sum modulo $\ell$ from the difference of the
squares. Thus $s=\sqrt T/2$ works.

## Polynomial phases at a smaller product of lengths

A related application reaches $mn\ge p^{1/4+\epsilon}$ for
$m,n\ge p^\epsilon$ and intersecting progressions, with the additional
restriction that the weights are $e(F(i)),e(G(j))$ for real
polynomials of fixed degree at most $d$. We claim a bound
$O_{\epsilon,d}(mn\,p^{-\delta})$ for the weighted sum with some
$\delta>0$, uniformly in their coefficients and the two steps.
In particular equal lengths $H\ge p^{1/8+\epsilon}$ suffice.
This uses [Alsetri and Shao, Theorem 1.2](https://arxiv.org/pdf/2509.07765#page=3)
on multiplicative energy.

Reduce $\epsilon$ to at most $1/8$. The optimized estimate covers
$mn\ge p^{1/2+\epsilon/4}$. Otherwise set
$M=\lfloor m p^{-\epsilon/4}\rfloor$,
$N=\lfloor n p^{-\epsilon/4}\rfloor$. If a nonzero index displacement
$(u,v)$ with $|u|\le M, |v|\le N$ gives zero difference of the
field steps, use the primitive direction as in the proof of (1).
Now $|b|\le M$, $|a|\le N$, giving $X\le mn p^{-\epsilon/4}$
after normalization, and (2) suffices.

In the remaining case normalize one step to one and write the
kernel as $\chi(c+i-\lambda j)$ up to a constant sign. Partition
the two intervals into lengths $M,N$ respectively, discarding
remainders at relative cost $O(p^{-\epsilon/4})$. In each full
block the set $Z$ of arguments is a proper rank-two progression of
size $MN\gg p^{1/4+\epsilon/2}$, at most $\sqrt p$.
Put $b_d=d(d+1)/2$, $\tau=\epsilon/(2(b_d+4))$,
$J=\lfloor p^\tau\rfloor$, and
$$
 D_1=\lfloor M p^{-2\tau}\rfloor,\qquad
 D_2=\lfloor N p^{-2\tau}\rfloor,\qquad
 U=\{u-\lambda v:1\le u\le D_1,\ 1\le v\le D_2\}.
$$
Again $|U|=D_1D_2$ and zero is absent. Average the whole summand
under $(i,j)\mapsto(i+ut,j+vt)$ for these $u,v$ and $0\le t<J$.
Each shift changes the block average by $O(p^{-\tau})$ from its
boundary. For fixed $i,j,u,v$, the shifted phase is a polynomial
of degree at most $d$ in $t$. Factoring out $\chi(u-\lambda v)$
bounds the remaining average in absolute value by $\mathbb E_\pi V$,
where $\pi$ is the law of $z/w$ for independent uniform $z\in Z$,
$w\in U$, and
$$
 V(x)=J^{-1}\sup_{\theta\in(\mathbb R/\mathbb Z)^d}
 \left|\sum_{t<J}\chi(x+t)e\left(\sum_{\ell=1}^d\theta_\ell t^\ell\right)\right|.
$$
By multiplicative Cauchy–Schwarz and the cited theorem,
$\sum_x\pi(x)^2\ll\log p/(MN D_1D_2)$. A possible zero in $Z$
adds at most $(MN)^{-2}$, already covered.

For fixed $k$, the $k$-th power of the inner trigonometric sum
has $O_{k,d}(J^{b_d})$ frequencies. Indeed each frequency coordinate
is at most $k J^\ell$. Fourier Cauchy–Schwarz bounds its supremum
squared by this count times its integrated square. For each phase
expand the complete $2k$-th moment in $x$. Paired shifts give
$O_k(pJ^k)$ and the remaining tuples give $O_k(J^{2k}\sqrt p)$
by the Weil bound for a nonsquare product of linear factors. Hence
$$
 \sum_x V(x)^{2k}\ll_{k,d} J^{b_d}(pJ^{-k}+\sqrt p).
$$
Take $k=\lceil1/(2\tau)\rceil$. Jensen followed by Cauchy–Schwarz
gives
$$
 (\mathbb E_\pi V)^{2k}
 \ll_{\epsilon,d} p^{(b_d+4)\tau-\epsilon}\log p
 =p^{-\epsilon/2}\log p\cdot O_{\epsilon,d}(1).
$$
Together with the boundary estimates this proves the claim. Arbitrary
complex vertex weights need not restrict to polynomial phases along
these shifts, which is why the stronger range has a different scope.

## Verification and scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCommonFrequency.lean)
checks the block identity, distinct residues, two Cauchy–Schwarz
estimates, parameter balance, localization from prescribed masses
and peaks, and the short-step inequality. The
[exact probe](../../../scripts/probes/probe_paley_common_frequency.py)
reconstructs 502,155 entries in 11,379 blocks from 1,539 cases, and
checks 6,082 slope configurations including 1,724 with a repeated
difference. The analytic proof and its applications are written.

A common point is used to control the offset of the small-step case.
At equal steps, even allowing the auxiliary denominator $v$, the
[eligible offsets can be sparse](paley-short-twisted-intervals.md#why-a-universal-offset-argument-fails).
More generally the [generic restriction](paley-generic-restriction.md)
can preserve bias while eliminating progressions. The step argument
therefore leaves both arbitrary offsets at short lengths and the
unrestricted Paley conjecture open.
