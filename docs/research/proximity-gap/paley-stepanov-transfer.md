# Coupling overlapping signed Paley restrictions

Written results with an [exact probe](../../../scripts/probes/probe_paley_stepanov_transfer.py).
The main limitation below allows a **single determinant mixing arbitrary restrictions**,
with its actual leading cancellations and actual orders at labeled shifts. A second
test allows sums of determinants, where a genuine extra contact occurs. Neither
gives a power saving for arbitrary sparse sets.

## One determinant, arbitrary columns

Let $p$ be an odd prime, $d=(p-1)/2$, $2\le a=|A|\le d+1$ and
$1\le L<a$. Put $N=d+L-1<p$. For any $r$-plane $V\subseteq\mathbb F_p^A$,
take the ordinary Wronskian $W$ on a basis of
$$
 f_c(X)=\sum_{u\in A}c_u(X+u)^N,\qquad c\in V .
$$
For example take on each $(L+1)$-subset its barycentric vector multiplied
entrywise by arbitrary signs, extended by zero. One can use different signs
on the overlaps. The [signed width $r$ determinant](paley-signed-square-root.md)
uses $L=a-r$ and the columns $c_u=w_u u^j/\prod_{v\ne u}(u-v)$,
$0\le j<r$, after the triangular change of basis there. Compare the
[RS incidence Wronskian](paley-translate-rs-incidence.md) for a lower bound
from the dimension of a kernel.

**Sharp obstruction.** Take $b\ge2$ distinct shifts $B$ outside $-A$.
If even two of their full sign vectors agree up to global reversal, then
$$
 \boxed{\quad \deg W-\sum_{t\in B}\operatorname{ord}_t W
             \ \ge\ r[d-ab+(b-1)r].\quad}                         \tag{1}
$$
In particular this applies to a perfect rectangle after arbitrary vertex
signs. Equality holds on every all-positive rectangle with $r<a$ by taking
$L=a-r$ and the full kernel of the first $L$ moments. Thus optimizing
the subspace using the target labels themselves still leaves this slack.
Without **any** repetition the right side can be reduced by
$r(a-r-L)_+$. In particular for $ab\le d$ and $b\ge a$ even all the
actual orders together cost at most the degree, with slack at least
$r[d-ab+br-a+L]$ when $L\le a-r$. These are restrictions on charging
the prescribed shifts alone, excluding diagonal sites. The repetition
hypothesis is automatic for a hypothetical signed rank-one pattern even
at unbalanced sizes.

### Exact orders by splitting the coefficient space

The shifted powers are independent by their top $a$ coefficients
(Vandermonde with nonzero binomial factors). Thus dependent column vectors
are exactly the failure of nonvanishing. Indeed in a basis with increasing
degrees the Wronskian has degree the sum of those degrees minus $\binom r2$,
by the falling factorial Vandermonde. The same formula with increasing
orders holds locally, since all pivots lie in $[0,N]$ and $N<p$.
In particular $r(N+1-a)\le\deg W\le r(N+1-r)$. For a polynomial
space $U$ of dimension $j$ inside degrees $<n\le p$, write $\rho_U(t)$
for the order of its Wronskian and
$\rho_U(\infty)=j(n-j)-\deg\operatorname{Wr}(U)$.
These charges sum over the projective line over the algebraic closure to
$j(n-j)$. Use zero charges for the empty space.

Group $t$ by $\sigma=(\chi(t+u))_u$ modulo overall sign, including
$\infty$ in the all-positive group. For each group twist $V$ by
$\sigma$ coordinatewise. From the twisted vectors $c$ form

* the image $U$ of $c\mapsto\sum c_u(X+u)^{L-1}$, in degrees $<L$,
  of dimension $l$,
* from the kernel, the space $H$ of $P=Q\sum c_u/(X+u)$,
  where $Q=\prod_{u\in A}(X+u)$, in degrees $<a-L$, of dimension $k=r-l$.

Indeed the kernel kills moments $0,\ldots,L-1$, and partial fractions
are injective. Then at **every** member of this group,
$$
 \boxed{\quad \rho_{f_V}(t)=k(L-l)+\rho_U(t)+\rho_H(t).\quad}       \tag{2}
$$
Here the ambient degree bound for $f_V$ is $N+1$ (exclusive).
For $j<L$ the Taylor coefficient in the original space, after twisting,
equals the corresponding one in $U$ times
$\binom Nj/\binom{L-1}j$, up to overall sign. On the kernel the coefficient
at $L+i$ is up to sign
$$
  (-1)^i\binom N{L+i}[Z^i]\,(P/Q)(t+Z).
$$
The first $a-L$ such coefficients suffice, since $Q(t)\ne0$. The pivots
are therefore those of $U$ followed by those of $H$ shifted by $L$.
Subtracting $\binom r2$ proves (2). At infinity use the coefficients
in descending degrees. The low block reads the first $L$ moments up to
units, and the kernel reads subsequent moments from the expansion of
$P/Q$ at infinity, again up to units. This gives the same pivot rule.

For $g$ members of a single group the total is at most
$$
 gk(L-l)+l(L-l)+k(a-L-k)
 = (g-1)k(L-l)+l(L-l)+k(a-r)
 \le (g-1)rL+r(a-r).
$$
Here $L-l\le a-r$ since $k\le a-L$. Each individual charge is also at
most $r(a-r)$ since the $r$ pivots lie in $[0,a-1]$. Charge $B$ and
infinity together. For $L\ge a-r$ the individual bound alone proves
(1) by subtraction from $r(d+L-r)$. For $L<a-r$, one repeated pair
saves at least $r(a-r-L)$ over the individual estimates, giving (1).
This argument even permits formal assignments of sign vectors at the
specified finite labels in (2). For equality as above $l=0,k=r$ and $H$
is the full space of degrees $<r$, so each of the $b+1$ charges is
$r(a-r)$. Taking a common core of $L$ sites with one different extra
site per column realizes that kernel by overlapping restrictions.

## A sum that genuinely gains orders

Take $h=a-L\ge 2$, signs $w_u$, and use the columns
$$
 F_P=f_c,\qquad c_u=w_uP(-u)/Q'(-u),\qquad \deg P<h.
$$
These are linear combinations of the core restrictions just described
with the same site signs. Send an alternating polynomial
$B(Y,Z)=\sum b_{ij}Y^i Z^j$ of separate degrees $<h$ to
$$
 T_B=\sum_{i<j} b_{ij}\operatorname{Wr}(F_{X^i},F_{X^j}).
$$
For nonzero $B$ let $m$ be the exact power of $Z-Y$ dividing it, and
$R=B/(Z-Y)^m$. Then $m$ is odd and $m\le h-1$. At every off-diagonal
shift matching $w$ up to reversal, the order is at least $2L+m-1$,
with equality whenever $R(t,t)\ne0$. Equivalently the first nonzero
coefficient **as a rational function of the matching label** occurs
exactly there. This distinction matters if no such row exists.

For $B=(Z-Y)^3$ the combination is
$\operatorname{Wr}(F_1,F_{X^3})-3\operatorname{Wr}(F_X,F_{X^2})$.
It gains two orders at every matching label. Its coefficient matrix has
rank four, so the **coefficient array** is not a single wedge.
The map from arrays to polynomials can have a kernel. For $p=11$,
$A=(0,1,2,5,8,9)$, $L=2$ and alternating signs starting with $+$,
write $F_i=F_{X^i}$. The probe checks that the displayed combination is
$\operatorname{Wr}(F_3-F_2,F_2-F_1)=X^4(X-1)^6$. Each original summand
has order four at $1$. In contrast, in the $p=101$ example below the
28 pair powers are independent already in coefficients of degrees 0
through 27, making the exterior map injective on these columns.

More generally for $h=m+1$
and $B=(Z-Y)^m$ the order is $2L+m-1$ and for $w=1$ the degree is
$2d-3-m$. The perfect-shift degree per order is then
$$
 \frac{d-(m+3)/2}{a-(m+3)/2}\ \ge\ \frac{d-2}{a-2}
 \qquad(d\ge a,\ a>2).
$$
Thus even this maximal uniform cancellation at fixed $h$ loses its
advantage when $L$ is optimized. This comparison concerns this family.

**Coefficient proof.** Drop the common sign and $\binom NL$.
By the high block in (2), on removing the initial power $Z^L$ from
each column at $t$, Taylor coefficient $i$ is the corresponding coefficient
of $P(t+Z)/Q(t+Z)$ times
$$
 c_i=(-1)^i\binom N{L+i}/\binom NL
     =(\alpha)_i/(C)_i,\qquad \alpha=3/2,\quad C=L+1,
$$
where parentheses denote rising products. Only $i\le m$ is needed.
The two-column determinant multiplies terms with indices $i,j$ by $j-i$
and lowers total degree by one. Thus the first possible coefficient is
$R(t,t)/Q(t)^2$ times
$$
 K_m=\sum_{i=0}^m(-1)^i\binom mi(m-2i)c_i c_{m-i}.
$$
For the degree statement at infinity, $X^{-N}F_P(X)$ starts at
$X^{-L}$ for $w=1$. In $z=1/X$ use the identical coefficient rule up
to a common scalar with $z^{h-1}P(1/z)$ and denominator
$z^a Q(1/z)$, by expanding $P/Q$ at infinity. Reversing both variables
of $(Z-Y)^m$ in degree $h-1=m$ preserves it up to sign. Hence the
infinity charge in ambient degree $N$ is $2L+m-1$, giving the stated
degree by subtraction from $2(N-1)$.

To verify the scalar, let $E(x^i y^j)=c_i c_j$, $D=y-x$, $S=x+y$,
$M_n=E D^n$. For either variable $x$ or $y$ the moment recurrence gives
$E[x(1-x)\partial_x f]=E[(Cx-\alpha)f]$. Adding these identities on
$D^n$ gives $(C+n)E(SD^n)=(2\alpha+n)M_n$.
Subtracting on $D^{n+1}$ gives
$C M_{n+2}=(n+1)E[(S-(S^2+D^2)/2)D^n]$. Adding on $SD^n$ gives
$(C+n)E(S^2D^n)=(2\alpha+n)E(SD^n)+C M_{n+2}/(n+1)$.
Eliminating yields
$$
 M_{n+2}=\frac{(n+1)(2\alpha+n)(2C-2\alpha+n)}
 {(C+n)(2C+n)(C+n+1)}M_n,\qquad
 K_m=m E(SD^{m-1}).
$$
Start with $M_0=1$. Every factor used is a positive integer below $p$
by $m\le a-L-1$ and $a\le d+1$. This proves the nonvanishing.

## Arbitrary sums at fixed width and exponent

There is a separate sparse-range obstruction even for nondecomposable
coefficient arrays and unrelated signs. By expanding the Wronskian in
the site basis, every such sum is a combination of
$$
 Q_I^M,\qquad Q_I=\prod_{u\in I}(X+u),\quad |I|=r,\quad
 M=N-r+1.
$$
Indeed the remaining determinant after extracting these powers is a
nonzero Vandermonde times row constants. Combine repeated subsets first.
For $n\ge2$ distinct terms assume
$$
 \min(M-n+2,p-M)>(r-1)(n-1)(n-2).
$$
Then they are independent and for every nonzero combination $G$ and
arbitrary off-diagonal $B$,
$$
 \deg G-\sum_B\operatorname{ord}_tG
 \ \ge\ rM-(r-1)n(n-1)-(b+1)(n-1).                                  \tag{3}
$$
For $n=1$ this is immediate. For width two this excludes a contradiction
from those labels alone whenever $a^4+a^2 b=o(p)$, even using all pairs.

One cannot extend the conclusion about slack to arbitrary sums under
$ab\le d$ alone. For $p=43$, $r=L=2$, $M=21$, take
$A=\{9,10,13,14,15,16,23,24,35,40\}$ and $B=\{0,1\}$.
All signs are positive and $ab=20<21=d$. The 45 pair powers of
degree 42 satisfy $G(0)=G(1)=[X^{42}]G$. These two independent
conditions cut out a space of dimension 41. The probe verifies rank
41 for the first 41 lexicographic pairs on degrees 0 through 40.
They therefore span the whole space, which includes $X^{20}(X-1)^{21}$.
This polynomial spends its entire degree at the two specified shifts.

For a $k$-column Wronskian of these powers extract
$\prod Q_I^{M-k+1}$, leaving a polynomial of degree at most
$D_k=(r-1)k(k-1)$. Indeed differentiation gives divisibility and
distinct pivot degrees at infinity give the upper bound
$krM-k(k-1)$ before extraction. This degree bound works even above
characteristic since it only uses a change of basis and degree inequalities.

If a smallest vanishing Wronskian has $k+1$ columns, the first $k$ rows
have a unique relation up to scaling, with all coefficients nonzero.
Normalize the last coefficient to one. The last row also satisfies it.
Differentiating the first $k$ equations shows all coefficient derivatives
vanish by invertibility of a $k$-minor. Their valuations are multiples
of $p$ by Laurent expansion. Yet the ratio of two coefficients is up to
sign the ratio of two $k$-minors. At a site separating the omitted subsets
its order is $\pm(M-k+1)$ plus an integer of magnitude at most $D_k$.
The hypothesis excludes a multiple of $p$. Thus the full Wronskian survives.
At any off-diagonal label its order is at least
$(\operatorname{ord}_tG-n+1)_+$ by using $G$ as one column. The degree
lost at infinity is at least $rM-\deg G-(n-1)$ by taking the other
$n-1$ degrees distinct. More precisely this loss is measured from
$nrM-n(n-1)$ and is nonnegative. Together the losses are at most $D_n$
by the extraction. Summing gives (3).

## Reproduction and boundaries

Run `python3 -B scripts/probes/probe_paley_stepanov_transfer.py` with
assertions enabled. The probe forms the actual determinants by polynomial
arithmetic and uses synthetic division independently of (2).

* On $A=\{0,1,2,3\}$ in $\mathbb F_7$, all nonzero subspaces and
  $L=1,2,3$ give 10,953 cases, 43,812 charges including infinity, and
  3,399 positive finite corrections to the base term in (2).
* Across six primes from 11 through 101, 139 independent signed families
  gave 5,323 charge checks, 55 finite corrections and 829 repeated groups.
  Five draws were dependent. For a deterministic failure at 101 use any
  three different triples from $\{4,5,13,16\}$ with unsigned barycentric
  weights. Each pair is independent, but all three annihilate moments
  zero and one on four sites, hence their determinant vanishes.
* At 101 take $A=\{4,5,13,16,19,20,21,22\}$ with the first five as
  core, $L=5,r=3$. Degree 141 and orders 15 each at 0 and 1 give slack
  111, exactly (1).
* For alternating sums there were 218 cases across primes 13 through
  211 with 201 matching shifts. At 101 on $A=\{1,4,9,16,25,36,49,64\}$
  with $L=4$, the cubic combination has degree 94 and order 10 at both
  matching shifts. At 25 the two summands each have order 8, so the
  increase is actual cancellation. At 0 both already have order 10.
* For (3) a separate computation uses Taylor pivot orders in the full
  product span. On sites 1 through 5 for $(p,r,L)=(211,2,1),(401,3,2)$,
  both dimensions are ten. Infinity and all off-diagonal shifts together
  consume 1 and 3 units of the respective residual caps 90 and 180.

The [separate degree budgets](paley-defective-rectangle.md) and
[prefix estimates](paley-prefix-operator.md) do not account for these
cross-column cancellations. The result here is a limitation of specified
root counts. It does not cover mixed exponents in one determinant, additional
forced factors outside the target, or information in residual coefficients.
No large Paley rectangle is asserted to exist. These are written arguments
and finite checks, without Lean verification or a priority claim.

## Adjacent exponents can spend the entire degree

Consider the variant allowing a linear combination of Wronskians with
independently chosen exponents. Let $p=2d+1$ be prime and $L_a=X+a$.
If the same site can occur twice, the product rule gives
$$
  \operatorname{Wr}(L_a^{d+1}, L_a^{d+2}) = L_a^{p+1}
       = (X^p+a)(X+a).
$$
The right hand side is quadratic in $a$. Interpolation in that parameter
at any three distinct sites produces a nonzero scalar multiple of
$(X-z)^{p+1}$ for any prescribed $z$. The entire degree is consumed at
one point regardless of the signs. [Lean verifies the identity and the
nonzero scalar](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMixedWronskian.lean).

Requiring two distinct sites in each determinant leaves another obstruction.
Take $p=43$, $A=\{9,10,13,14,15,16,23,24\}$ and $B=\{0,1\}$.
Every $a+t$ for $a\in A,t\in B$ is a nonzero square, and $|A||B|=16<21$.
For $u\ne v$ in $A$ take
$$
 W_{uv}=\operatorname{Wr}(L_u^{22},L_v^{23})
       = L_u^{21}L_v^{22}(X+23u-22v).
$$
Form the coefficient matrix with columns indexed by the first 45
ordered pairs in lexicographic order and rows indexed by increasing
degree from 0 through 44. Its determinant is 10 modulo 43. In particular
a linear combination equals $X^{22}(X-1)^{22}$, with zero slack and
positive order at both sites. The [finite check](../../../scripts/probes/probe_paley_mixed_wronskian.py)
differentiates the original polynomials, computes the determinant and
verifies the combination coefficient by coefficient.

These examples rule out a universal strictly positive slack bound for
this class of sums. They leave open arguments using additional structure
of the coefficients or an asymptotic restriction on the sizes.
