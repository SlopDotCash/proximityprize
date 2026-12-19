# Every error set must stay far from unions of cosets

At the first named prime put $n=4h=2^{30}$. A failure of the
[half-rate MCA successor](first-prime-punctured-four-list.md)
at $h+1$ errors gives four error sets of size $h+1$ on
$\mu_n$ with one point removed. The following restriction applies to
**each individual error set** and all three overlap profiles. It does
not require a symmetry of the other three sets.

Take any $m\mid h$, put $d=h/m$, and let $U$ be any union of $m$
different cosets of $\mu_d$ in $\mu_n$. For any one of the four error
sets $E_0$ put $r=|U\setminus E_0|$. Then
$$
      d\le 3\left\lfloor\frac{68r+303}{7}\right\rfloor+29r+84,\qquad
      h\le 17r+57\quad\text{when }m=1.                         \tag{1}
$$
The full symmetric difference has size $2r+1$. In particular no error
set can be obtained by adding a single site to any union of full
256-site cosets. The estimates leave arbitrary dispersed error sets
open.

| Number $m$ of cosets | Sites $d$ per coset | Sites of the union absent from the error set, at least |
|---:|---:|---:|
| 1 | 268,435,456 | **15,790,318** |
| 2 | 134,217,728 | 2,308,410 |
| 4 | 67,108,864 | 1,154,203 |
| 16 | 16,777,216 | 288,548 |
| 256 | 1,048,576 | 18,031 |
| 4,096 | 65,536 | 1,124 |
| 65,536 | 4,096 | 67 |
| 262,144 | 1,024 | 14 |
| 524,288 | 512 | 6 |
| 1,048,576 | 256 | 1 |

The proof is written [P] and works in the production characteristic.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedCosetCubic.lean)
proves the split-polynomial obstruction in section 2 [L].
The [probe](../../../scripts/probes/shifted-coset-cubic.py)
checks the arithmetic and finite controls [C]. The geometric and
differential arguments are outside the Lean result.

## 1. A cubic with two independent coordinates

Work over the algebraic closure $k$ of the prime field and put $K=k(X)$.
Use the [affine locator criterion](first-prime-punctured-four-list.md#an-equivalent-test-with-four-affine-functions).
Translate the affine functions so that the chosen locator is $A$,
and rescale to make $A$ monic. The other three locators are
$A+\ell_j B$ for $1\le j\le3$, where $B$ has degree at most $h$,
$\gcd(A,B)=1$ and the $\ell_j$ are distinct nonzero affine polynomials.
There is an identity
$$
       J A\prod_j(A+\ell_j B)=(X^{4h}-1)V.
$$
Here $J$ is the vanisher of the hole and possible all-correct site,
and $V$ records the excess multiplicities with the required scalar.
Thus $\deg J\le2,\ \deg V\le6$.

Choose the monic degree-$m$ polynomial $H(T)$ with roots the $d$th
powers of the chosen cosets. Write $W(T)=(T^{4m}-1)/H(T)$. Let
$M$ vanish simply on the $r$ misses $U\setminus E_0$, and $N$ on
the $r+1$ additions $E_0\setminus U$, both monic. Then
$$
     A M=N H(X^d),\qquad Z_*(X)=M B,\qquad \deg Z_*\le h+r .
$$
Substitute and cancel $H(X^d)$. With $X,T$ independent the polynomial
$$
  G(X,T,Z)=J N\prod_{j=1}^3(NH(T)+\ell_j Z)-V M^4 W(T)             \tag{2}
$$
has degrees at most $(L,3m,3)$ in $(X,T,Z)$, where $L=4r+6$.
The actual configuration satisfies $G(X,X^d,Z_*)=0$ identically.

Write $\Lambda=\ell_1\ell_2\ell_3$, $R=JN\Lambda$, $S=VM^4$ and
$u_j=1/\ell_j$. Then $R$ is the leading coefficient of $G$ in $Z$.
The ratio
$$
    (u_1-u_3)/(u_2-u_3)
       =(\ell_3-\ell_1)\ell_2/((\ell_3-\ell_2)\ell_1)           \tag{3}
$$
is nonconstant. Among edges 13 and 02 at least one is a double
error, since a missing edge can affect only one and a triple cannot
contain both. At the double site the numerator vanishes and the
denominator does not. Indeed $B$ is nonzero there by coprimality,
and an additional equality of the corresponding affine targets
would put a third head in error. The numerator is not identically
zero by distinctness.

## 2. Irreducibility and moving critical values

**Irreducibility.** A root of $G$ in $K(T)$ would be polynomial in
$T$ because $R\in K^\times$. Divide the root by $N$ to obtain $D(T)$
with
$$
    \prod_{j=1}^3(D+u_jH)=\kappa W,\qquad
                 \kappa=S/(J N^4\Lambda).
$$
Each factor has degree $m$. A larger degree for $D$ makes the product
too large and all factors must attain the bound otherwise. They
split up to scalars into linear factors over $k$. At a root $t$ of
$H$ the first two factors are equal and nonzero. At a root $s$ of
the third their ratio is (3), since $H(s)\ne0$. But dividing the
values at $s$ by the values at $t$ separately gives constants.
This contradiction is formalized by `no_polynomial_root`.
The cubic is therefore irreducible over $K(T)$.

**The two critical values vary.** For $H\ne0$, divide (2) by
$J N^4\Lambda H^3$ to write the equation as
$$
    \phi(y)=\kappa\psi(T),\qquad
    y=Z/(NH),\quad \phi(y)=\prod_j(y+u_j),\quad \psi=W/H^3 .
$$
The two roots $\alpha_1,\alpha_2$ of $\phi'$ are distinct. Otherwise
the cubic would be a translate of a cube plus a constant, giving
constant ratio (3). The critical values $\phi(\alpha_i)$ are nonzero
by separability and distinct because a cubic cannot have two double
roots at one value.

At any root of $N$, $J,M$ are units. The order of $V$ equals the
order of $\Lambda$ there, since each other locator meeting $A$
contributes one simple zero to both. Hence $\kappa$ has a pole
of order four. Each $u_j$ has pole order at most one, and so does
each $\alpha_i$, by the quadratic equation for $\phi'$. Equivalently,
after multiplying the roots by the local parameter the transformed
derivative has integral coefficients and unit leading coefficient.
Thus each $\phi(\alpha_i)$ has pole order at most three. Both
$$
             \beta_i=\phi(\alpha_i)/\kappa
$$
vanish there and are nonzero functions. This argument uses valuations
extended to the splitting field, normalized to give the original
parameter order one.

**Transversality when $d>11r+30$.** For each $i$, $\psi(T)=\beta_i$
has $3m$ distinct finite nonzero solutions $\tau$ in an algebraic
closure of $K$, away from zeros of $H$. Indeed $\beta_i$ is
transcendental over $k$ and the constant map data give a separable
rational function of degree $3m$. At
$Z_c=NH(\tau)\alpha_i$ one has
$$
      G=G_Z=0,\qquad G_{ZZ}\ne0,\quad G_T\ne0 .
$$

Put $\partial=X\partial_X+dT\partial_T$ with $Z$ held fixed.
Then $\partial G$ is also nonzero at every such point. To see this,
the primitive minimal polynomial $F(X,T)$ of $\tau$ divides the
nonzero discriminant resultant $\operatorname{Res}_Z(G,G_Z)$.
The Sylvester matrix has two rows from $G$ and three from $G_Z$,
so $\deg_T F\le15m$. Give $Z$ weight $r$ and $X$ weight one,
leaving $T$ weight zero. Each term of $G$ has weight at most
$L$ and $G_Z$ has weight at most $3r+6$. The $Z$-indices
in each Sylvester term sum to six by the column shifts, hence
$\deg_X F\le2L+3(3r+6)-6r=11r+30<d$. The field characteristic
exceeds $16h$. In particular the extension is separable, and
$\partial_X$ extends to the coordinates of the point (one can
adjoin the quadratic critical points first).
If $X\tau'=d\tau$, differentiating the minimal equation gives
$F\mid\partial F$ by primitivity. The quotient is constant by the
two degree bounds, allowing zero. But all weights $i+dj$ in this
rectangle are distinct and below the characteristic. Thus $F$ is
a monomial, impossible for a finite nonzero $\tau$. Differentiating
$G(X,\tau,Z_c)=0$ now gives
$\partial G=(d\tau-X\tau') G_T\ne0$ there.

## 3. An operator with fourth-order contact

Write $A_0=\lfloor(68r+303)/7\rfloor$. Assume for contradiction
that $d>3A_0+29r+84$, which implies $d>11r+30$. We construct a second
polynomial that vanishes after substituting $T=X^d,\ Z=Z_*$, has
small $X$-degree, and is coprime to $G$ over $K(T)$. The fourth-order
condition below concerns the **whole chosen union**, so its
specialization costs $4h$ zeros.

Put $\delta=X\,d/dX$ on specialized polynomials. On the three
variables use the derivation
$$
   \mathcal D=G_Z\partial-(\partial G)\partial_Z.
$$
For $i=1,2$ set
$$
    P_{i,1}=\mathcal D(Z^i),\qquad
    P_{i,2}=G_Z\mathcal D(P_{i,1})-P_{i,1}\mathcal D(G_Z).
$$
On the graph (2), implicit differentiation gives
$P_{i,1}=G_Z\delta(Z_*^i)$ and
$P_{i,2}=G_Z^3\delta^2(Z_*^i)$ after specialization. These identities
hold after clearing denominators. In fact $\mathcal D$ specializes
to $G_Z\delta$ on every polynomial since $(\partial G)_*=
-(G_Z)_*\,\delta Z_*$.

Use coefficients $a_{ij}\in k[X,T]$ for $i=1,2$ and $j=0,1,2$,
and an extra coefficient $a_{00}$. Require
$$
      \deg_T a_{ij}<(4-i)m,\qquad
      \deg_X a_{ij}\le A_0-ir .
$$
Require $a_{12}$ to be a multiple of $JNM^2$ and $a_{22}$ a multiple
of $JN$. Reduce the $X$-degree allowances of the remaining factors by
$3r+3$ and $r+3$ respectively, even if the actual degrees drop.
This costs at most $3m(3r+3)+2m(r+3)=m(11r+15)$
scalar coefficients. Form
$$
\begin{aligned}
  P={}&a_{00}G_Z^3\\
   &+\sum_{i=1}^2(a_{i0}Z^iG_Z^3+
                    a_{i1}P_{i,1}G_Z^2+a_{i2}P_{i,2}).
\end{aligned}
$$
Thus $\deg_Z P\le8$. We use two upper bounds on the coefficients
and additional lower bounds. For the first count give $X$ weight one and $Z$ weight $r$,
leaving $T$ weight zero. Each term of $G$ has weight at most $L$
by the individual powers of $N$. Thus $G_Z$ has weight at most
$3r+6$ and $\mathcal D$ increases weight by at most $3r+6$.
The weight of $P$ is at most $A_0+9r+18$.

**A nonzero coefficient vector makes $P=0$ modulo $(G,H^4)$ over
$K$.** To count the reduction precisely, track explicit powers of
$R$ as powers of three formal Laurent variables $J,N,\Lambda$,
of weights $2,r+1,3$, respectively. Also keep $M$ formal of
weight $r$. Give the other polynomial inputs and all derivatives
their individual $X$-degree upper bounds. In particular derivatives
of the formal generators have the same degree bounds, and are
expanded by the product rule before counting. This convention
allows the leading coefficient to have smaller actual degree.
Substitute the actual polynomials only after clearing denominators.
The replacement
$$
      Z^3\ \longmapsto\ -R^{-1}(G-RZ^3)
$$
does not increase weight. At each step use the three lower terms of
$G$ on the right.

For the second count assign $H^aR^b Z^i$ the number $i-2a-3b$,
tracking explicit factors. Equivalently count the power of $\Lambda$
in place of $b$ since the three lower coefficients of $G$ can use
the individual affine polynomials and their symmetric sums of
degrees one and two, kept independent of $\Lambda$. In this count
$G_Z,\partial G,\partial^2 G,\partial G_Z,G_{ZZ}$ have upper bounds
$-1,3,3,2,-2$ respectively. For example, the terms of $G_Z$
have factors $RZ^2,HZ,H^2$. Differentiating an $H$ or an $R$ can
remove the corresponding explicit factor. Expanding $P_{i,2}$ gives
$$
\begin{aligned}
 -iZ^{i-1}G_Z^2\partial^2G
 &+i(i-1)Z^{i-2}G_Z(\partial G)^2\\
 &+2iZ^{i-1}G_Z\partial G\,\partial G_Z
 -iZ^{i-1}(\partial G)^2G_{ZZ},
\end{aligned}
$$
with the second term omitted for $i=1$. Each term has number at
most five, as do the other terms of $P$. Replacing $Z^3$ keeps
this bound, since the replacements have factors
$R^{-1}HZ^2,R^{-1}H^2Z,R^{-1}$. Expand coefficients in base $H$
by monic division in $T$. This can only lower the second count
and leaves the first unchanged.

In the remainder modulo $H^4$, write the coefficient block of
$H^aZ^i$ using powers of $T$ below $m$. Its required denominator
exponent is at most
$$
  b_{ai}=\left\lfloor(5+2a-i)/3\right\rfloor,\qquad
  (b_{ai})=
   \begin{pmatrix}1&1&1\\2&2&1\\3&2&2\\3&3&3\end{pmatrix}.
$$
Indeed a term with denominator $R^b$ has second count $i-2a+3b$.
We can save the entire $J,N$ part of those denominators, and
remove powers of $M$, using two lower bounds. The following
weights are independent of the preceding upper bounds. In each
case assign weight zero to all unspecified variables, including
derivatives. An explicit power of $H$ persists through monic
division in $T$ or increases when a coefficient is expanded in
base $H$.

* Give $M$ weight 3, and $H,Z$ weight 4 each. Then $G$ has minimum
  weight 12, and each of $\partial,\partial_Z$ lowers weight
  by at most four. Thus $G_Z$ has minimum weight eight and
  $\mathcal D$ raises the minimum by at least four. In particular
  $P_{i,2}$ has minimum $4i+16$. The extra $M^2$ raises the
  $i=1$ term by six. The terms $P_{i,1}G_Z^2$ have minimum
  $4i+20$, so all terms of $P$ have weight at least 24. The
  replacement of $Z^3$ respects this lower bound. Each block
  therefore contains a factor $M^{c_{ai}}$ with
  $c_{ai}=\lceil(24-4a-4i)/3\rceil$.
* In turn give just one of $J,N$ weight 3 and $Z$ weight $-1$.
  Now $G$ has minimum weight zero, $\partial$ lowers by at
  most three, and $\partial_Z$ increases by one. Thus
  $\mathcal D$ lowers by at most two. The order-two terms
  $P_{i,2}$ have weight at least $-i-3$ before the $JN$
  factors, hence at least $-i$ afterwards. All other terms
  have weight at least $-2$ as well. The replacement again
  preserves the lower bound. A coefficient of $Z^i$ therefore
  retains at least $\lceil(i-2)/3\rceil=0$ powers of each of
  $J,N$.

Clear each block by $\Lambda^{b_{ai}}$ and remove $M^{c_{ai}}$.
Only now substitute the actual coefficients. The $X$-degree
is at most $A_0+(9-i)r+18+3b_{ai}-r c_{ai}$ by the first count.
The twelve $b_{ai}$ sum to 24 and the $c_{ai}$ sum to 60.
This gives at most $m(12A_0+36r+300)$ homogeneous scalar conditions
against at least $m(19A_0+4-32r)$ unknowns. The surplus is at
least $m(7A_0-68r-296)>0$. Fix a nonzero solution.
The uncleared remainder has denominators only from $R$.

**Specialization.** Consider the polynomial
$$
      B_*=a_{00}(X,X^d)+
       \sum_{i=1}^2\sum_{j=0}^2 a_{ij}(X,X^d)\delta^j(Z_*^i).
$$
Its degree is at most $4h-d+A_0$. At any root of $H(X^d)$
outside $M\Lambda=0$ the site is a private error of head 0.
Here $R,Z_*$ are units and $G_Z=3R Z_*^2$ is a unit as well.
The reduction just proved implies $(G_Z)_*^3 B_*=P_*$ vanishes
to order at least four there. Thus
$$
                H(X^d)^4\ \mid\ (M\Lambda)^4 B_* .
$$
The polynomial on the right has degree at most
$4h-d+A_0+4(r+3)<4h$. It follows that $B_*=0$, hence $P_*=0$.

## 4. The relation cannot be a multiple of the cubic

Suppose $G$ divides $P$ over $K(T)$. Since $R$ is a unit of $K$,
this is polynomial divisibility over $K[T]$. Let $j=2$ or 1 be
the highest derivative order having nonzero coefficients, if any.
First cancel the common displayed powers of $G_Z$ if $j=1$,
using coprimality with $G$. At a critical point in section 2 the
terms of smaller derivative order vanish. The surviving factors
are
$$
  P_{i,1}=-iZ_c^{i-1}\partial G,\qquad
  P_{i,2}=-iZ_c^{i-1}(\partial G)^2G_{ZZ}.
$$
Consequently, for each $\alpha=\alpha_1,\alpha_2$,
$$
                   a_{1j}+2N H(T)\alpha\,a_{2j}
$$
vanishes at all $3m$ corresponding $\tau$. Its degree in $T$ is
strictly below $3m$. The two polynomial identities force
$a_{1j}=a_{2j}=0$, a contradiction. If only order zero occurs,
cancel $G_Z^3$ and use $\deg_Z(a_{00}+a_{10} Z+a_{20} Z^2)<3$.
Thus $G$ and $P$ are coprime.

Use the Sylvester determinant in $Z$ with degrees three and eight.
If the degree of $P$ is smaller than eight this simply adds
$8-\deg_Z P$ factors of $R$ to the ordinary nonzero resultant,
up to sign. Each determinant term uses eight coefficients of
$G$ and three of $P$, with $Z$-indices summing to 24 by the
column shifts. Its first weight is at most
$8L+3(A_0+9r+18)-24r$. For the lower bounds using either $J$
or $N$, the coefficient product has weight at least
$8\cdot0+3(-2)+24=18$ since $Z$ has weight $-1$.
Hence every term contains $J^6N^6$. Removing these formal
factors and then substituting actual coefficients gives a
nonzero polynomial of $X$-degree at most
$$
      8L+3(A_0+9r+18)-24r-6(r+3)=3A_0+29r+84<d .
$$
It vanishes after substituting $T=X^d$, since $Z_*$ is a common
root. No nonzero polynomial with $X$-degree below $d$ can do this,
by separating exponents modulo $d$. This proves the first bound
in (1). It is enough to treat $m\le1,048,576$ since $d\le128$ for
larger divisors.

## 5. The improved bound on a single coset

Now $m=1$, $d=h$, $H(T)=T-c$ and
$W(T)=(T^4-1)/(T-c)$. Assume $h>17r+57$, so the same
transversality applies. Put $\Omega=\sum_{i<j}\ell_i\ell_j$ and
$$
 D=V M J N\Lambda,\quad
 a=\frac D3\left(\frac{\delta S}S-\frac{\delta R}R+
                  \frac{hcW'(c)}{W(c)}\right),\qquad
 b=-\frac{hc D N\Omega}{3\Lambda}.
$$
These are polynomials, with $\deg D,\deg a\le 2r+12$ and
$\deg b\le 3r+12$. At any site of the coset with $D\ne0$,
differentiating (2) at $T=c$ gives
$D\,\delta Z_*=aZ_*+b$. Indeed there $R Z_*^3=S W(c)$
and the term linear in $H$ in (2) is $JN^2\Omega H Z^2$.

At a missed site $M=0$ and $Z_*=0$, so the same cleared identity
holds. At any other exceptional site of the coset, both $V$ and
$\Lambda$ vanish since the site is an overlap. Thus $D,a,b$ all
vanish, including the logarithmic terms after clearing. Therefore
$$
              D\,\delta Z_*-a Z_*-b=e(X)(X^h-c),
                       \qquad \deg e\le3r+12 .
$$
A second polynomial vanishing on the specialization is
$$
 D\,\partial G + G_Z(a Z+b+eH)
                     - \left(D\,\delta R/R+3a\right) G .
$$
The leading cubic term cancels. Divide the entire expression
by $JN$. This is polynomial because $D,G_Z$ contain that
factor and
$$
     D\,\delta R/R+3a=D(\delta S/S+hcW'(c)/W(c))
$$
does too, by $S=VM^4$. After division the second polynomial
has $Z$-degree at most two and weight at most $5r+15$ with
$Z$ of weight $r$. Indeed $D/(JN)$ and the displayed
coefficient divided by $JN$ have degree at most $r+9$,
while $G_Z/(JN)$ has weight at most $2r+3$. At a moving
critical point the polynomial equals $(D/(JN))\partial G\ne0$,
so it is nonzero and coprime to $G$. The resultant padded to
$Z$-degree two has $X$-degree at most
$2L+3(5r+15)-6r=17r+57<h$, again impossible.

## 6. Reproducible checks and limits

Run `python3 -B scripts/probes/shifted-coset-cubic.py`.
The checker verifies the denominator counts, interpolation surplus,
degree arithmetic and integer rounding for all 21 relevant $m$.
It uses the [sixteen-site fixture](first-prime-punctured-four-list.md#an-equivalent-test-with-four-affine-functions)
over $\mathbf F_{17}$ to verify (2) in 128 rebased choices of head
and coset union for $m=1,2$. On all 16 one-coset choices it checks
the cleared derivative including the exceptional sites, the
specialized determinant, and nonzero generic determinant values.
There are 51 rational moving critical points counted with these
choices. The small field serves only as an algebraic control.
Neither a large-characteristic transfer nor a census over production
markings is used.
