# Two independent equations can share the highest jet

The [multiple-equation bound](extended-taylor-chart.md#several-equations-through-order-four)
leaves a question about the gcd of the entire interpolation kernel.
Linear independence over $F(X)$ does not by itself remove the highest
jet from that gcd, even for full Taylor interpolation on a dyadic
subgroup. The following order-one example works at the prize length
$2^{30}$ with a nonempty list. Two smaller examples below have a
[single integer replay](../../../scripts/probes/fourth_order_lists/kernel_common_factor.py).

## A family at every dyadic length from 128 onwards

Take $n=4t$, $t\ge17$, over a field containing all $4t$ distinct
$4t$-th roots of unity. Use the complete subgroup, rate $1/4$ and
received word $y(a)=a^{2t}\in\{1,-1\}$. Set
$$
 k=t,\quad D=t-1,\quad d=1,\quad W=1,\quad m=4,\qquad
                  7t < L=4A\le 8t-16.
$$
Include **every** monomial $X^xY^uY_1^v$ with $v\le1$ and
$x+D(u+v)<L$, writing $Y=Y_0$. Contact of order $r$ at $a$ means
divisibility by $S^r$ after substituting
$$
 X=a+S,\qquad Y=y(a)+SY_1+S^2E
$$
with $Y_1,E$ free. The kernel imposes order $4$ at each site.
Both constants $1,-1$ have $2t$ agreements, so the list is nonempty.
At $n=2^{30}$ the range includes every integer $A$ from
$469,762,049$ to $536,870,908$ inclusive.

The key equation is
$$
 G=X Y_1(4X^{4t}-8X^{2t}Y-Y^4+6Y^2-1)
           +4tX^{2t}(1-Y^2)+2t(Y^5-Y).
$$
It has coarse degree at most $5t$ and contact at least three. To check
the contact, write $\epsilon=a^{2t}$ and rescale to $X=a(1+T)$,
$Y=\epsilon(1+TJ+T^2K)$, $Y_1=\epsilon J/a$. Set
$\alpha=(1+T)^{2t}-1$ and $\beta=TJ+T^2K$. Modulo $T^3$ one gets
$$
 G/\epsilon\equiv J(4\alpha^2-8\alpha\beta)
                  -8t\alpha\beta+16t\beta^2=0\pmod {T^3},
$$
using $\alpha\equiv2tT$ and $\beta\equiv TJ$ modulo $T^2$.
Thus the kernel contains
$$
             G(X^{2t}-Y),\qquad G(1-Y^2).
$$
Indeed both cofactors have contact at least one and coarse degree at
most $2t$. Their different degrees in $Y$ give independence over
$F(X)$.

To prove a common factor for the **whole** kernel, write
$G=C+B Y_1$ and an arbitrary kernel member $Q=P+R Y_1$. In the
local chart put $Z=Y_1+SE$, an invertible change of free variables.
Now $Y=y(a)+SZ$ and $Y_1=Z-SE$. Comparing the constant and linear
coefficients in $E$ after substituting $X=a+S$, $Y=y(a)+SZ$ gives
$$
 S^4\mid P+ZR,\quad S^3\mid R,\qquad
 S^3\mid C+ZB,\quad S^2\mid B.
$$
Consequently $\Delta=PB-RC=(P+ZR)B-R(C+ZB)$ vanishes to ordinary
multiplicity at least six at $(a,y(a))$. Indeed the coefficient of
$S^i$ after this substitution records all homogeneous terms of
degree $i$ at the site as a polynomial in $Z$. The coarse degree
bound for $\Delta$ is
$$
             (L-1)+5t-D\le12t-16.
$$

Any nonzero polynomial in $X,Y$ with multiplicity at least $r$ at
these sites has coarse degree at least $r(2t-2)$. For a proof by
induction, suppose its degree is smaller and $r>0$. Restriction to
either line $Y=\pm1$ has at least $2tr$ zeros counted with
multiplicity, exceeding the degree bound. Both restrictions vanish
identically. Divide by $1-Y^2$, which has multiplicity exactly one
at every site. The residual multiplicity is at least $r-1$ and the
degree drops by exactly $2t-2$, contradicting the induction hypothesis.
The base case is nonnegativity of degree. The field has odd or zero
characteristic because the $4t$ roots are distinct.

At $r=6$ this lower bound is $12t-12$, so $\Delta=0$. In the principal
ideal domain $F(X)[Y]$ divide $C,B$ by their gcd to obtain $C',B'$.
Coprimality and $PB'=RC'$ give
$$
                    C'+B'Y_1\mid Q \qquad\text{in }F(X)[Y,Y_1].
$$
This common factor involves the highest jet because $B\ne0$.
Furthermore $B(X,\pm1)=4X(X^{2t}\mp1)^2$ is nonzero in $F(X)$,
so dividing out the gcd preserves the two solutions $Y=\pm1,Y_1=0$.
The common factor really does account for listed polynomials.

This proves the failure of the independence argument for order one
at the prize length and rate. The order, weight cap and multiplicity
differ from the order-four profiles. A proof using additional hypotheses
on the kernel or a large list remains possible.

## The entire kernel can share a high power

Keep the same sites, received word, $k,D$ and order one. Allow general
positive multiplicity $m$, weight cap $W$ on $Y_1$, and strict cutoff
$L$. Additional support restrictions are permitted. Put
$$
                       M=m(2t-2)-L-5W .
$$
For any positive integer $s$ satisfying
$$
 s\le W,\qquad 3s\le m,\qquad (s-1)(t-11)\le M,                 \tag{1}
$$
**every** equation in the kernel is divisible by $G^s$ in
$F[X,Y,Y_1]$.

First, $G=C+B Y_1$ is primitive over $F[X,Y]$. Indeed
$$
 C=2t(Y^2-1)(Y(Y^2+1)-2X^{2t}).
$$
No factor of $Y^2-1$ divides $B$ by evaluation at $Y=\pm1$, and
$X$ does not divide $C$. Modulo $Y(Y^2+1)-2X^{2t}$,
$$
              B/X\equiv (Y^2-1)^3 ,
$$
which excludes any common factor with the remaining term of $C$.
Here $2t$ is invertible because the subgroup has size $4t$.

Use the chart $X=a+S$, $Y=y(a)+SZ$, $Y_1=Z-SE$ as above.
The contact of $G$ is exactly three at every site. Indeed $B$ has
order exactly two in $S$, as the coefficient of $T^2$ in the rescaled
$B/X$ is $16t^2-16tJ$, with $T=S/a$ and $J=aZ/\epsilon$. Thus the
coefficient $-SB$ of $E$ has order exactly three. The coarse degree
of $G$ is exactly $5t$ by its term $4X^{4t+1}Y_1$.

Suppose $M\ge0$ and take any kernel member $Q$. Eliminate the last
variable by forming the polynomial
$$
                  R=B^W Q(X,Y,-C/B).
$$
Its coarse degree is at most $L-1+W(4t+1)$, since the coefficient
of $Y_1^j$ in $Q$ has degree at most $L-1-jD$, while
$\deg B=4t+1$ and $\deg C\le5t$ in the coarse grading. In the local
chart write the interpolation identity as
$$
      Q(a+S,y(a)+SZ,Z-SE)=S^m\sum_{j=0}^W h_j(S,Z) E^j.
$$
To obtain the corresponding expansion of $R$, substitute
$E=(C+BZ)/(SB)$ and multiply by $B^W$. Each term has order at least
$$
              m-j+3j+2(W-j)=m+2W
$$
in $S$ because $C+BZ$ has order at least three and $B$ has order
two. The assertion holds in the rational function field even if
$j>m$. Consequently $R$ has ordinary multiplicity at least $m+2W$
at every site. Its degree is strictly smaller than $(m+2W)(2t-2)$
by $M\ge0$. The two-line argument above forces $R=0$, so $G\mid Q$
over $F(X,Y)$ in the last variable, and hence over $F[X,Y]$ by
primitivity.

After removing $i$ powers of $G$, a nonzero quotient has contact
at least $m-3i$, last exponent at most $W-i$, and strict cutoff
$L-5ti$. Contact and the two degrees add under multiplication by
their leading terms. The new margin is
$$
              (m-3i)(2t-2)-(L-5ti)-5(W-i)=M-i(t-11).
$$
It is nonnegative for every $0\le i<s$ by (1). This proves the
divisibility assertion by iteration.

For $m=4r$, $W\ge r$, $L>7tr$, put $U=X^{2t}-Y$, $V=1-Y^2$.
The full support contains the $r+1$ kernel members
$$
                G^r U^{r-j}V^j,\qquad 0\le j\le r.
$$
Their contact is at least $4r$, their coarse degree is at most $7tr$,
and their total jet degree is at most $7r$. After cancelling $G^r$,
their degrees in $Y$ are distinct, so they are independent over $F(X)$.
Each may also be multiplied by $X^i$ for $0\le i<L-7tr$, giving
$(r+1)(L-7tr)$ equations independent over $F$. In particular when
$W=r$, $L=mA$, condition (1) for successive indices is precisely
$$
                  m(2t-2-A)-5r-i(t-11)\ge0 .
$$

### Multiplicity at the prize length

For a numerical comparison, take the order-one subspace of the
[rate-one-quarter BLS support](../../../scripts/probes/fourth_order_lists/frobenius_jet.py)
with the following parameters.
$$
\begin{aligned}
 n&=2^{30},&t&=2^{28},&A&=479063278,\\
 m&=78940,&W&=64391,&v&=140584,\\
 h&=185,& L&=37778288956918 .
\end{aligned}
$$
The cap $16652$ on $Y_3$ is vacuous in the order-one subspace, and
the extra bound on twice the $Y_1$ exponent holds since $2W\le155826$.
The products above satisfy $7r=138145\le v$ and $r=19735\le W$.
The kernel dimension over $F$ is at least $13,721,905,713,581,328$,
larger than $mA=37,817,255,165,320$. The margin $M=4,602,300,356,527$
gives $s=17145$ by (1). Even all mixed partial derivatives of order at
most $185$ therefore share $G^{16960}$ by the product rule.

There is also a common factor after [Frobenius compression](frobenius-jet-lists.md).
At the BLS scalar prime $p$, take the **order-one** exponent
$a=\lceil(2(p-1)+1)/(h+1)\rceil$. The integer
$b=\lfloor as/p\rfloor$ equals $184$. Since $G^{pb}$ divides $Q^a$,
write the quotient as a sum $\sum_e Y^e H_e^p$ over an algebraic
closure, with the two components of $e$ below $p$. Here $Y^e$ denotes
the monomial in both jet variables. Uniqueness by exponents modulo $p$
shows that all pieces of $Q^a$ are $G^b H_e$. Coefficient descent by
an $F(X)$-linear functional commutes with multiplication by $G^b$, so
every descended piece still has that factor.

The common-factor conclusion above concerns the order-one subspace.
The next argument treats the larger spaces, with a different conclusion
about their common zero sets.

## A common curve for every order

Use the same $n=4t$, $k=t$, $D=t-1$, domain and received symbols,
and take any order $d\ge1$. In this section assume characteristic
zero or larger than $d$ and the differentiation orders used. Take
all or any subset of the monomials of coarse degree below $L$ and
derivative weight $\sum_{j=1}^d j b_j\le W$. Impose contact at least
$m$ under the backward Taylor substitution at every site.

Over $F(X,Y)$ define
$$
 \psi=-C/B,\qquad \delta=\partial_X+\psi\partial_Y,\qquad
                  \psi_j=\delta^j Y/j!\quad(0\le j\le d).
$$
Here $G=C+B Y_1$ as before. In particular $\psi_0=Y$ and $\psi_1=\psi$.
For any $1\le\mu\le m+1$ with
$$
       (\mu-1)(t-1)\le m(2t-2)-L-10W,                              \tag{2}
$$
**every** kernel member has multiplicity at least $\mu$ at the
generic point $(Y,\psi_1,\ldots,\psi_d)$ of this curve over $F(X)$.
This means that the translated polynomial in $d+1$ jet variables
over $F(X,Y)$ has no terms of total degree below $\mu$.

### Regularity and degree

At a site $a$ put $S=X-a$, $Y=y(a)+SZ$, viewing $Z$ as independent.
Work in the rational function field $F(Z)(S)$ with its order at $S=0$.
We have $B$ of order two and $C+BZ$ of order at least three, hence
$\psi=Z+O(S)$. It follows that
$$
                \delta=\partial_S+\frac{\psi-Z}{S}\partial_Z
$$
preserves the ring of functions regular at $S=0$. All $\psi_j$ are
therefore regular. They also satisfy the contact chart. Indeed
$\delta S=1$, so for $j\ge1$ we have
$\delta^jY=S\delta^j Z+j\delta^{j-1}Z$. Consequently
$$
             \sum_{j=0}^d(-S)^j\psi_j
                =y(a)+(-1)^d S^{d+1}\delta^d Z/d!.
$$
This is the backward Taylor identity with a regular error coordinate.

Put $b=4t+1$. Each $\psi_j$ for $j\ge1$ can be written
$P_j/B^{2j-1}$ with $\deg P_j\le D+(2j-1)b$ for the coarse
grading in $X,Y$. The case $j=1$ is the degree bound for $C$.
For exponent $q=2j-1$, differentiating $P_j/B^q$ gives numerator
$$
 B(B\,\partial_X P_j-C\,\partial_Y P_j)
        -qP_j(B\,\partial_XB-C\,\partial_YB)
$$
over $B^{q+2}$. Since $\deg C\le D+b$, the numerator gains at most
$2b$, and division by $j+1$ has no effect on the bound. This proves
the claim. In any substituted monomial the denominator exponent is
at most $\sum_{j\ge1}(2j-1)b_j\le2W$.

### Mixed partials on the curve

Fix a differentiation order $0\le j<\mu$. We use the
[triangular descent](frobenius-jet-lists.md#1-all-mixed-partials-vanish)
directly at the generic point. To see why it applies, at each site put
$Y_0=y(a)+SU_0$ and $Y_i=U_{i-1}+SU_i$ for $1\le i\le d$.
These coordinates have a regular lift of the $\psi_i$ by the
telescoping identity above, starting with $U_d=\delta^dZ/d!$
and setting $U_{i-1}=\psi_i-SU_i$. Differentiation in $U_i$ acts
as $S\partial_i+\partial_{i+1}$, with $\partial_{d+1}=0$.
Every product of $j$ such operators still has contact at least $m$
on the lift.

For each mixed partial $Q'$ of order $j$, descend on the sum of
its indices from $dj$. All terms other than $S^j Q'$ in the
corresponding product vanish at the generic point by the preceding
steps, since their index sums are larger. Thus $Q'$ evaluated on the
curve has order at least $m-j$ at every site. Clear denominators
to obtain
$$
              R=B^{2W} Q'(X,Y,\psi_1,\ldots,\psi_d).
$$
This polynomial has coarse degree at most $L-1-jD+2Wb$. At every
site $(a,y(a))$ it has ordinary multiplicity at least $m-j+4W$ by
substitution of $Y=y(a)+SZ$. Condition (2) gives
$$
              L-1-jD+2Wb < (m-j+4W)(2t-2).
$$
The two-line bound now proves $R=0$. This completes the descent on
index sums and proves the claimed multiplicity by invertibility
of the relevant factorials.

### From a curve back to a common factor

View $Y$ as a free coordinate. If the total degree of each monomial
in $Y_2,\ldots,Y_d$ is at most $q<\mu$, then every kernel member
is divisible by
$$
                              G^{\mu-q}.                            \tag{3}
$$
Indeed after translating $Y_1,\ldots,Y_d$ by $\psi_1,\ldots,\psi_d$,
each nonzero term must have exponent at least $\mu-q$ in the first
translated variable. Undo the translations and clear denominators by
primitivity of $G$. We may always take $q=\lfloor W/2\rfloor$.

For example at $n=2^{30}$, $k=2^{28}$ use $m=16$, $W=4$,
$A=479063278$, $L=mA$, and any $1\le d\le4$. Then (2) holds
with $\mu=4$ and (3) gives $G^2$ in the whole kernel. The five
products $G^4 U^{4-j} V^j$ still belong and are independent over
$F(X)$. The order-one contact follows in the higher-order charts
by substituting the remaining Taylor terms into the regular error
variable. More generally at any order one may take $W=r\ge d$,
$m=4r$ and $L=mA$ with the same $n,k,A$. The guaranteed $\mu$ is
$1+\lfloor(m(2t-2)-L-10W)/(t-1)\rfloor>\lfloor r/2\rfloor$.
Here the characteristic must exceed the orders used. This gives
arbitrarily many independent equations with a common first-order
factor over suitable fields. When $d>1$ the factor has lower order
than the largest jet, so the conclusion does not refute a claim
specific to a factor involving $Y_d$ at those orders.

### A common surface at the full order-three profile

For the numerical profile above with **all three derivative slots**
allowed, (2) holds for $\mu=17145$. The exponent of $Y_3$ is capped
at $16652$. After fixing $Y$ and translating the three remaining
variables, every surviving monomial has combined degree at least
$17145-16652=493$ in the first two translated variables. Hence the
whole kernel vanishes to order at least $493$ in the normal variables
on the surface
$$
                         (Y,\psi_1,\psi_2,T),
$$
where $Y,T$ are independent over $F(X)$. This argument uses the
actual order-three kernel, irrespective of any common divisor.

The common zero set persists through Frobenius compression. Here is
the precise multiplicity statement. Let $K=F(X)$, let $\mathbf u$
be independent free variables over an algebraic closure of $K$,
and let $c$ remaining variables be translated by rational functions
of $\mathbf u$. Suppose that in the translated variables the normal
order of $Q$ is at least $l$. If
$Q^a=\sum_{e_i<p}\mathbf Y^e H_e^p$, then every piece $H_e$
has normal order at least
$$
                        \left\lceil\frac{al-c(p-1)}p\right\rceil .     \tag{4}
$$
Indeed fix a normal exponent vector $\beta$ with
$p|\beta|+c(p-1)<al$. In the expansion of $Q^a$ all coefficients of
normal exponents $p\beta+\rho$ for $0\le\rho_i<p$ are zero. Translation
on the normal monomials of individual degrees below $p$ is an
invertible triangular matrix over the field of rational functions
in $\mathbf u$. No other normal exponent of the translated $H_e$
can contribute, since these pieces are raised to power $p$. Inverting
the matrix gives, for each original normal remainder, an equation
$\sum_\eta\mathbf u^\eta h_\eta(\mathbf u)^p=0$, where $h_\eta$
are the coefficients at $\beta$ in the translated pieces and $\eta$
ranges over free-coordinate remainders below $p$. Clearing a common
denominator to its $p$-th power separates the monomials by exponents
modulo $p$. Every $h_\eta$ is therefore zero. This proves (4).
The normal translations used here are defined over $K$, so coefficient
descent preserves this vanishing after clearing their denominators.

At the BLS scalar prime and $a=\lceil(4(p-1)+1)/186\rceil$, (4)
gives order at least $366$ on the curve using $c=3,l=17145$, and
at least $9$ on the surface using $c=2,l=493$. In particular these
equations cannot be assumed to cut the jet space down to finitely
many points or even to a curve.

### The actual list has just two members

At this production profile the common surface coexists with a scalar
list of exactly $1,-1$. Indeed $G$ alone has contact three and
$3A>5t$. Every listed polynomial must satisfy $G(X,f,f')=0$ by
degree and root counting. For a nonconstant polynomial of degree
$0<e<t$ the term $4X^{4t+1}f'$ has degree $4t+e$, since the
characteristic exceeds $t$. All remaining terms have degree at most
$\max(2t+2e,5e)<4t+e$. A constant solution must be $1$ or $-1$ by
the coefficient of $X^{2t}$, and both have $2t$ hits. Thus the
obstruction concerns the dimension of the common equations. It
does not exhibit a large list.

## A uniform example at rate one half

Take any field of characteristic zero or greater than $13$ containing
all sixteen distinct sixteenth roots of unity. This includes every
prime field with $p\equiv1\bmod16$. Use the whole subgroup as the
domain, with received symbol $a^{11}$ at $a$. Take
$$
 n=16,\quad k=8,\quad D=7,\quad m=7,\quad W=1,\quad L=74,\quad A=11.
$$
Here $L\le mA$ and $k\ge d+2$. Use **all** monomials $X^xY_0^uY_1^v$
with $v\le1$ and $x+7(u+v)<74$. Impose order at least seven at every
site under the substitution
$$
 X=a+S,\qquad Y_0=a^{11}+SY_1+S^2 E.
$$
The variables $Y_1,E$ remain free.

### Kernel computation

The [integer replay](../../../scripts/probes/fourth_order_lists/kernel_common_factor.py)
contains three explicit integer polynomials $G,U,V$ in sparse
coefficient form. The whole kernel has basis $GU,GV$ over $F$.
The common factor $G$ has a term $X^6Y_0^4Y_1$ with coefficient one.
The two cofactors are independent over $F(X)$, since the coefficient
of $Y_0^3$ in $U$ is $-X^{11}$ and in $V$ it is zero, while the
coefficient of $Y_0^4$ in $V$ is $X^4$. This proves independence
of the original equations and that their gcd involves the highest
variable.

Here is the full verification procedure. Rescale at each site by
$S=aT$, $Y_1=a^{10}Z$, $E=a^9 E'$. A column becomes
$$
 a^{x+11u+10v}(1+T)^x(1+TZ+T^2 E')^u Z^v .
$$
Consequently columns separate into sixteen blocks indexed by the
exponent of $a$ modulo sixteen. Indeed the matrix with entries
$a^j$ for the sixteen sites and $0\le j<16$ is Vandermonde and
invertible. In each block take all coefficients with $T$-degree below
seven. The replay expands the displayed polynomial with binomial
coefficients. It checks orders at least $4,3,3$ for $G,U,V$ over the
integers, then checks the two products directly, including support.
The products occur in blocks $8,12$, respectively.

The per-block column counts and lower bounds for rank are as follows.

| Block | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Columns | 50 | 49 | 48 | 49 | 49 | 48 | 48 | 50 | 51 | 49 | 47 | 49 | 51 | 50 | 48 | 48 |
| Rank | 50 | 49 | 48 | 49 | 49 | 48 | 48 | 50 | 50 | 49 | 47 | 49 | 50 | 50 | 48 | 48 |

To certify the lower bounds, the replay uses fraction-free elimination
in forward and reverse row order on each integer matrix. In each run
the absolute final pivot is the absolute determinant of a minor on
the selected rows and columns. This follows by the bordered-minor
identity, with the empty minor initialized to one and each update
dividing by the preceding pivot. The replay checks each division
is exact. For each block the two final determinants have gcd with
prime divisors only among $2,3,5,7,11,13$. Thus at least one minor
of the stated size survives in every characteristic under consideration.
The total rank is at least $782$ on $784$ columns. The two independent
products prove equality.

### Scope

This example refutes the inference about the kernel. It has an empty
list at $A=11$. Indeed eleven agreements would imply that $X^{11}-f$
divides $X^{16}-1$, where $\deg f<8$. The monic quotient would be
$g=X^5+cX+e$ by comparison of the leading terms. Yet reduction of
$X^{16}-1$ modulo $g$ gives $X(-cX-e)^3-1$, a nonzero remainder of
degree at most four. This leaves open stronger hypotheses involving
a large list, order four, or the specific numerical profiles.

## A nonempty list at rate one quarter

Work over either $\mathbf F_{65537}$ or the BLS12-381 scalar field.
The replay gives $\omega,c$ in each field with $\omega^{16}=-1$ and
$2c^8=1+i$ for $i=\omega^8$. It checks these equations and that
$c$ is off the domain $\langle\omega\rangle$ of size $32$. Use
$$
 k=8,\quad D=7,\quad m=4,\quad W=1,\quad A=15,\quad L=mA=60,\qquad
 y(a)=\frac{a^{16}}{a-c}.
$$
All columns $X^xY_0^uY_1^v$ with $v\le1$ and $x+7(u+v)<60$ are included.
The degree-seven polynomial
$$
                  f=(1+i)\frac{X^8-c^8}{X-c}
$$
agrees at the sixteen sites with $a^8=1$ or $a^8=i$. At those points
$(1+i)(a^8-c^8)$ equals $1$ or $-1$, respectively.

Put $Z=(X-c)Y_0$, $H=(X-c)Y_1+Y_0$ and define
$$
\begin{aligned}
 G_0(X,Z,H)&=XH(4X^{32}-8X^{16}Z-Z^4+6Z^2-1)\\
           &\qquad+32X^{16}(1-Z^2)+16(Z^5-Z),\\
 G&=G_0(X,(X-c)Y_0,(X-c)Y_1+Y_0),\\
 U&=X^{16}-Z,\qquad
 B=\frac{1-Z^2-c^{-16}U}{X-c}.
\end{aligned}
$$
Here $B$ is polynomial since the numerator vanishes at $X=c$. The
whole kernel has basis
$$
           X^j G U\ (0\le j\le2),\qquad X^j G B\ (0\le j\le3).
$$
The $Y_0$-degrees of $U,B$ are one and two, so they are linearly
independent over $F(X)$. This gives seven independent products over
$F$, and two independent equations over $F(X)$. All share $G$ with
nonzero term $4X^{34}Y_1$. In fact the qualifying polynomial above
satisfies the common equation. On its jets, $U$ becomes
$X^{16}-(1+i)(X^8-c^8)$, which is nonzero. Thus $GU=0$ identically
on the jets by the interpolation degree bound, forcing $G=0$ there.

### Verification of the whole kernel

The replay expands the seven products and verifies their membership
and the full constraint matrix rank in each field. For the latter
calculation, move to $(Z,H)$ and multiply every column by $(X-c)^9$
to clear denominators. The inverse substitutions are
$Y_0=Z/(X-c)$ and $Y_1=H/(X-c)-Z/(X-c)^2$. The clearing factor is
a unit in each local ring modulo $S^4$, where $S=X-a$. In the chart
$Y_0=y(a)+SY_1+S^2 E$, the substitution becomes
$$
 Z=a^{16}+S H+S^2 E',\qquad E'=(a-c)E-Y_1.
$$
The affine change from $(Y_1,E)$ to $(H,E')$ has determinant
$(X-c)^2$, also a unit there. It follows that the transformed test is
equivalent to the original Taylor test.

Finally set $S=aT$, $H=a^{15}J$, $E'=a^{14}K$. The transformed
monomial $X^x Z^u H^v$ contributes
$$
 a^{x+16u+15v}(1+T)^x(1+TJ+T^2 K)^u J^v .
$$
Vandermonde inversion on the subgroup again allows grouping rows by
the exponent of $a$ modulo 32. The resulting matrix has $608$ rows,
$516$ columns and rank $509$ by modular elimination. Thus the seven
independent products span the entire kernel.

These examples leave open a gcd argument using a large list, order
four, or additional properties of the specific numerical profiles.
