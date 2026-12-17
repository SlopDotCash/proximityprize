# When every single change makes the list smaller

The list-size objective has strict local maxima that are globally
suboptimal. This already happens at two agreements above the dimension,
on every prize grid in the large prime range. The gap can be certified
even though one proof of it exploits the difference between $p$ and
$p-1$ at field sizes approaching $2^{256}$.

## Why look at the poles?

For $t=k+1$, [one product class](punctured-product-lists.md) attains
the maximum. At $t=k+2$ one might keep the same product and prescribe
the sum as well. That guess has considerable evidence in its favour.
The [block determinant estimate](list-power-descent.md) counts all of
these classes to a relative error below $2^{-2000}$. Moreover, as we
prove below, **every single edit** of the received word of any attainable
class causes a loss.

A product is the value at zero of a polynomial whose roots are the
agreement set, up to sign. Its derivative there gives an inverse sum.
At the opposite end of the polynomial one reads off the ordinary sum.
What happens if the second observation is made at another point? At
any off-grid point the value is a unit. The one missing value in the
alphabet suffices to disprove the guess. To show that this genuinely
coexists with local maximality requires understanding a different
evaluation point, the very site that is edited. It is then the
factorization $1-x^2=(1-x)(1+x)$ that separates the additive and
multiplicative constraints.

We divide differences of locators as in the
[earlier two-anchor work](simultaneous-pole-lists.md) and the same
general idea of testing a received word by deleting sites as in
[punctured product lists](punctured-product-lists.md). The additions
here are the strict comparison with a whole family of centres, the
joint distribution bound on a punctured grid, and the conclusion
about local maxima. These are specific comparisons with the work in
this repository. No priority claim is intended.

## Statements

Throughout, $n=2^{30}\mid p-1$, $p$ prime, $2^{40}<p<2^{256}$,
$G=\mu_n\subset\mathbb F_p$, and $k=n/d$ for $d=2,4,8,16$.
A coset is equivalent by a change of variable. Write $L_W(t)$ for
the number of distinct degree-below-$k$ messages with at least $t$
agreements with the scalar word $W$. Put

$$
 t=k+r,\quad 1\le r\le32,\qquad
 M=\frac{\binom nt}{n p^{r-1}},\qquad
 \epsilon=2^{-2000}.
$$

* **Strict local maxima.** Let $W=A/X^c$ with $A$ monic of degree
  $t$, $1\le c\le r$, and $(-1)^t A(0)\in G$. Then
  $L_W(t)\ge(1-\epsilon)M$. Changing any one symbol to any other
  value gives a word $W'$ with
  $$
  L_{W'}(t)
  \le \left[(1+\epsilon)(1-t/n)+0.00293\,t/n\right]M
  <(1-\epsilon)M.
  \tag{1}
  $$
* **Failure of global maximality.** For $2\le r\le32$, a single
  word with $r$ distinct poles realizes at least
  $\binom nt/[n(p-1)^{r-1}]$ messages. This strictly beats *every*
  $W=A/X^c$ with $A$ monic of degree $k+R$, $r\le R\le32$,
  $1\le c\le R$ and $A(0)\ne0$, as well as the polynomial centres
  of those degrees. Scaling and adding a codeword preserve the count.
* **Moving a single pole.** For $A$ monic of degree $t$ and
  $b\ne0$ outside $G$, the list at $A/(X-b)$ has size less than
  $M/3$, for all $1\le r\le32$. The best pole among these simple
  off-grid poles is at zero.

These are written theorems. The verification section specifies the Lean
boundary. They concern the geometry of the list maximum. They do not
locate the first failure of the prize budget.

## 1. A missing label beats every short Laurent centre

Fix any $r-1$ distinct nonzero $b_i$ outside $G$. Colour each $t$-set
$T$ by the values of $Z_T(X)=\prod_{x\in T}(X-x)$ at zero and all the
$b_i$. There are at most $n(p-1)^{r-1}$ colours. Choose $T_0$ in a
largest class. With $D=X\prod_i(X-b_i)$ take

$$
 W=Z_{T_0}/D,\qquad f_T=(Z_{T_0}-Z_T)/D.
$$

Divisibility holds since $D$ is squarefree and the values agree. The
leading terms cancel, so the quotient has degree below $k$. The
agreement set is exactly $T$. This proves the lower bound, including
distinctness of the codewords, even when the biggest class has size one.

For the upper comparison put $s=R-r$. Every qualifying message at a
Laurent centre has $A-X^cf=HZ_T$ with $H$ monic of degree $s$ and
$H(0)\ne0$. Fix $H$. The high coefficients prescribe the moments
$1,\ldots,R-c$ of $T$, and the low ones prescribe the product and
the moments $-1,\ldots,-(c-1)$. Indeed the leading and reversed
series have invertible constant terms, so division by the corresponding
series for $H$ is unique to the required order. Newton's identities
apply on either side. For $s=0$ the bound is $(1+\epsilon)M$ by the
[product estimate](list-power-descent.md#step-3-also-fixing-a-product).
For $s>0$ there are at most $np^{s-1}$ choices of $H$ since
$H(0)\in(-1)^t A(0)G$. Counting all factorizations therefore gives
the smaller bound $(1+\epsilon)\binom nt/p^r$. The latter also holds
for polynomial centres by the same estimate without a product. Finally
$(p/(p-1))^{r-1}>1+\epsilon$ when $r\ge2$. This is the promised
strict comparison.

## 2. A joint estimate on a punctured grid

Let $D_0=G\setminus\{1\}$. Take a uniform $(t-1)$-subset $S$ of
$D_0$. Prescribe $j$ consecutive positive and $\ell$ consecutive
negative moments starting at $1,-1$, with $j+\ell=r-1$, and prescribe
both $\prod S$ and $Z_S(1)$. We claim that every joint class has
probability at most
$$
 \frac{0.00293}{n^2 p^{r-1}}.                              \tag{2}
$$
The two products need not be independent. Bounding each marginal
separately would not give (2).

### Summing over frequencies without paying for every polynomial

Write $e(u)=\exp(2\pi i u)$ and consider the character on one site
$$
 F(x)=e(P(x)/p)\,\psi(x)\,\chi(1-x),
$$
where $\psi$ is a character of $G$, $\chi$ a character of
$\mathbb F_p^\times$ and $P=\sum_{-\ell\le i\le j,\ i\ne0} c_i X^i$.
As usual, use any integer lifts in the additive phase. Define the cost
$E(F)$ to be the minimum over common rotations of the sum of squared
distances of the phases to the nearest integer. A minimizing rotation
exists by continuity on the circle.

For a fixed $\chi$, at most one pair $(P,\psi)$ costs less than 512.
Otherwise the quotient of the two functions would have cost less than
$4\cdot512$, by subtracting the rotated lifts. The quotient has a
nonprincipal unshifted frequency, which costs at least 16350 by
[the odd-lift determinant](list-power-descent.md#step-3-also-fixing-a-product).
Indeed $16384\cdot1023/1024-1/4>16350$ and deleting one site loses
at most $1/4$ at every rotation.

Uniqueness alone leaves a large sum of errors. Put
$\lambda=(t-1)/(n-1)$, $\alpha=\lambda(1-\lambda)\ge0.0585$ and
$s_u=\sin^2(\pi u)$. For each site of phase $u$, including a common
rotation, the Bernoulli modulus satisfies

$$
 \sqrt{1-4\alpha s_u}
 \le 1-2\alpha s_u
 \le \underbrace{(1-\tfrac32\alpha s_u)}_{J(u)}
          \exp(-2\alpha\|u\|^2).
$$

For the second inequality divide by $J(u)$, use $1-v\le e^{-v}$ and
$s_u\ge4\|u\|^2$. The crucial feature of $J$ is that its only Fourier
coefficients are $1-3\alpha/4$ at zero and $3\alpha/8$ at each of
$\pm1$. All are nonnegative. Expand the product of these factors and
sum over $(P,\psi)$. Orthogonality kills some terms. In every surviving
term the external phases from $\chi$ and from the rotation have modulus
one. The triangle inequality therefore bounds this sum by the same sum
at the trivial $\chi$ and zero rotation. There, the principal term is
one and every other product is at most $\exp(-6\alpha\cdot16350)$.

Thus at each rotation the sum of Bernoulli moduli for $E(F)\ge512$ is
at most
$$
 e^{-2\alpha\cdot512}
 (1+np^{31}e^{-6\alpha\cdot16350}) < 2^{-84}.
$$
Here $e^{0.7}>2$, $6\alpha\cdot16350>0.7\cdot8198$, and
$2\alpha\cdot512>0.7\cdot85$. Extracting the cardinality by the
[finite rotation average](list-power-descent.md#step-2-exact-cardinality-and-fourier-inversion)
and dividing by its probability costs at most $n$. Consequently
the sum over these frequencies of the absolute conditional character
averages is less than $2^{-54}$ for each $\chi$.

### Doubling forces the additive polynomial to vanish

Suppose $E(F)<512$. For $x\in G\setminus\{1,-1\}$ the following
identity holds.
$$
 \frac{F(x)F(-x)}{F(x^2)}
 =\psi(-1)e(Q(x^2)/p),\qquad
 Q(Y)=2\sum_{i\ne0}c_{2i}Y^i-P(Y).
$$
Coefficients outside the chosen interval are zero. The factor
$\chi(1-x)$ has disappeared because $(1-x)(1+x)=1-x^2$.
The cost of the right hand side on this domain is less than
$3(512+512+2\cdot512)=6144$ by Cauchy–Schwarz and the at-most-two
preimages under squaring. Restoring both sites costs at most $1/2$.
If $P\ne0$, an active exponent of largest absolute value has coefficient
$-c_i\ne0$ in $Q$. The additive block argument gives cost at least
16384 for $Q(x^2)$. The additional factor of two in the exponents
just adds one level to the initial dyadic division and one doubling
of the repetition count. This contradiction proves $P=0$.

### The price of a nearly constant shifted character

Fix any $v\in G$ with $v^2\ne1$. For a low-cost frequency, compare
$F(vx)$ and $F(x)$ on $S_v=G\setminus\{1,v^{-1}\}$. The ordinary
product twist becomes the constant $\psi(v)$. The squared differences
of the rotated phase lifts sum to at most $4\cdot512$. Using
$\cos u\ge1-u^2/2$ gives

$$
 \left|\frac1n\sum_{x\in S_v}\chi(h_v(x))\right|
 \ge\beta=1-\frac{2+80\cdot512}{n},\qquad
 h_v(x)=\frac{1-vx}{1-x}.
$$

For $z\ne0$ let $m_z$ count ordered pairs from $S_v$ with
$h_v(x)h_v(y)=z$. This determines the second coordinate uniquely
from the first since $h_v$ is injective. Its graph is
$$
 (z-v)x+(1-z)=y\big((z-v^2)x-(z-v)\big).
$$
The determinant is $-z(v-1)^2\ne0$. Both off-diagonal entries cannot
vanish since $v^2\ne1$. The diagonal entries vanish exactly at $z=v$.
Thus the [graded Möbius estimate](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean)
gives $m_z\le3143679$ except at $v$, where $m_v\le n$. As
$\sum m_z\le n^2$, orthogonality gives
$$
 \mathbb E_\chi\left|\frac1n\sum_{x\in S_v}\chi(h_v(x))\right|^4
 =n^{-4}\sum_z m_z^2\le3143680/n^2.
$$
At most a fraction $3143680/(n^2\beta^4)$ of the shifted characters
can admit any low-cost frequency. Each admits at most one, and its
conditional average has modulus at most one. Inverting the characters
of both products and the moments proves (2), since
$$
 \frac{1}{n p^{r-1}}\left(\frac{3143680}{n^2\beta^4}+2^{-54}\right)
 <\frac{0.00293}{n^2 p^{r-1}}.
$$
The same result holds with the puncture at any $b\in G$ and the
shifted product $Z_S(b)$, by scaling.

## 3. From the puncture to the edited list

Changing the value at $b$ by $\delta\ne0$ leaves two possibilities.

If the message misses $b$ it needs $t$ ordinary hits. Then
$A-X^cf=Z_T$ with $T\subseteq G\setminus\{b\}$. The product estimate
on this punctured grid gives at most
$(1+\epsilon)\binom{n-1}t/(np^{r-1})$ possibilities. For clarity,
$\lambda=t/(n-1)$ still satisfies $\lambda(1-\lambda)\ge15/256$,
and the odd-lift cost after puncturing is at least $16368-1/4$.
The Bernoulli exponent is therefore greater than 7671. Conditioning
and inversion cost at most $n^2p^{31}$, preserving the error claimed.

If the message hits $b$, select $t-1$ other hits $S$. We have
$$
 A-X^cf=(X-a)Z_S,\qquad
 a\prod S=(-1)^tA(0),\qquad
 (b-a)Z_S(b)=-b^c\delta .
$$
In particular $a\ne0,b$ and there are at most $n$ choices for $a$.
For each such choice the two products are prescribed. Subtracting the
contributions of $a$ to the $r-c$ positive and $c-1$ negative moments
also prescribes exactly the additive statistics in (2). Each admissible
pair $(a,S)$ determines at most one message. A repeated root or extra
agreement is harmless in this upper bound. We obtain at most
$0.00293\binom{n-1}{t-1}/(np^{r-1})$ messages. Adding gives (1).

There are even local maxima of different parity. At $r=2$ take
$A=X^t+g$, $c=1$, $g\in G$. Then $t$ is even and the list size is
the number of $t$-sets with sum zero and product $g$. Modulo two only
the sets fixed under negation matter. These are unions of antipodal
pairs, whose products range once over $G^2$. For $g\notin G^2$ the
count is even. For $g\in G^2$ it has the parity of
$\binom{n/2}{t/2}/(n/2)$, since $t/2$ is odd and rotating the pair
products acts transitively on product labels. This integer is odd.
Indeed multiplying it by $t/2$ yields $\binom{n/2-1}{t/2-1}$, odd by
the expansion of $(1+X)^{n/2-1}$ in characteristic two.

## 4. A pole away from the grid

For $W=A/(X-b)$ with $b\ne0$ outside $G$, a message at $t$ hits gives
$A-(X-b)f=Z_T$. Thus the first $r-1$ moments and $Z_T(b)$ are
prescribed. The converse follows by leading coefficients and
divisibility, and $A(b)=0$ just gives an empty list.

Repeat the frequency argument with $F(x)=e(P(x)/p)\chi(b-x)$ on
the whole grid. There is no $\psi$ and only positive moments occur.
The high-cost sum per character is below $2^{-53}$ after conditioning,
using $n+1<2n$. At most one polynomial is left per character.
The doubling identity is no longer available, since squaring can
move the pole. Instead group the sites into the fibres $x^{32}=y$.
Each positive exponent through 31 sums to zero there and
$\prod_{x^{32}=y}(b-x)=b^{32}-y$. Put $N=n/32$, $B=b^{32}$,
$H=\mu_N$. For a low-cost frequency, summing the rotated lifts
on each fibre gives squared sum over $H$ below $32\cdot512$ by
Cauchy–Schwarz. In particular
$$
 \left|N^{-1}\sum_{y\in H}\chi(B-y)\right|
 >1-20\cdot32\cdot512/N>0.99.
$$
Here $B\ne0$ and $B\notin H$. The equation
$(B-y)(B-y')=z$ for $z\ne0$ gives
$By+z-B^2=y'(y-B)$ with determinant $-z$. Neither exceptional
Möbius form occurs. Apply the same module's
$\mathrm{cubic\_graph\_graded}$ with $u=322$. We have
$u^3\le N$ and $u^2-1+N(u-1)<2^{40}$, so at most $3N/u$
ordered pairs have any one product. As before, the normalized fourth
moment is at most $3/(uN)$. Inverting now bounds the class probability
by
$$
 p^{-(r-1)}\left(2^{-53}+\frac{3}{322 N\,(0.99)^4}\right)
 < \frac{1}{3n p^{r-1}}.
$$

## 5. Two opposite edits and an averaging argument

For $c=1$ or $c=r$, even editing both $b$ and $-b$ to arbitrary new
values strictly decreases the list in (1). Assume both edits are
nonzero and normalize the sites to $1,-1$. The point of this argument
is that the two shifted products may be strongly correlated. It is
enough to find a symmetry of their joint distribution.

Write $S$ for a uniform $(t-2)$-set on $G\setminus\{1,-1\}$ and put
$D=Z_S(0)$, $U=Z_S(1)$, $V=Z_S(-1)$. To hit both edits the residual
must be $H Z_S$ for a monic quadratic $H=X^2+lX+q$. Its values obey
$$
 q=C/D,\qquad H(1)=E/U,\qquad H(-1)=F/V
$$
for nonzero constants $C,E,F$ determined by the word. These conditions
are equivalent to
$$
 E/U+F/V=2(1+C/D)
 \tag{3}
$$
and then $H$ is unique, since $p$ is odd. Each such $H$ prescribes
$r-1$ moments of $S$, all positive or all negative, as in section 1.
There are at most $np$ possible $H$ because $D\in G$.

Take the joint distribution of the moments and $(D,U,V)$. Average it
over independent uniform translations of the moment vector and over
the action
$$
 (D,U,V)\longmapsto (Dz^2,Uz,Vz),\qquad z\in G .
$$
In this averaged law (3) holds for at most two choices of $z$, since
$2z^2-(E/U+F/V)z+2C/D=0$. Conditional on the products, each vector
of prescribed moments has probability $p^{1-r}$. The averaged
probability of compatibility is therefore at most $2/(np^{r-1})$.

Here is why averaging costs little. A single-site frequency now has form
$$
 f(x)=e(P(x)/p)\,\psi(x)\,\chi_+(1-x)\,\chi_-(-1-x)
$$
up to constants. The quotient $f(x)/f(1/x)$ has polynomial part
$P(x)-P(1/x)$ and ordinary character $\psi^2(\chi_+\chi_-)|_G$,
again up to a constant. A frequency removed by averaging has either
$P\ne0$ or this ordinary character nontrivial. Since the exponents are
one-sided, the quotient then has nonprincipal unshifted frequency.
The determinant argument with $m=16384$ and at most 32 active odd modes
gives cost at least $8192\cdot1023/1024-1/2>8180$ for the quotient.
Inversion permutes the remaining sites, so such an $f$ has cost above
2045.

For fixed $\chi_+,\chi_-$ at most one pair $(P,\psi)$ has cost below
4000, since the unshifted separation is still above 16350. If removed,
this single term has Bernoulli modulus at most $e^{-8\alpha\cdot2045}$.
Section 2's positive majorant bounds the sum for costs at least 4000 by
$2e^{-2\alpha\cdot4000}$. Here $\lambda=(t-2)/(n-2)$ still gives
$\alpha\ge0.0585$. Thus after conditioning the sum of absolute
averages for removed terms per shifted-character pair is below
$2^{-630}$. By Fourier inversion the pointwise change of the law
is at most $2^{-630}/(np^{r-1})$. Each candidate $H$ specifies exactly
one joint label. Summing over at most $np$ labels proves a bound
$(2+2^{-340})/(np^{r-1})$ in the original distribution.

With exactly one edited hit, the one-puncture estimate applies with a
further site removed. In the doubling step restore at most four sites
at a cost of at most one. In the correlation bound replace the 2 in
$\beta$ by 4. The numerical bound $0.00293$ still holds. With no edited
hit the ordinary product estimate loses at most $1/2$ in phase cost
and retains the same error. Consequently the edited list divided by
$M$ is at most
$$
 \frac{(1+\epsilon)\binom{n-2}t+
   2(0.00293)\binom{n-2}{t-1}+
   (2+2^{-340})\binom{n-2}{t-2}}{\binom nt}<1-\epsilon.
$$
For the strict inequality, subtract the numerator from Vandermonde's
expansion for $(1-\epsilon)\binom nt$ and use
$\binom{n-2}{t-2}/\binom{n-2}{t-1}=(t-1)/(n-t)<1.001$
and $\binom{n-2}{t}/\binom{n-2}{t-1}<16$.

Interior pole orders allow invariant frequencies such as $X+X^{-1}$.
For two arbitrary sites the inversion interchanges the shifted
characters instead of cancelling them. Neither extension follows from
this proof.

## 6. Two arbitrary edits at shorter moment lengths

There is also a result for non-antipodal sites. Let $1,a$ be the two
edited points after scaling, $a\ne1$. Put $s=r-1$ and let $d$ be the
multiplicative order of $a$. The strict loss holds under the following
conditions.

* At all four rates take $s\le8$. At rate $1/8$ one may take
  $s\le15$, and at rates $1/2,1/4$ one may take $s\le31$.
* Within those ranges take either endpoint $c=1,r$ for **any** $a$.
  Interior depths are also allowed if $d>4\min(c-1,r-c)$.

Here and below the second condition is imposed together with the first.
The method has two parts. A relation involving eight evaluations makes
the additive constraints independent of the products up to a small
absolute error. An involution on the sites then controls the remaining
product equation.

### An eight-factor cancellation

Use the domain $G\setminus\{1,a\}$. Let
$$
 f(x)=e(P(x)/p)\psi(x)\chi_1(1-x)\chi_2(1-x/a),\quad
 I(x)=f(a/x),\quad y=x^2.
$$
Use the squared chord distance
$K(f)=\min_{|w|=1}\sum_x |f(x)-w|^2$. Take the following thresholds.

| Maximum $s$ | Lower bound on $\alpha$ | Threshold $K_0$ | Block parameter $m$ |
|---:|---:|---:|---:|
| 8 | 0.0585 | 9000 | 4096 |
| 15 | 0.109 | 4300 | 8192 |
| 31 | 0.18 | 2600 | 16384 |

Here $\alpha=\lambda(1-\lambda)$ with $\lambda=(t-2)/(n-2)$.
We prove that $K(f)<K_0$ forces $P=0$ in the stated cases.

For later use the pure additive cost on a full grid of size $N$ has
the **chord** lower bound $4N/m$ whenever the dyadic block argument
applies with $p^{2h}\le2^m$. Indeed, for two phases whose difference
has nearest representative $u$, the sum of squared distances to a
common unit complex number is at least $4(1-\cos(\pi u))\ge16u^2$.
The last inequality follows by concavity of sine on $[0,\pi/4]$.
Use the nearest representative for each paired difference in the
integer norm argument. It still has exactly the required reduction
modulo $p$, so each block has $\sum u^2\ge1/2$. This gives the claimed
bound, including the repetition count.

Consider the function of $x$
$$
 \frac{f(x)f(-x)I(y/a)f(y/a^3)}
 {f(x/a)f(-x/a)f(y)I(y/a^2)}.                            \tag{4}
$$
It is a constant times a pure additive phase $e(Q(y)/p)$. To check
this, write $T$ for translation of the argument $y\mapsto y/a$.
A monomial $T^j$ in the following bookkeeping represents the factor
$1-y/a^j$, and addition of exponents means multiplication of factors.
The first four unsquared arguments contribute exponents
$(1-T^2,T^2-T^4)$ to the two shifted characters. The function $I$
exchanges the two characters up to ordinary characters and constants,
and every ordinary twist cancels up to constants in the ratios. Now
$$
 (1-T^3)(1,T)+(T^2-T)(T,1)=(1-T^2,T^2-T^4).
$$
Consequently
$$
 Q(y)=2\sum_i c_{2i}(1-a^{-2i})y^i
 -(1-T^3)P(y)-(T^2-T)P(a/y).
$$

The chord cost on the full grid of the resulting additive phase is
at most $96K(f)+96$. Indeed a product of eight unit numbers differs
from the product of their reference values by at most the sum of
the eight discrepancies. Squaring costs a factor eight, and the
four bijective inputs and four at-most-two-to-one inputs contribute
at most $12K(f)$. At most 24 omitted sites cost at most four each.
A nonzero $Q$ would have exponents in $[-s,s]$ with at most
$2\lceil s/2\rceil$ active odd ones after the initial dyadic division,
also when composed with squaring. For all rows of the table
$96K_0+96<4n/m$, so $Q=0$.

Now suppose there is an active exponent not divisible by $d$, and
take the largest absolute value $i$ of such an exponent. At $i,-i$
the terms from $2i,-2i$ vanish by maximality or by the factor
$1-a^{-2i}$. Put $z=a^{-i}$. If only one sign occurs at $i$, the
opposite equation forces $z^2-z=0$ or $z^{-2}-z^{-1}=0$, impossible.
If both signs occur then $i\le\min(c-1,r-c)$. The diagonal entries
of the two-by-two system are $1-z^3,1-z^{-3}$, and the product of
its off-diagonal entries is $(z^2-z)(z^{-2}-z^{-1})$. The determinant
is $z+z^{-1}-z^3-z^{-3}$, nonzero because $d>4i$ implies $z^4\ne1$.
This excludes such an index.

Hence if $P\ne0$, then $d\le s$ and all exponents are multiples of
$d$. These exponents must be one-sided since $d>\min(c-1,r-c)$.
Multiply $f$ on the orbits of
$\langle a\rangle$. On $Y=x^d$ this leaves a single shifted
character at 1, an ordinary character and polynomial
$P_0(Y)=d\sum_i c_{di}Y^i$. Indeed both shifted products are $1-Y$,
and the product of the original sites is a constant times $Y$. The
chord cost on $\mu_{n/d}\setminus\{1\}$ is at most $dK(f)$ by
Cauchy–Schwarz. Apply the three-factor doubling identity of section 2
there. The resulting nonzero additive polynomial composed with squaring
has full chord cost at most $12dK_0+8$, accounting for two omitted
points. Use block parameter $m'=512\lceil\lfloor s_{\max}/d\rfloor/2\rceil$,
where $s_{\max}=8,15$ or 31 is the row limit. For all powers of two
$2\le d\le s_{\max}$, $12dK_0+8<4(n/d)/m'$. This contradiction
finishes the claim.

### Separate the moments

For fixed shifted characters, remove all terms with $P\ne0$ from
Fourier inversion. In the angular cost of section 2 there is at most
one term below 4000. If removed, its Bernoulli product has modulus
at most $e^{-\alpha K_0/2}$ by the squared chord formula. All higher
angular costs together contribute at most $2e^{-8000\alpha}$ by the
positive majorant. After conditioning, the removed sum for each pair
of shifted characters is below $2^{-303}$, since
$\alpha K_0/2\ge234$ and $n=2^{30}$.

Write $U=Z_S(1)$, $V=Z_S(a)$, $q=A(0)/Z_S(0)$, and let $E_1,E_a$
be the two nonzero prescribed values of $HZ_S$ at the edits.
Eliminating the linear coefficient of $H=X^2+lX+q$ gives
$$
 E_a/V-aE_1/U=(a-1)(a-q).                                 \tag{5}
$$
Again each compatible label triple determines one $H$ and each $H$
prescribes one label triple and one vector of moments. Thus the
probability of both-hit compatibility is at most
$$
 p^{-s}\Pr[(5)] + \frac{np\,2^{-303}}{np^s}.
$$
Indeed keeping just $P=0$ replaces the moment distribution by an
independent uniform one, and the error per label in Fourier inversion
is at most $2^{-303}/(np^s)$. There are at most $np$ candidate
quadratics. This accounts for the field-size loss before bounding
the product event.

### Pair the remaining sites

On $q\ne a$, pair the sites by $x\leftrightarrow a/x$. Expose the
membership of at most two fixed points, the pairs with exactly one
selected member, and the orientation of each such choice. The total
size fixes the number of full pairs. Each full pair contributes $a$
to $Z_S(0)$ and contributes $g(x),ag(x)$ to $U,V$, where
$g(x)=(1-x)(1-a/x)$. Hence $q$ and $V/U$ are fixed by this exposure,
and (5) requires one value of the product of the full-pair $g$'s.
These $g$'s are distinct across pairs, since $g(x)$ determines
$x+a/x$.

There are $m_0\ge(n-4)/2$ nonfixed pairs before exposure. By
orthogonality the fraction of characters with absolute average on
their $g$'s greater than $0.999$ is at most $1/(0.999^2 m_0)$.
Every such character contributes at most one to the conditional
average. For all others we can bound the absolute contribution
**after averaging over the exposure** by
$$
 n\exp(-0.001\alpha^2 m_0).
$$
To see this, sample by Bernoulli selection and project onto fixed
cardinality. At each rotation the two singleton options cost a total
$2\alpha$ by the triangle inequality, since the prescribed product
depends on their orientations. The other options together cost
$|b+c e^{iu}|$ for $b=(1-\lambda)^2$, $c=\lambda^2$, with $e^{iu}$
the character at $g$ times the common rotation for a pair. This is at
most $b+c-bc(1-\cos u)/(b+c)$. Thus the factor including singleton
terms is at most $\exp(-\alpha^2(1-\cos u))$. The fixed-point options
cost at most one. Formally one sums first over full and empty choices
for each fixed singleton pattern, retaining its target phase at the
desired cardinality, and then uses the triangle inequality on the
patterns. The target can be set arbitrarily on impossible patterns.
Multiplication and conditioning give the displayed estimate. This
bounds $\Pr[(5),q\ne a]$ by $2.005/n$.

If $q=a$, (5) prescribes $V/U$. This is a shifted fractional linear
product, since $(a-x)/(1-x)=a h_{1/a}(x)$. For $a\ne-1$ the same
fourth-moment bound as in section 2 gives a fraction at most
$3143680/(n^2\cdot0.999^4)$ of characters whose sums have modulus
above $0.999n$. For all others the Bernoulli estimate gives at most
$n\exp(-\alpha(0.001n-2))$ after conditioning. Hence this case costs
less than $0.003/n$. The case $a=-1$ needed in the statement was
already proved in section 5.

It follows that the two-hit contribution is at most
$2.01\binom{n-2}{t-2}/(np^s)$. The zero- and one-hit bounds from
section 5 still apply. In the doubling step for one hit at most six
sites need restoration, which leaves the contradiction intact. Thus
replacing $2+2^{-340}$ by $2.01$ in the final comparison there still
gives strict loss. This proves the two-edit claim.

The order restriction is real for this identity. At $d=4$, take
$P=X+aX^{-1}$. The two terms of $Q$ at orders $1,-1$ both vanish.
The example refutes the inference from $Q=0$ to $P=0$ in general.
It says nothing about whether the original mixed frequency has small
cost.

## 7. What this rules out

Even an exact one-symbol optimization oracle can stop at a suboptimal
word. This is an obstruction to using local optimality as the missing
inverse theorem. It also shows the difference between two questions
about poles. Moving the only pole away from zero costs a constant
factor. Keeping the pole at zero and adding a second distinct pole
already beats the two-coefficient product construction.

The additive estimate still needs a short interval of exponents. At
the open grand-list thresholds the surplus is measured in millions
of sites. Moreover an arbitrary received word need not admit a short
rational expression. The [first-failure bounds](grand-list-experiments.md)
are unchanged.
## 8. Verification boundary

[**ListSplitPoles**](../../../ArkLib/Research/ProximityGap/Frontier/ListSplitPoles.lean)
proves the lower bound of section 1 for the actual scalar
Reed–Solomon list size in ArkLib. The theorem
$\mathrm{coset\_list}$ takes an injective evaluation map on $n$ points
whose $n$th powers all equal the same nonzero constant. It assumes
$k,r>0$, $k+r\le n$ and field size at least $n+r$. It constructs
enough poles, bounds the labels and gives an integer $L$ with
$\binom n{k+r}\le n(p-1)^{r-1}L$ and $L\le\Lambda$ at the stated
closed radius. No distribution assumption is used.

[**ListPoleSeparation**](../../../ArkLib/Research/ProximityGap/Frontier/ListPoleSeparation.lean)
proves the product graph and collision count used in section 2 for an
injective regular restriction of $x\mapsto(B-vx)/(B-x)$.
Its theorem $\mathrm{fixed\_modes}$ proves the coefficient descent
in section 6 from the two scalar equations obtained by setting $Q=0$.
The [earlier three Lean modules](list-power-descent.md#4-verification-boundary-and-reproduction)
supply parts of the moment proofs. The full distribution estimates,
the local and global comparisons, and the extensions to two edits
remain written proofs.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ListSplitPoles.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ListPoleSeparation.lean
python3 scripts/probes/probe_list_power_descent.py
~~~

The [probe](../../../scripts/probes/probe_list_power_descent.py)
checks the constants by rational arithmetic, constructs the actual
messages for the largest split class on grids of size 8 and 16 in
$\mathbb F_{97}$, and tests the parity and exceptional product
identities. It also checks all choices of the second edit on the
order-64 grid in $\mathbb F_{193}$, including 60,180 monomial tests
of (4). These are checks on the calculations and examples. The proof
for $n=2^{30}$ does not use extrapolation from these samples.
