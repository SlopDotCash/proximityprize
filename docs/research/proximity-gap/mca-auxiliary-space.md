# A space of auxiliary polynomials on 134 fibers

Sometimes the polynomial supplied by an existence argument has just
a little too much degree to prove the desired root bound. In that
case ask how much choice there was. If twenty independent polynomials
all have the same forced zeros, then after the common factor is
removed there must still be room for twenty independent polynomials.
Equivalently, one may spend nineteen dimensions to cancel the top
nineteen coefficients. Here that saving rules out a cubic rational
function by **one match**.

## Theorem

On the BLS scalar grid $\mu_{256m}$, $m=2^{22}$, suppose a polynomial
$Z$ of degree at most $128m$ agrees with arbitrarily chosen constants
$W_y$ on more than
$$
                131m-143360=549310464
$$
sites on some 134 fibers of $Y=X^m$. Then $Z\in K[X^m]$.

For the [two-pole converse](mca-all-pencils.md), this allows
another class of witnesses at $132m+2452$ hits, those having fewer
than **4,340,116 hits outside some 134 nonpole fibers**. Indeed the
other hits, after multiplication by $X-a$, have the indicated
constant values. Include the previous witnesses and also those of
the [136-fiber theorem](mca-near-fibers.md). The first failure
for the union remains **520,091,245 errors**. The assertion on
arbitrary $Z$ has no received-word hypothesis, while this implication
for bad labels still assumes the ordinary presentation of the pair.

## The surviving degrees

Assume $Z$ does not fold. Apply the
[locator reduction](mca-near-fibers.md#recovering-the-locator)
with $134,3,131$ replacing $136,4,132$. The number of discrepancies
is $3m+j$ with $0<j<35m/1024$. The maximum degree of a two-column
minor is again the number of selected fibers, now $3+131=134$.
Thus the same proof gives the descended squarefree locator
$$
 L=A(U^M)P(U)+C(U^M)S(U),\qquad \deg L=3M+b .
$$
Both pairs are coprime and have maximum degrees $3,b$ respectively.
Here $M$ divides $m$, $b/M=j/m$, and $P/S$ has trivial rotation
stabilizer in $\mu_M$. The roots of $L$ are on the grid of
order $256M$. Let $q_y$ count them over $y=U^M$.

Put $t=3M+b$ and $u=\lfloor t/134\rfloor$. Moving one unit from
a larger count to a smaller count decreases the number of ordered
pairs whenever the counts differ by at least two. The rotation
count therefore gives
$$
 u(2t-134(u+1))\le\sum_y q_y(q_y-1)\le2(b-1)(M-1).
$$
Only $(M,b)=(32,1),(64,2),(128,4)$ remain. For each dyadic $M$
the verifier starts at the largest allowed $b$ and stops at the
first failure. Indeed increasing $b$ by one adds $2u$ to the
left side and $2(M-1)$ to the right.

## One sheet per occupied fiber

At $(32,1)$ absorb the linear change of basis and write
$L=U B_0(Y)-A_0(Y)$ with coprime polynomials of degree at most
three. All $97$ roots give distinct solutions of
$$
             Y^{256}=1,\qquad A_0^{32}=YB_0^{32}.
$$
There are at most 96, as follows.

Use the [auxiliary polynomial construction](mca-near-fibers.md#constructing-a-function-that-vanishes-six-times)
with $F=Y^{256}$ and $G=A_0^{32}/(YB_0^{32})$. Let $d$ count the
distinct nonzero roots of $A_0B_0$ over the algebraic closure.
For $d=0$ there is at most one match by oddness of the exponent.
Otherwise take
$$
 h=\lceil d/2\rceil,\qquad N=\lceil31h/2\rceil,\qquad
 \Phi=\sum_{i=0}^1\sum_{j=0}^5 C_{ij}F^iG^j,\qquad \deg C_{ij}<N .
$$
The coefficient map is injective by the
[short-polynomial argument](mca-near-fibers.md#nonvanishing-is-essential).
Indeed one of $A_0,B_0$ has at least $h$ distinct nonzero roots.
If $\Phi=0$ nontrivially, an extreme nonzero coefficient $P+Y^{256}Q$
would be divisible by the 32nd power of a degree-$h$ polynomial
with nonzero constant term. For $P,Q$ both nonzero the derivative
numerator would have degree at most $2(N-1)<31h$, yet be divisible
by the 31st power. When one is zero just count nonzero roots
with multiplicity in the other.

Require the eight reduced Euler derivative identities of orders
zero through seven. By the same recurrence their total cost is
at most $8N+28d$. Thus after clearing by $Y^5B_0^{160}$ we have
a polynomial space of dimension at least $4N-28d>0$ and degree
at most $256+5\cdot97+N-1$. Each element is divisible by the
eighth power of the common match locator. If $t'$ is the number
of matches then
$$
              8t'+4N-28d\le256+5\cdot97+N .
$$
For $1\le d\le6$ this gives $t'\le96$. In the limiting case $d=6$,
$N=47$ and the dimension is at least 20. The bound from a single
polynomial of degree 787 would only have been 98.

## Two sheets and a trace identity

At $(64,2)$ we have $194$ roots and at most two per fiber.
Thus there are at least 60 unordered pairs $x,w$ of distinct
roots with $x^{64}=w^{64}$. Their divided difference equation is
$$
       \gamma xw-\alpha(x+w)-\beta=0.                         \tag{1}
$$
Here $\alpha^2+\beta\gamma\ne0$. Otherwise the nonzero symmetric
bilinear polynomial factors into two proportional linear forms
in the separate variables, or is constant. A finite linear root
would be a common root of $P,S$ by the divided difference identity,
and a nonzero constant allows no pair. If $\alpha=0$ then $xw$
is fixed, so $y^2$ is fixed, giving at most two double fibers.

Group pairs by $\xi=w/x$ up to inversion. There are 31 ordinary
classes and one antipodal class. For fixed $\xi$, substituting
$w=\xi x$ gives a nonzero polynomial of degree at most two by
triviality of the rotation stabilizer. Thus each ordinary class
supplies at most two pairs, and the antipodal class at most one,
since both endpoints occur as first coordinates there.
At least one ordinary class supplies two pairs. This implies
$\beta\gamma\ne0$ and, by the product of the two roots,
$c=-\beta/\gamma\in\mu_{16384}$.

Set $T(v)=2+v+v^{-1}$. Squaring (1) and dividing by
$\gamma^2 c xw$ gives
$$
 T(xw/c)=\lambda T(\xi),\qquad
 \lambda=\frac{\alpha^2}{\gamma^2c}\notin\{0,1\}.
$$
Let $z=7^{(p-1)/16384}$, $d_i=T(z^{256i})$ and
$\mathcal T=T(\mu_{16384})$. The only field-specific certificate
needed is
$$
   \{t\in\mathcal T: t d_j/d_i\in\mathcal T\}=\{0,d_i\}
   \quad\text{for }(i,j)=(1,2),(3,4).
$$
The verifier generates $\mathcal T$ from the recurrence for
$z^i+z^{-i}$ and checks both identities by exact modular arithmetic.
In each of the two disjoint pairs of classes at least one class
is missing, since otherwise $t=\lambda d_i$ violates the certificate.
There are at most $1+2(31-2)=59$ pairs, a contradiction.

## Four sheets and a squared locator

At $(128,4)$ the discrepancy count is 388 and the pair count at
most 762. Write $n_i$ for the number of fibers with $i$ discrepancies.
Then
$$
 \sum_y(q_y-2)(q_y-3)\le14,\quad
 n_4\le7,\qquad n_1+n_2\le 3\cdot134-388+n_4\le21.
$$
Form the [rotation product](mca-near-fibers.md#why-the-cubic-cannot-occur)
$T_*(U)=\prod_{\xi\in\mu_{128}}H(U,\xi U)$ from the divided
difference of $P,S$. Its degree is at most $6\cdot128$.
At a locator root $x$ the $q_{x^{128}}-1$ other discrepancies
on that fiber give separate vanishing factors. Thus in lowest terms
$$
          \frac{T_*}{L^2}=\frac NE,\qquad
          \deg E\le 2n_1+2n_2\le42,\quad \deg N\le34.
$$
With $h_0=H(U,0)$ and $L_0=A(0)P+C(0)S$, rotation invariance gives
$$
                NL_0^2\equiv E h_0^{128}\pmod{U^{128}} .
$$
Here $L_0(0)\ne0$, so the left side is nonzero of degree at most
42. The logarithmic derivative obstruction applies since
$3+42+42<127$. It forces $h_0$ constant. This makes $U$ a member
of the pencil, and the divided difference of $U$ with a quartic
has total degree at most **four**. Hence $\deg T_*\le512$, whereas
the denominator estimate requires $\deg T_*\ge2\cdot388-42=734$.
This excludes the last case.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaNearFibers.lean)
checks the contact lemma, the shifted derivative and power
obstructions, and the dimension arithmetic given the two bounds.
The matrix reduction, rotation count, polynomial-space argument
and trace reduction are written proofs. The
[verifier](../../../scripts/probes/probe_mca_near_fibers.py) checks
the arithmetic, including the two trace identities.

```sh
python3 scripts/probes/probe_mca_near_fibers.py
```
