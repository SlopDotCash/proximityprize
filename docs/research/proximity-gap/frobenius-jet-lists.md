# Compressing jet equations at every candidate simultaneously

The [shorter incidence argument](pinned-incidence.md) improves all eight bounds below.

## Strategy

A derivative interpolant has two jobs. It must pass many local tests,
and it must have few polynomial solutions with enough agreements.
Making it larger helps with the first job. It quickly ruins the second.
The [repeated last derivative](repeated-derivative-lists.md) argument
controls a factor carrying a regular solution, but even the singular
part of its estimate still contains the fourth power of the original
degree.

Here is a way to make the two degrees quite different. At a fixed
number of differentiations, the chain rule gives a triangular system
for *all* mixed partial derivatives evaluated along a candidate. The
diagonal entries are units times the same power of the distance to
the site. This implies high multiplicity in the full space of jets
over the function field. In characteristic $p$ we can then take
Frobenius coefficients of a power of the interpolant. These coefficients
give much smaller equations, each containing the whole list.

The multiplicity argument is related to the
[Waldschmidt–Skoda bound and symbolic power containments](https://szpond.up.krakow.pl/OBERWOLFACH2018.pdf#page=20).
We give the direct argument including arbitrary jet weights and descent
to an imperfect field. The important distinction for counting is
between two kinds of factors of a **small** equation. If such a factor
occurs often in the original equation it must be very small. Otherwise
a second equation cuts its regular solutions in one lower dimension.
This allows the original equation to be large even on the latter
branches. The use of all the mixed partials and the two different
equations is the proposed improvement here. No priority claim is needed.

## 1. All mixed partials vanish

Let $f$ be a polynomial of degree at most $D=k-1$ over a field $F$,
and let $j_d f$ denote its first $d+1$ Hasse jets, starting at order
zero. Take $A\ge k$ distinct agreements with a received word. Let
$0\le h<m$. Assume that $Q(X,Y_0,\ldots,Y_d)$ has monomials of
$X$-degree plus $D$ times total jet degree strictly below $L$, with
$$
                       L+h(A-D)\le m A.
$$
At every received point $(x,y)$ assume order at least $m$ in $T=X-x$
after substituting
$$
 Y_0=y+\sum_{i=1}^d(-1)^{i+1}T^iY_i+(-1)^dT^{d+1}Z.
$$
The sign on $Z$ is immaterial. Equivalently we may use
$$
             Y_0=y+T U_0,\qquad Y_i=U_{i-1}+T U_i\quad(1\le i\le d).
$$
Indeed this implies the previous formula with $Z=U_d$, and
$U_d=Z,\ U_{i-1}=Y_i-TU_i$ is a polynomial inverse on the free
coordinates. At any hit it admits the specialization $Y_i=f^{[i]}(x+T)$
because Taylor expansion back to $x$ makes the numerator defining $Z$
divisible by $T^{d+1}$.

Write $\partial_i=\partial/\partial Y_i$ and $\partial_{d+1}=0$.
Differentiation in $U_i$ is $T\partial_i+\partial_{i+1}$. Any product
of these operators still has order at least $m$ after substitution.
For fixed $0\le j\le h$, descend on the sum of the $j$ indices, starting
at $dj$. In a product of $j$ operators, every term besides
$T^j\partial_{i_1}\cdots\partial_{i_j}$ is zero on the actual jets by
the previous steps or contains $\partial_{d+1}$. Thus the indicated
mixed partial evaluated on the jets has multiplicity at least $m-j$
at every chosen hit. Its degree is strictly below
$L-jD\le (m-j)A$. Root counting proves it is identically zero, completing
the descent. No individual cost of $d+1$ is needed for $\partial_0$.

For $p=\operatorname{char}F>h$ this proves that $Q$ over $K=F(X)$
has order at least $l=h+1$ at **every** $K$-point $j_d f$ of the list.
Indeed all coefficients below degree $l$ in the expansion about that
point are the indicated partials divided by invertible factorials.

## 2. Frobenius coefficients over the function field

For any nonzero polynomial $Q\in K[Y_0,\ldots,Y_d]$, set
$$
        a=\left\lceil\frac{(d+1)(p-1)+1}{l}\right\rceil .
$$
Over an algebraic closure write
$$
     Q^a=\sum_{0\le r_i<p}Y^r H_r(Y)^p.
$$
Divide each exponent by $p$ with remainder and take $p$th roots of
coefficients to obtain this identity. At a point $z$ of multiplicity
at least $l$, the translated power has order at least $al>(d+1)(p-1)$.
Consequently it is zero modulo all the $(Y_i-z_i)^p$ together.
In this quotient every $H_r(Y)^p$ is the constant $H_r(z)^p$,
and the monomials $Y^r$ in the display are a basis by separate monic
division in each variable. Hence **every** $H_r(z)$ is zero.

Pick any nonzero piece. Apply a $K$-linear functional on the algebraic
closure to its coefficients that is nonzero on at least one of them.
This gives a nonzero $H$ over $K$ with the same vanishing on all the
$K$-points under consideration. If $Q$ has degree at most $B$ in any
system of nonnegative integral weights, then $H$ has degree at most
$\lfloor a B/p\rfloor$ for those weights, simultaneously. This follows
monomial by monomial, since $p$ times an exponent of $H$ is coordinatewise
bounded by an exponent of $Q^a$. When $l B < p$, the bound is at most
$\lfloor(d+1)B/l\rfloor$. Indeed
$aB/p< (d+1)B/l+1/l$, and consecutive possible values of the first
term differ by a multiple of $1/l$.

## 3. Charging the factors at order three

Use $d=3$. Write $v,W$ for the total and derivative degree bounds on
$Q$, the latter giving weight $i$ to $Y_i$. Assume $p$ exceeds
$l\max(v,W)$, $k$, $h$, $4v$, and the weights used below, with $k\ge5$.
Let $u>0,b\ge0$ be integers. Define
$$
\begin{aligned}
 v_0&=\lfloor4v/l\rfloor,& W_0&=\lfloor4W/l\rfloor,\\
 w_i&=u+ib,& M&=\prod_{i=0}^3 w_i,\\
 J&=uv+bW,& U&=uv_0+bW_0,\\
 J_*&=u\lfloor v/l\rfloor+b\lfloor W/l\rfloor,&
 P_s&=\prod_{i=1}^s\frac{n-k+i}{A-k+i},\\
 E&=w_3+k(b+J_*-w_3),& B&=w_3+k(b+2(U-w_3)),\\
 B_0&=1+2k(v_0-1).
\end{aligned}
$$
Assume $J_*\ge w_3$ and $v_0\ge1$. The list size is at most
$$
\begin{aligned}
 &\frac{J_* E^2(E+3k(J_*+b))P_3}{M}\\
 &+\frac{U J B^2P_2}{M}\\
 &+\frac{U^2(B^2P_2+UBP_1+U^2)}{M}\\
 &+v_0 B_0^2P_2+v_0^2 B_0P_1+v_0^3+v_0(v_0+1)B_0P_1.             \tag{1}
\end{aligned}
$$

To prove (1), factor the small polynomial $H$ from Section 2 over
$K$. Its total and derivative degrees are at most $v_0,W_0$.
Let $R$ be the product of its distinct irreducible factors involving
$Y_3$. The product of all other distinct factors and the leading
coefficient of $R$ in $Y_3$ is a nonzero polynomial of order at most
two and degree at most $v_0$. Its solutions cost at most the fourth
line by [the lower-order count](repeated-derivative-lists.md#3-the-three-contributions-to-the-list).
Remove those solutions. If $R=1$ we are done. For the rest, solutions
singular on $R$ cost at most the third line by the
[singular stratum estimate](repeated-derivative-lists.md#2-a-bound-for-the-singular-set)
at weighted degree $U$. This takes care of all intersections between
distinct factors of $R$.

On the remaining solutions there is a unique vanishing factor $G$ of
$R$ and its last partial is nonzero. Write $r$ for its multiplicity
in **$Q$**, possibly zero.

* If $r\ge l$, the product of these distinct factors has total and
  derivative degrees at most $\lfloor v/l\rfloor,\lfloor W/l\rfloor$.
  This uses additivity of the two degrees under multiplication.
  Every solution under consideration on these factors is regular for
  their product. The [extended chart](extended-taylor-chart.md#the-graph-degree)
  at weighted degree $J_*$ gives the first line.
* If $r<l$, then $Q/G^r$ must vanish on the solution because $G$ has
  order one there and $Q$ has order at least $l$. The cofactor has no
  factor $G$ and has weighted degree at most $J$. Let $u_G$ be the
  weighted degree of $G$. At a transcendental centre the two equations
  cut a set of dimension at most two and sum of degrees at most $u_G J$
  after the [finite weighted substitution](weighted-separant-lists.md#keeping-the-original-equation-on-singular-branches).
  Apply the ordinary weighted Taylor chart for $G$ on the open set of
  nonzero last partial. It gives agreement cuts of degree at most $B$,
  finite fibres and $M$ lifts of each listed jet. Hence the cost is at
  most $u_G J B^2P_2/M$. Sum using $\sum_G u_G\le U$ for the second line.

Clearing denominators in $K$ has no effect at a transcendental centre.
These counts apply to an arbitrary finite list. Packing the rows of
any positive width into a polynomial in an indeterminate over the prime
field preserves degree, agreements and distinctness. All arguments above
allow that new coefficient field, including the descent in Section 2.

## 4. Production parameters and proof status

At $n=2^{30}$ take $k$ equal to the stated rate times $n$. The following
are **safe integer error counts** on every injective domain at every
positive width. For a prime $p$ in the indicated range the list size
is at most $\lfloor p/2^{128}\rfloor$. Add one for a lower bound on the
first failure. The first column of primes begins at the BLS scalar prime.

| Rate | $p\ge P_{\rm BLS}$ | $p\ge 2^{255}$ |
|---|---:|---:|
| 1/2 | 347,871,934 | 347,883,007 |
| 1/4 | 594,678,546 | 594,690,427 |
| 1/8 | 757,315,664 | 757,326,406 |
| 1/16 | 863,668,794 | 863,677,928 |

Use $u=10$. Apply the [fast Hilbert counts](hilbert-slices.md#an-additional-inequality-on-the-derivative-exponents)
with the additional restrictions $r\le c$ and $2i+5j+8r\le B'$ on
the exponents of $Y_1,Y_2,Y_3$. Forget these extra restrictions after
obtaining the equation. The [integer verifier](../../../scripts/probes/fourth_order_lists/frobenius_jet.py)
records all eight strict cutoffs, source sizes and rank bounds.
Each pair below is in the same order as the prime columns.

| Rate | $m$ | $W$ | $c$ | $B'$ | $b$ | $v$ | $h$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 94500 | 56388 | 15338 | 134542 | 45 | 126632 / 126840 | 220 / 215 |
| 1/4 | 78940 | 64391 | 16652 | 155826 | 43 | 140584 / 140272 | 185 / 180 |
| 1/8 | 68000 | 68898 | 17142 | 162599 | 49 | 160104 / 160104 | 151 / 147 |
| 1/16 | 60100 | 73388 | 17496 | 171728 | 60 | 187120 / 187752 | 124 / 121 |

For instance, the first profile uses $h=220$ and $v=126632$. The
compressed equation has total degree at most $2291$, and the product
of factors charged in the first line of (1) has total degree at most
$572$. The previous regular and singular terms together exceed the
budget on all eight inputs. The earlier singular term alone need not
exceed it.

### Verification

* [MixedJetDescent.lean](../../../ArkLib/Research/ProximityGap/Frontier/MixedJetDescent.lean)
  proves the chain rule, the descent on mixed partials, the actual
  Hasse jet lift at agreements and the translated multiplicity statement.
* [FrobeniusJetCompression.lean](../../../ArkLib/Research/ProximityGap/Frontier/FrobeniusJetCompression.lean)
  proves extraction, coefficient descent and simultaneous support bounds.
* [CompressedListCertificate.lean](../../../ArkLib/Research/ProximityGap/Frontier/CompressedListCertificate.lean)
  composes these results. Given the contact and support hypotheses on
  a nonzero $Q$, its theorem `common_equation` produces a single nonzero
  equation on all qualifying polynomial jets. Its eight arithmetic
  theorems check positive surplus for the supplied counts, cutoff
  inequalities and (1) with denominators cleared.

The identification of the production rank and support counts and the
geometric count in Section 3 use written proofs and integer computation.
The list bounds in the table are therefore written bounds. At order four
the [codimension-two calculation](codimension-two-jets.md) still leaves
possible repeated factors.
