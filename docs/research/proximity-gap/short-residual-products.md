# Short products for counting exceptional scalars

**Written argument and exact arithmetic.** A first-order derivative
interpolant can bound ordinary mutual correlated agreement (MCA) by counting
products indexed by a short sample of error sites. We can leave a few
witnesses indistinguishable by that sample and separate them using the
challenge variable. The sample is only used to prove existence. The
verifier still draws just one ordinary scalar.

The inputs are the residual polynomials and quotient count of
[Vitto, §6.1](https://opencryptology.org/2026/3310.pdf#page=21) and the
line count in [Bloemen and Garreta, Lemma 3.7](https://opencryptology.org/2026/2930.pdf#page=15).
The combination below uses exact agreement sets. Compare the repository's
[noncollinear triple argument](mca-locator-dimension.md). We give the
Reed–Solomon specialization explicitly because the elliptic theorem has
different hypotheses.

## Results

Use $n=2^{30}$, dimension $k=n/R$ at rate $1/R$, distinct sites, any
positive finite width, and characteristic greater than $k$. We chose
the agreement fractions of [Vitto's Table 2](https://opencryptology.org/2026/3310.pdf#page=22)
to compare the two counts at fixed parameters. Only the fractions and
jet caps are reused. The interpolation height and proof are for the
new length. The last two columns are exponents $c$ giving fewer than
$2^c$ exceptional scalars at the same number of errors.

| Rate | Safe errors at BLS | Height $H$ | Factors $d_0,d_1$ | Full product | Short product |
|---|---:|---:|---:|---:|---:|
| 1/2 | 326,520,832 | 17,110 | 15, 93 | 150 | 103 |
| 1/4 | 563,929,088 | 46,730 | 26, 152 | 151 | 106 |
| 1/8 | 724,664,320 | 14,103 | 42, 231 | 149 | 104 |
| 1/16 | 834,723,840 | 27,057 | 65, 344 | 149 | 106 |

Here $A=n-e$ satisfies $A^2<n(k-1)$ in every row. At the BLS scalar
prime the short count is below $\lfloor q/2^{128}\rfloor$ in all four
rows. The unshortened estimate misses that budget. These are different
bounds on the same count. [Cubic Taylor interpolation](cubic-parent-mca.md)
already certifies larger safe radii in Lean. The new calculation is
useful when one has an equation and residuals but no sharper way to
count its solutions. It does not improve a prize endpoint.

A [second pass with a tilted scalar degree](short-first-order.md)
reaches 332,938,915, 570,341,442, 731,117,861 and 839,518,741 errors,
respectively. It also determines the exact limit of the independent
local rank test used to construct the first-order equation. A different
route [charges pairs of labels](pair-excess.md) against a joint list
cap and works for arbitrary linear codes.

## Separating the witnesses

Consider a linear evaluation code in which two distinct messages agree
on at most $K$ sites. Take $K=k-1$ for Reed–Solomon and $K=k$ for a
one-point elliptic code with pole bound $k$. Let $A>K$ and $e=n-A$.
For fixed received words $u,v$, select one message $f_i$ for each distinct
bad scalar $z_i$. Write $H_i$ for **all** sites where $f_i$ agrees with
$u+z_i v$. Then $|H_i|\ge A$, and $u,v$ have no joint explanation on
$H_i$ since such an explanation would restrict to the bad support.

Assign each point to one stage of reconstruction. Work with the $M$
points assigned to this stage in decreasing order of $|H_i|$, breaking
ties arbitrarily. The stage has parameters $(Z,U)$ with $Z=z_i$, and
a residual $G_x$ for each site $x$ vanishing at point $i$ exactly when
$x\in H_i$. Put

$$
 r=1+\left\lfloor (A-K-1)/2\right\rfloor .
$$

Call an earlier point $j$ near $i$ if $|H_j\setminus H_i|<r$.
Then $|H_i\setminus H_j|<r$ by the order. Any two near points share
at least $A-2(r-1)>K$ hits with $i$ simultaneously. On these sites the
two message slopes $(f_j-f_i)/(z_j-z_i)$ coincide with $v$. Uniqueness
therefore puts $i$ and all its near points on one graph $f=F+zG$.
For just one neighbor the two points already determine the graph.

Every other point on that graph needs a hit where $(F,G)$ differs
from $(u,v)$, or it would have a joint explanation. Each such hit is
possible for only one scalar. It lies outside $H_i$. Thus there are at
most $e$ earlier near points.

Choose $d\ge1$ sites independently with replacement outside $H_i$.
The product of their residuals is nonzero at $i$. Each earlier far point
survives with probability at most

$$
 \lambda=\left(\frac{\max(0,e-r)}{e}\right)^d.
$$

Indeed it hits at least $r$ of the at most $e$ sites used for sampling.
Some product therefore leaves at most $\lfloor(M-1)\lambda\rfloor$ far
points. Multiply by one factor $Z-z_j$ for each surviving earlier point,
including near ones. This costs at most
$e+\lfloor(M-1)\lambda\rfloor$ in scalar degree alone. If $H_i$ is the
whole grid, it comes first and we use the constant one. Two such
distinct labels would imply joint decoding by subtraction. For $e=0$
this already bounds the whole count by one.

The resulting polynomials evaluate to a triangular matrix with nonzero
diagonal. They stay independent modulo any equation of the stage.
This step only needs a root bound and exact residuals. It is independent
of the curve used to construct those residuals.

## Solving the dimension inequality

For a stage with $h=1$ or $2$ jet variables and a nonzero equation of
bidegree at most $(H,\beta)$, write

$$
 P_h(z,t)=(z+1)\binom{t+h}{h},\qquad
 B_h(z,t)=P_h(z,t)-P_h(z-H,t-\beta),
$$

with $P_h=0$ for a negative argument. The second term counts multiples
of the equation, since multiplication is injective in the polynomial
ring. Let $(a,b')=(1+2kH,1+2k(\beta-1))$ bound the bidegree of each
residual. For $d$ as above put

$$
 C=B_h(da+e,db'),\qquad
 D=B_h(da+e+1,db')-C .
$$

The dimension bound is affine in additional scalar degree here, with
nonnegative slope $D$. Hence

$$
 M\le C+D\lfloor(M-1)\lambda\rfloor,\qquad
 M\le\left\lfloor\frac{C-D\lambda}{1-D\lambda}\right\rfloor
 \quad\text{when }D\lambda<1 .
$$

Choose $d$ separately for each order. If the $Y_1$ exponent is capped
by $b$, sum the order-zero cap $h=1$ at most $(b+1)(\beta+1)$ times
and the order-one cap $h=2$ at most $b+1$ times. For comparison the
full-product calculation uses $B_h(na,nb')$ with the same stage counts.
That calculation uses the product over all errors at each point, in
the same order. Two different labels cannot share the same full hit
set, and each earlier set contains some hit outside the current set.

## Why the inputs hold for Reed–Solomon

Use multiplicity $m=40$ and pairs $(b,\beta)$ equal to $(10,56)$,
$(16,76)$, $(20,105)$, $(24,143)$ in rate order. For each
$Y_0^{\nu-j}Y_1^j$ with $\nu\le\beta$ and $0\le j\le\min(b,\nu)$,
use the first $[mA-1-k\nu-j]_+$ powers of $X$, starting at zero.
Let $N$ be their total number. These deliberately conservative widths
give degree strictly below $mA$ after substitution of $f,f'$.

At a site $x$ with received value $w=u(x)+Zv(x)$ substitute
$X=x+t$, $Y_0=w+tU$, $U=Y_1+E$. Kill all terms of total $(t,E)$
degree below $m$. Indeed on a hit, $(f(x+t)-w)/t-f'(x+t)$ is divisible
by $t$, so the specialized polynomial vanishes to order at least $m$.
At $t^i$ and homogeneous degree $\nu$ in $(U,Y_1)$ the possible powers
of $U$ range from $\max(0,\nu-b)$ to $\min(i,\nu)$. At most $m-i$
output powers of $E$ survive. This gives the bound of
[§6, equation (5)](https://opencryptology.org/2026/3310.pdf#page=20)

$$
 R_{\rm loc}=\sum_{\substack{0\le\nu\le\beta\\ k\nu<mA}}
 \sum_{i=0}^{m-1}\min\{m-i,[\min(i,\nu)-\max(0,\nu-b)+1]_+\}.
$$

In each block the output lies in a fixed linear subspace independent of
$Z$. Use coefficients of $Z$-degree through
$H=\lfloor\beta n R_{\rm loc}/(N-nR_{\rm loc})\rfloor$.
The probe checks $N>nR_{\rm loc}$. There are $(H+1)N$ unknowns and at
most $(H+\beta+1)nR_{\rm loc}$ constraints, strictly fewer. Divide a
nonzero solution by the common polynomial factor of its coefficients
in $Z$. The constraints are polynomial identities linear over the
scalar polynomial ring, so they survive division. This gives an
equation nonzero at each specialization. Its evaluation on any close
message is identically zero by the $mA$ root count.

For completeness, over $F(X)$ differentiate the equation in $Y_1$
at fixed $z$ until a vanishing equation $T$ has nonzero separant
$S=T_{Y_1}$ on the message, or until the equation is independent of
$Y_1$. In that case set $Y_1=0$ and continue in $Y_0$. Degrees are
below the characteristic. The symbolic choices before specialization
are among the mixed partials just counted. Discard identically zero
stages. In order $j=0,1$ set $S=T_{Y_j}$ and let
$L=\partial_X$ for order zero, $L=\partial_X+Y_1\partial_{Y_0}$ for
order one. The operator $V=SL-(LT)\partial_{Y_j}$ satisfies
$V/S=d/dX$ along this solution by the chain rule. In particular

$$
 (V/S)(P/S^a)=(S V(P)-aP V(S))/S^{a+2}.
$$

Starting with $Y_0$, each step adds at most $(2H,2(\beta-1))$ to
numerator bidegrees. Padding shorter derivatives to denominator $S^{2k}$
has the same cost. The Taylor identity
$f(x)=\sum_{\ell<k} f^{(\ell)}(X)(x-X)^\ell/\ell!$
therefore gives a polynomial residual for $f(x)-u(x)-Zv(x)$ after
clearing $S^{2k}$, with the claimed bidegrees. Since the denominator
is nonzero in $F(X)$ at the assigned point, this test preserves exact
hits. For width $w$ encode the rows in a basis of $\mathbb F_{q^w}$
over $\mathbb F_q$. Polynomial evaluation and joint decoding on any
support split coordinatewise. Keep the original base-field scalars.

## Lists and the cost of going through a list theorem

For a fixed word, specialize $Z=0$ and use the same reconstruction.
Two distinct messages agree on at most $K$ sites, so every other
agreement set contains at least $r=A-K$ sites outside the selected one.
There are no near points. With $u=db'$ the quotient dimension is

$$
 C_h=\binom{u+h}{h}-\binom{u-\beta+h}{h}.
$$

Use zero for the second term if $u<\beta$. If $C_h\lambda<1$, select
any hypothetical $C_h+1$ messages on this stage. For each message the
expected number of other messages surviving its product is below one.
Choose each product to eliminate all the others. This gives $C_h+1$
independent polynomials in dimension at most $C_h$, a contradiction.
Sum the two orders with the same stage counts.

To see how much is lost by discarding the line structure, feed this
scalar list cap $L$ at $p=e/n$ into
[Manzur, Theorem 8.1, equations (21)–(23)](https://opencryptology.org/2026/2617.pdf#page=44).
Here $p$ denotes the list radius. For MCA at $\gamma=g/n\le p$ the
theorem requires $G>0$. Its margin satisfies

$$
 G_0=\frac{(n-g)^2-nA}{n^2}\ \le G\le G_0+\frac{1}{L+1}.
$$

At $g=n-1-\lfloor\sqrt{nA}\rfloor$ the probe verifies
$5L(g+1)\le G_0\lfloor q/2^{128}\rfloor$ and $q\ge2L$ at BLS.
At $g+1$ the upper estimate on $G$ is strictly negative and only
decreases thereafter. Thus with **these inputs** the last column gives
the largest usable error count in that theorem.

| Rate | Factors for lists | List cap | Direct MCA errors | MCA via the list cap |
|---|---:|---:|---:|---:|
| 1/2 | 4, 32 | 1,164,107,935,946,340 | 326,520,832 | 178,017,295 |
| 1/4 | 8, 59 | 3,069,344,691,123,754 | 563,929,088 | 333,872,067 |
| 1/8 | 14, 95 | 5,847,973,783,473,150 | 724,664,320 | 461,517,097 |
| 1/16 | 22, 146 | 9,947,801,925,189,700 | 834,723,840 | 567,141,778 |

Using the [pinned list bounds](pinned-list-floors.md) at their larger
radii would introduce another limitation. Each recorded cap $L$ exceeds
half the BLS budget. For $g\ge1$ the first term of the count in (22)
alone is $L(q-1)(g+1)/(q-L)\ge 2L$. The actual lists could be smaller.
This check explains why a direct count of scalar labels is worth keeping.

## Independent checks on the source profiles

At $n=2^{18}$ the probe first reproduces the four surpluses, heights
and bit lengths of Vitto's Table 2. With the same elliptic inputs and
$K=k$ the new count gives the following conditional comparison, using
the paper's reconstruction lemma.

| Rate | Hits | Factors $d_0,d_1$ | Published exponent | Short exponent |
|---|---:|---:|---:|---:|
| 1/2 | 182,427 | 15, 71 | 102 | 79 |
| 1/4 | 124,466 | 26, 116 | 103 | 81 |
| 1/8 | 85,224 | 42, 176 | 101 | 80 |
| 1/16 | 58,354 | 65, 263 | 101 | 81 |

Run [the exact probe](../../../scripts/probes/probe_short_residual_products.py)
with `python3 -B scripts/probes/probe_short_residual_products.py`.
It checks the strict inequalities by cross multiplication, prints the
actual integer bounds and stops the search when the increasing base
dimension alone reaches the best bound already found. This is an
arithmetic check of the displayed method. The argument is unformalized.
