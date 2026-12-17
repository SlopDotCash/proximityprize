# Four Taylor blocks and a rational primitive test

This written argument excludes certain **individual** half-rate residual
factors. A common cubic denominator brings the multiplier for four
observables down to $15U/2+4$. The proof of nonvanishing uses a pole in
the lower variables and applies to the last-linear classes below.
The last-quadratic comparison assumes nonvanishing separately.

Use the [residual census](residual-synthesis.md) at 722000000 hits on
the original list. Take one centre, any positive finite interleaving
width, an injective grid of length $n=2^{30}$, $k=2^{29}$, $D=k-1$,
and prime characteristic $p\ge P_{\rm BLS}$. A list larger than $\lfloor p/2^{128}\rfloor$
would supply at least $R=146759943553630590310599705471681762236$
distinct packed regular trajectories on one primitive irreducible
fourth-order equation $H$ over $F(X)$, with [discounted degree](active-products.md)
$\Delta\le31275506287$. Write $q,w,d$ for last degree, derivative
weight and total jet degree. We consider only the six rows specified
in the arithmetic section. Each trajectory has to carry the larger
number $A$ of hits in the corresponding test. Mark **one fixed set**
of $A$ hits per trajectory, shared by all its observables. With
[forward orders](saturated-contact.md) $g_a$ on this marking, put
$$
 \gamma=A-D+4,\qquad u=\Delta+\gamma-\sum g_a .
$$
Use the derivation $\mathcal D$ on $H=0$ localized at
$S=H_{Y_4}\ne0$, as in
[locator cancellation](amplified-hankel.md#locator-cancellation).

## 1. The cost of the four blocks

Write $Q=Q_4\ne0$ for the leading locator coefficient of the
variation operator. For $0\le u<U$, locator cancellation lets us
evaluate the invariants by replacing the four normalized partials
$H_{Y_{4-i}}/S$ by $Q_{4-i}/Q$, where $\deg Q_{4-i}\le u-i$,
with negative degrees forcing zero. Take
$$
 (F_e)=(I_2,\mathcal D I_2,I_3,J_4),\qquad (e)=(2,3,3,4)
$$
where $e$ labels slots with repetition. At a target, each has denominator
dividing $Q^3$ and numerator over that common denominator of degree
$\le 3u-e$. Indeed $I_2$ costs $Q^2$ and numerator $2u-2$, so padding
multiplies by $Q$ and differentiation gives numerator at most $3u-3$. $I_3$
costs $Q^3$ directly. For $J_4$ use the
[cubic identity](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator),
including the derivative cancellation for $2(B')^2-BB''$. These estimates use
$u$ throughout, even when $\deg Q$ is smaller.

Take $U$ even, $b=3U/2$, $r=4b$. Use $r$ rows indexed by $i=0,\ldots,r-1$ and
four column blocks of width $b$ indexed by $l=0,\ldots,b-1$, with entries
$$
 \mathcal D^{i+l}F_e/(i+l)! .
$$
The same translated $Q^3$ with zero padding to $h=3U$ and invertible constant
term gives a recurrence starting at index $h$ in every column. Thus rank at a
target is $\le h$, even with a polynomial part. The determinant vanishes to
order at least $r-h$ at each target. Indeed, normalize the translated
denominator to constant term one,
then convolve the rows with these coefficients. This unitriangular
operation puts every row of index at least $h$ in the target ideal.
See [BlockHankel](../../../ArkLib/Research/ProximityGap/Frontier/BlockHankel.lean)
for this recurrence step. The [separant ladder](separant-ladder.md)
gives level $i+l+e$ after clearing each entry with that power of $S$.
Sum the row indices, column offsets and slot weights to get
$$
 L=\tfrac12r(r+b-2)+12b=10b^2+8b,\qquad L/(r-h)=15U/2+4.
$$
Thus the [filtered intersection count](amplified-hankel.md#level-and-multiplicity)
for a nonzero determinant bounds this population by
$\mathcal E (k+4)^3(15U/2+4)$.
Here $\mathcal E$ is the ladder degree at caps $(d-1,w-3)$.
For $q=1$ there are no auxiliary fractions and just the hypersurface
term remains. The local parameters exist since $U<A-D$ implies
$\sum g_a>\Delta+4$. The [scalar alternative](contact-deficit.md)
uses $I_2$ alone with $b=r=4U,\ h=2U,\ L=r(r+1)$, giving
$L/(r-h)=8U+2$. Its common denominator is $Q^2$. No independence is assumed at
the targets. Generic nonvanishing is a separate requirement.

## 2. A test at a lower denominator factor for last degree one

Write $s=Y_3$ and $Y_4=z$. For $q=1$, solve $H=0$ for $z$. Suppose the
rational function $4z$ has a pole of multiplicity $m$ at an irreducible
$P(X,Y_0,Y_1,Y_2)$, measured over $F(X)$, and put
$$
 V=(P^m 4z)\bmod P,\quad
 K=\begin{cases}(\partial_X+Y_1\partial_0+2Y_2\partial_1+3s\partial_2)P\bmod P&m=1,\\0&m>1.\end{cases}
$$
Work in the residue field of the lower variables with $s$ still an
indeterminate. Thus $K$ is affine in $s$. Let $y$ be a new variable,
symbolizing $P^m$. Define the derivation
$$
 \delta y=K,\qquad \delta s=V/y
$$
killing the residue coefficient field. For a symbol $f/y^e$ its derivative has
symbol $(V f' - e K f)/y^{e+1}$ where $f'$ is the $s$ derivative. This follows
by applying the actual derivation to a lift multiplied by $P^{-me}$ and
reducing after clearing $P^{m(e+1)}$. The first derivatives of the lower
coordinates are regular, and the formula holds also if the displayed symbol is
zero.

The leading symbols for the normalized partials $B,C,E,F$ in order are
$$
 -V'/(4y),\qquad V K'/(12y^2),\qquad 0/y^3,\qquad 0/y^4.
$$
In fact the partials are minus the slot partials of $z$, differentiation of
$P^{-m}$ in slot two can contribute only at $m=1$, and the lower partials have
pole at most $m+1$. Form the four symbols $g_i=f_i/y^{e_i}$ by the
[invariant formulas](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator)
with these inputs and $\delta$, and add $g_0=f_0=1$ of weight $e_0=0$. The symbol of
the full determinant is the same Taylor determinant with $\delta$ and the four
$g_i$. Every determinant term has the same weight $L$, so after multiplying
by $P^{mL}$ and reducing we recover that symbol evaluated at $y=1$.
The whole symbol scales by $y^{-L}$. Thus a nonzero symbol proves
properness, even if the generic pole order of an individual entry drops.

Here are three sufficient tests, proved below.

* If the five $g_i$ have a nonzero ordinary $5\times 5$ differential Wronskian and
  $$
                   V G'+K G=1                                      \tag{1}
  $$
  has no rational solution of height at most $10^{22}$ in $s$, the block is
  proper. For example at $m>1$ a simple zero of $V$ rules out (1) by the
  residue of $1/V$.
* If $m=1$, $P$ involves $Y_2$, and $V$ is affine nonconstant with root $s_0$,
  the block is proper whenever
  $$
                     \beta=K(s_0)/V'\notin\{1,-1/4\}.
  $$
* If $m=1$, $P$ involves $Y_2$, and $V$ is **any nonzero rational function
  with growth exponent at infinity at most one** (numerator degree minus
  denominator degree), the scalar unshifted $I_2$ determinant of size $4U$ is
  proper. This includes both exceptional $\beta$ values and constant $V$. The
  charge is then the original $8U+2$.

All degree and characteristic claims below refer to the production rows, where
the numerator and denominator degrees of $V$ in $s$ are each at
most four (the jet weight is at most twelve and $P$ is independent
of $s$), all matrix dimensions are below $10^8$, and $p$ exceeds $10^{75}$.

## 3. Why a block dependency forces a rational primitive

For either design let $b$ be the width of a block, including $b=4U$ for the
scalar design. Write $T(g)$ for the $\delta$ Taylor series in $t$ to the
orders needed. Augment the columns to
$$
 t^l T(g_i)\quad(0\le l<b,\ i>0),\qquad t^l\quad(0\le l<b-1).
$$
Use the square matrix of consecutive coefficients from zero. Expanding the
polynomial columns and reversing each other block recovers the proposed
determinant up to sign. Order the augmented columns by increasing $l$,
breaking ties by slot. Suppose the determinant is zero, and take the first
prefix whose square initial minor is singular. Its last column, say $(i,l)$,
is a unique linear combination with coefficients $c_{jh}$ of the previous
columns through the order of this prefix minus one. If the full first level
has nonzero Wronskian then $l>0$.
Indeed, for a first singular prefix at level zero, applying
$\delta-\partial_t$ gives a relation among the preceding columns
through one fewer order with coefficients $\delta c_{jh}$.
Invertibility forces each coefficient to vanish. The relation at
order zero then differentiates to every required order, contradicting
the full first-level Wronskian. This also covers a zero first column.

Apply $\delta$ minus $\partial_t$, keeping one fewer coefficient. This
operator sends column $(i,l)$ to $-l$ times $(i,l-1)$. The preceding square
minor is invertible, and no earlier column has slot $i$ and level $l$ or
higher. Comparing $(i,l-1)$ therefore gives
$$
                     \delta c_{i,l-1}=-l .
$$
Homogeneity gives $c_{i,l-1}=-l yG(s)$. Indeed coefficient row $n$ has $y$
exponent $l-e_i-n$ in column $(i,l)$. As $0<l<p$, differentiation gives (1).
Here height means the larger of the reduced numerator and denominator degrees.
For a degree bound put $V=A/B$ in reduced form. Each symbol of weight $e$ has
denominator dividing $B^{2e}$ after removing $y$, with numerator degree
$\le 20e$. The recurrence above preserves this bound at $e+1$ by clearing two
extra $B$ factors. Products add the bounds. A common $B^{2(N+4)}$ for matrix
size $N$ therefore gives entry degrees $\le 30(N+4)$, hence Cramer height
below $10^{22}$.

We also use the following independence observation. If $K/V$ has a nonzero
polynomial part, homogeneous functions $y^a h(s)$ of small degree have nonzero
differential Wronskian whenever within each equal exponent $a$ the functions
$h$ are linearly independent over the residue coefficient field. Otherwise use
the first singular prefix of their Taylor columns as before. Now all columns
are actual Taylor series, so every dependence coefficient is killed by
$\delta$. By homogeneity each nonzero such coefficient is $y^j H(s)$, with $j$
a difference of exponents. If $j$ is nonzero, $H'/H=-jK/V$ is impossible since
logarithmic derivatives are proper at infinity. For $j=0$, $H$ is scalar
because its height is below $p$. This contradicts the equal-exponent
independence. In this use all exponent differences have magnitude $<p$.

If (1) has the solution furnished by a dependency, replace the augmented
columns by Taylor series of $(yG)^l g_i$, with the same ranges. This is an
invertible triangular change within each slot since $T(yG)=yG+t$. For a fixed
$y$ exponent $a$ their coefficients after removing $y^a$ are the functions
$G^a G^{e_i} f_i$. Thus independence of
$$
                         1,\quad G^{e_i}f_i \quad(i>0)                 \tag{2}
$$
over the residue coefficient field rules out the dependency when $K/V$ has
nonzero polynomial part. The height argument remains valid after this change.
Use the binomial expansion of $(yG+t)^l$ and clear also the $N$-th power of
the denominator of $G$, so Cramer heights are bounded by
$N(30(N+4)+N10^{22})<10^{40}<p$.

## 4. Explicit classes

Denote the numerator of the weight-two symbol by $f_2$ throughout.
For the scalar test write $a\le 1$ for the growth exponent of $V$, and
$k_1=K'$ nonzero by $K'=3\partial_2P\bmod P$ and $0<\deg_{Y_2}P<p$. Then
$$
 f_2= VK'/12-(V')^2/32+VV''/8-KV'/8.
$$
Its leading term at infinity is $k_1(1/12-a/8)V$, nonzero. $K/V$ has a
polynomial part and the initial Wronskian is independent by the observation in
§3. If (1) has a solution, its growth exponent is -1 since $KG$ strictly
dominates $VG'$ at infinity. Thus $G^2f_2$ has exponent $a-2<0$ and is
nonconstant. This proves the scalar test.

For nonconstant affine $V$ write $x=K'(s-s_0)/V'$, and divide $\delta$ by
$V'$. Then the model is $V=x$, $K=x+\beta$ in coordinate $x$, and the symbols
are rescaled by nonzero constants of their weights. Denote their numerators in
order by $f,g,h,j$. Direct substitution gives
$$
 \begin{split}
 f&=-(4\beta+1)/32-x/24,\qquad [x^2]g=[x^2]h=1/12,\\
 h-g&=-(4\beta+1)(8\beta+1+8x)/192,\\
 g(0)h'(0)-h(0)g'(0)&=(4\beta+1)(32\beta^2+1)/9216,\\
 j(0)&=0,\quad j'(0)=(24\beta^2-14\beta+1)/576,\quad [x^3]j=1/24 .
 \end{split}
$$
In particular the two weight-three functions are independent for $\beta$
different from -1/4, so the initial Wronskian passes. If a dependency
persists, (1) gives $x G'+(x+\beta)G=1$. The rational solution decays at
infinity and has no finite poles except zero by comparison of the highest pole
orders. Its pole order $r$ there must satisfy $\beta=r$ in the field. All
orders are bounded by $10^{22}$. For $r\ge 2$, the successive pole orders in
(2) after eliminating once in the weight-three pair are
$$
                           0,\ 2r,\ 3r,\ 3r-1,\ 4r-1 .
$$
For an integer $r\ge 2$ the minor numerator and the linear coefficient
numerator of $j$ are positive and below the characteristic by the height
bound. Thus the weight-three pair has orders zero and one after elimination
before multiplication by the common factor, and $j$ has order one. Hence the
orders are distinct, finishing the proof.

The exceptions are genuine for this leading-symbol test. At $\beta=-1/4$ the
two weight-three symbols agree. At $\beta=1$ take $G=1/x$. All four
nonconstant entries of (2) belong to the span of $x^{-1},x^{-2},x^{-3}$. At
fixed $y$ exponent -2 all four occur as soon as $b\ge 3$. This forces
singularity of the symbol, without asserting singularity of the full
determinant.

## 5. A saturated production instance in the new class

Use $A=722343000$, $D=536870911$, $c=26D+4-19A=234126690$, and locators $P,Q$
of nested sets of sizes $A,c$, respectively. In this section these letters
refer only to those locators. Use $L_i=P^{[i]}+Y_i$, $L=L_0$,
$\theta=PY_1-P'Y_0$ and $J(L)$ from
[the saturation example](contact-deficit.md#failure-of-nonvanishing-at-exact-saturation).
Set
$$
 M=P^{16}Q+QY_0^{20}Y_2+Y_0^{21},\qquad
 H=MJ(L)-P^{12}QL^4 J(P)+Y_0^{27}+\theta^{11}+\theta^8Y_0^5 Y_3.
$$
This modification retains the zero polynomial as a regular solution for a word
zero exactly at the $A$ chosen sites. The separant $ML^3$ is monic in $Y_0$,
and any common factor with the other coefficient must divide the leading $Y_1$
coefficient $P^{11}$, proving primitivity and irreducibility by linearity. $M$
is primitive linear in $Y_2$ since $QY_0^{20}$ and $P^{16} Q+Y_0^{21}$ are
coprime. The exact weight, degree and grade are 11, 27 and 85. In particular the
term $QY_0^{20} Y_2 Y_1^4$ gives grade 85.

The original combined logarithmic term with $P^{16} Q$ has discounted degree
$\le 19A+c+D-4=27D$ by cancellation of the pure $X$ term. The remaining
contributions outside $Y_0^{27}$ have bounds
$$
 21D+c-2+4A-4,\quad21D+4A-4,\quad11(A+D-1),\quad 8(A+D-1)+6D-3 ,
$$
all below $27D$. The base combination has free order at least 20 plus the
indicator of the smaller set by the same logarithmic cancellation. The new
$QY_0^{20} Y_2$ term times $J(L)$ has at least that order too, and the added
term with $Y_3$ has order at least 21 since $\theta$ has order at least two.
Writing $T=X-a$ at site $a$, the coefficient of the last free variable
is $TML^3$ of exact order 20 plus
the indicator. On the actual trajectory $ML^3=P^{19} Q$, so all selected sites
are saturated and $u=0$.

Use $M$ for the divisor in §2. Modulo $M$ the function $V$ is affine in $s$
with linear coefficient $-4\theta^8Y_0^5/L^3$. Its root $s_0$ has growth
exponent three in $Y_1$, from $\theta^{11}$ in the constant term. The affine
$K$ has slope $3QY_0^{20}$ and constant term of $Y_1$-degree at most one. Thus
$\beta$ has growth exponent -5 in $Y_1$ and is nonzero, excluding both
exceptional constants. This proves properness at all required sizes on an
equation admitting exact saturation. It supplies only one trajectory.

## 6. Further consequences for nonlinear V

**Repeated lower divisor.** At $m>1$, if $V$ has a simple finite zero and is
not affine, the scalar determinant is proper. Indeed (1) is impossible since
$1/V$ has a simple pole. The initial scalar Wronskian is nonzero since
$32 f_2=4VV''-(V')^2$ is nonconstant. At any finite pole of $V$ of order $h>0$
its leading coefficient after removing the square of the leading coefficient
of $V$ is $4h(h+1)-h^2$ at pole order $2h+2$. For polynomial $V$ of degree
$a\ge 2$ the corresponding top coefficient is $4a(a-1)-a^2$ at degree $2a-2$.
These degrees are small compared with $p$. For the block itself one explicit
class is $m>1$, $V=s^3+1$. Then (1) is impossible and the five $g_i$ are
independent as polynomials in $s$ with $y$ fixed. Indeed $f_2$ has degree
four, the two weight-three numerators have degree six with a combination
$h-(11/24)g$ of degree three (coefficient 3/64), and the last numerator has
degree five. Together with the constant these give distinct degrees, hence a
nonzero Wronskian by the falling-factorial Vandermonde, unchanged up to a
nonzero factor by replacing the $s$ derivative by $(V/y)$ times that
derivative.

**Simple lower divisor and a nonresonant zero.** Suppose $m=1$, $K'$ nonzero,
$V$ has growth exponent $a\ge 2$ and all its finite zeros in the algebraic
closure are simple. Suppose at one such zero $r$ the residue $K(r)/V'(r)$ is
not the reduction of any integer ratio $h/j$ with
$|h|\le10^{40}, 1\le j\le10^8$. In particular a residue outside the prime
field suffices. Then the scalar determinant is proper.

Indeed in the independence observation in §3 one can use this residue in place
of the nonzero polynomial part. The residue of $H'/H$ at $r$ is an integer of
absolute value at most its rational height, and the nonzero exponent
difference $j$ is bounded as stated. Also
$$
             f_2(r)=-(V'(r))^2(1+4K(r)/V'(r))/32\ne0,
$$
so the initial Wronskian passes. A dependency would therefore require both (1)
and $G^2f_2$ constant. At a finite pole $t$ of $G$ of order $d$, comparison of
orders in (1) forces $V(t)=0$ and $K(t)=dV'(t)$. But the formula at $t$ gives
$f_2(t)=-(V'(t))^2(1+4d)/32\ne0$, impossible. Consequently $G$ is a
polynomial. It cannot be constant since $K$ is nonconstant. At degree $d\ge 1$
the term $VG'$ dominates $KG$ if $a>2$. If $a=2$ cancellation requires
$K'=-d\,v$ for $v$ the leading coefficient of $V$ at infinity. The degree-two
term of $f_2$ at infinity then has coefficient $v^2(1/8+d/6)\ne0$, again
contradicting constancy of $G^2f_2$.

These tests use symbols only. A failed symbol test need not imply failure for
the original equation.

## 7. Arithmetic and scope

The exact pairs $(w,d)$ and lower bounds on grade $\mu$ are
$$
 (11,24,94),\ (11,25,93),\ (11,26,90),\ (11,27,81),\
 (12,22,74),\ (12,23,69).
$$
As in [contact deficit](contact-deficit.md#what-a-proper-determinant-would-buy),
grade is the maximum of $3t+2x$ for monomials of total degree $t$
and positive-slot degree $x$. The table gives the number of agreements
needed to exclude a row when the corresponding determinant is nonzero.
The two right columns take extrema over the six separate tests.

| Test | A for weight 11 | A for weight 12 | Least margin | Largest combined charge |
|---|---:|---:|---:|---:|
| Last linear, block | 722343000 | 722352000 | 24865 | 146754890347676224907481639511329734656 |
| Last linear, I2 | 722346000 | 722355000 | 50647 | 146748525420020455690648811237465079808 |
| Last quadratic, block | 722364000 | 722370000 | 35339 | 146757216800237393990818482565024657408 |

For $u\ge U$ use the same two supports as in contact deficit,
one per weight. Take a
[maximizing cofactor](critical-product.md#one-cofactor-for-all-choices-of-hits)
from the free source of the indicated support. A regular trajectory
outside this section would give a critical factor at spacing
$\eta=\gamma-U$, since its contact excess is $\gamma-u\le\eta$.
The [shifted mass test](focused-grades.md#six-degrees-and-four-grades)
then gives source surplus at most $\eta M$. Here $M$ counts the
shifts by $l\ge1$ of degree, weight, last degree and grade by
$l(d,w,q,\mu_{\min})$, using the lower grade in the row.
The height constraint for support $(m,W,v,c,h_0)$ is
$$
 3t+(3d+1)l\le\lfloor 3(mA+W+\eta)/D\rfloor
$$
since $3\eta\ge D$ and $\Delta+w\ge dD$. Every computed margin
$\lfloor(\mathrm{surplus}-1)/M\rfloor-\eta$ is positive. Thus the
whole $u\ge U$ part is on the cofactor. Its
[regular section charge](primary-w-half.md#regular-proper-sections) is
$C=\lceil 8(k+80)^3\phi(d,w;v,W)/3\rceil$ since $d>w$.

For each row choose $U$ as the largest multiple of 1000 satisfying
$C+\mathcal E(k+4)^3(aU+b_0)\le R-1$, where
$(a,b_0)=(15/2,4)$ or $(8,2)$ respectively. Add the ceiling of
the second term for $u<U$ to $C$. All combined charges are
strictly below $R$. The exclusions apply to each listed row
individually. They give neither general quadratic properness nor
an unrestricted list bound.

Run the [verifier](../../../scripts/probes/fourth_order_lists/four_observables.py)
with its
[symbol checks](../../../scripts/probes/fourth_order_lists/four_observables_symbols.py).

    python3 -B scripts/probes/fourth_order_lists/four_observables.py

It checks the affine identities by interpolation in $\beta$ (degree
at most four for each symbol and six for the indicated minor), small
determinants, padded recurrence examples, the saturated example's
numerical degrees, both lattice-count specializations and all eighteen
costs. Its rows give $q$, design, $A,w,d,U$, margin and total charge.
The nonvanishing arguments for last-linear factors are written proofs.
