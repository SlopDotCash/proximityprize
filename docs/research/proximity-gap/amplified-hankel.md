# Multiplicity from a large Hankel determinant

A rational function of bounded height gives a whole family of dependent
Taylor columns. Using twice the height as the matrix size makes the
determinant vanish to at least the height at each target. This reduces
the effective cost of a [Hankel cut](trajectory-obstruction.md#a-conditional-hankel-cut-from-contact)
to a linear function of the unused contact allowance.

At quarter rate with $A=474340000$ this gives a **conditional** charge
of at most $17459332059340435372412396308207122386$ including earlier
charges for the $(23,11,2)$ branch. It suffices that one of three
determinants is nonzero in the function field. Below we prove this
for a class of odd discriminant divisors. The [trace argument](quadratic-trace.md) treats the remaining
quadratic equations and completes the schedule at a smaller $A$. This is a written result with an arithmetic probe.

## Locator cancellation

Let $K=F(X)$ and take a primitive $H\in F[X,Y_0,\ldots,Y_4]$
irreducible over $K$, quadratic in $z=Y_4$, with total jet degree $d$
and derivative weight $w$ satisfying $d\ge w\ge8$. Put $S=H_z$ and
work on $S\ne0$ with the trajectory derivation
$$
 \mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal P H,\qquad
 \mathcal D=\mathcal P-(R/S)\partial_z .
$$
Use the [forward orders and discounted degree](saturated-contact.md)
$g_a,\Delta$ with $D=k-1$, $k>4$. Count regular polynomial solutions
$f$ of degree below $k$ having $A$ distinct hits $E$ with
$$
 t=\Delta+A-D+4-\sum_{a\in E}g_a\le U,\qquad 1\le U<A-D .
$$
Take $U$ integral. Assume characteristic zero or
$p>\max(k+3,\Delta+4,d,32U+200)$.

Let $P=\prod_{a\in E}(X-a)$, $J=\prod_{a\in E}(X-a)^{g_a}$ and
$A_i=H_{Y_i}(X,j_4 f)$ for the Hasse jet of $f$. The
[locator calculation](indicial-list.md#the-locator-and-the-variation-operator)
gives
$$
 Q_i=J^{-1}\sum_{l=i}^4 A_l P^{[l-i]}\in F[X],\qquad
 \deg Q_i\le t-4+i .
$$
Indeed perturbing by $Pv$ preserves all the hits, so $J$ divides the
linearized value for every $v$. Test $1,X,\ldots,X^4$ successively to
isolate the coefficients of $v^{[i]}$. The degrees follow from
$\deg A_l\le\Delta-D+l$, and $Q_4\ne0$ gives $t\ge0$.

On the chart set $b_i=H_{Y_{4-i}}/S$, $b_0=1$. Define for $j=2,3,4$
$$
 I_j=[u^j]\left(\sum_{i=0}^4 b_i u^i\right)
 \exp\left(-\sum_{i=1}^4\frac{\mathcal D^{i-1}b_1}{i!}u^i\right).
$$
Along $f$, multiplication of the first series by $P(X+u)/P(X)$
replaces $b_i$ by $Q_{4-i}/Q_4$ through degree four. Its linear
coefficient increases by $P'/P$. The logarithm of the multiplier has
coefficient $(P'/P)^{(i-1)}/i!$ in degree $i\ge1$ through four,
using ordinary derivatives. Thus the exponential cancels the change.
Differentiation along $f$ is ordinary differentiation in $X$.
Consequently
$$
 I_j(f)=N_f/Q_4^j,\qquad \deg N_f\le j(t-1).
$$
Indeed $Q_{4-i}/Q_4$ over denominator $Q_4^i$ has numerator degree
at most $i(t-1)$. Differentiating such a fraction increases the
denominator exponent by one and adds at most $t-1$ to this degree
bound. Products add exponents. Negative numerator bounds mean zero.

## Level and multiplicity

Set $h=jU$, choose $h<r\le 2h$ and put
$$
 M=\left(\frac{\mathcal D^{32+a+b}I_j}{(32+a+b)!}\right)_{0\le a,b<r},
 \qquad L=r(r-1+j+32),\qquad B=S^L\det M .
$$
At a target the Taylor series has numerator degree below $h$ and
denominator degree at most $h$. The actual denominator degree may
drop. Write its translated denominator as $\sum_{i=0}^h d_i u^i$
with $d_0\ne0$, padding by zeros. Its Taylor coefficients $a_m$
satisfy $\sum_{i=0}^h d_i a_{m-i}=0$ for every $m\ge h$ in the
range used. Hence every column starting with column $h$ is a
combination of the preceding $h$ columns, even after shift 32.
By constant row operations over $K$ at least $r-h$ rows vanish
modulo the target maximal ideal. Thus $B$ lies in its $(r-h)$-th
power.

[HankelMultiplicity.shifted](../../../ArkLib/Research/ProximityGap/Frontier/HankelMultiplicity.lean)
proves the recurrence-to-ideal-power step in Lean over a commutative
ring. Normalize by $d_0$, then right multiplication by the unitriangular
convolution matrix puts all columns from $h$ on in the ideal.
The rationality, level, nonvanishing and geometric counts here are
written arguments.

Use the [separant ladder](separant-ladder.md) with level pair
$(d-1,w-3)$, fraction $H_{zz}R/S$ at level one and normalized
degree bound $\mathcal E$ from its equation (1). The caps on
$S^i b_i=S^{i-1}H_{Y_{4-i}}$ are
$(i(d-1),i(w-4)+i)$, exactly level $i$. The ladder gives
$\mathcal D S=\mathcal P S-H_{zz}R/S$ at level one and
$\mathcal V=S\mathcal D$ increases levels by at most one. For any
function $Z$,
$$
 S^{i+1}\mathcal D Z=\mathcal V(S^iZ)-i(\mathcal D S)S^iZ .
$$
Applying this first to $b_1$ and its derivatives, then multiplying
the terms in the exponential formula, gives $S^jI_j$ at level $j$.
The same identity gives level $j+m$ after clearing the $m$-th
derivative by $S^{j+m}$. Every determinant term has sum of these
levels $L$. This proves the level assertion for $B$.

**Counting lemma.** If $B\ne0$ in the function field, then
$$
 N_{\rm high}\le \mathcal E\frac{L}{r-h}(k+4)^3 .
$$
Indeed the contact sum exceeds $\Delta+4$, so the
[saturated-contact rank theorem](saturated-contact.md) makes the four
cleared Taylor tails $c_k,\ldots,c_{k+3}$ local parameters at each
target. They vanish there and have levels at most $T=k+4$ by the
ladder. Work with any finite set of targets, which are distinct
$K$-points since $Y_0=f(X)$. The regular local ring embeds in its
completion, a formal power series ring in these parameters. Thus
the initial homogeneous form of $B$ is nonzero at each point.
Make a common invertible linear change of the parameters to
$(y_1,y_2,y_3,x)$ so that every initial form is nonzero on the
$x$-axis. This is possible over the infinite field $K$. At point
$i$ let $m_i\ge r-h$ be the resulting order of $B$ along that axis.

For detail on filtered counting, choose polynomial separators
$e_{i,v}$ with $0\le v<m_i$, whose restrictions to the axis at
each point $l$ modulo $x^{m_l}$ equal $x^v$ if $l=i$ and zero
otherwise. The Chinese remainder theorem on ordinary jets suffices,
and these finitely many separators have bounded level. The products
$$
 e_{i,v} y^\alpha B^b,\qquad T|\alpha|+Lb\le n
$$
are linearly independent. In a putative relation take the least
total $y$-degree $|\alpha|$ present, fix such an $\alpha$ and take
the least $b$ present for it. Extract that $y^\alpha$ term at each
point, divide by the common axis factor $B(0,x)^b$, and reduce
modulo $x^{m_l}$. This isolates the coefficients for point $l$ and
all its $v$, a contradiction. Comparing the leading dimension
$(\sum m_i)n^4/(4!T^3L)$ with $\mathcal E n^4/4!$ proves the lemma.
In particular $r=2h$ gives factor $L/(r-h)=4jU+2j+62$.

## A sufficient ramification test

Suppose $d\le25$. Write $H=az^2+bz+c$,
$T_0=b^2-4ac$ and $z_0=-b/(2a)$. Suppose an irreducible divisor
$P$ of $T_0$ in $K[Y_0,\ldots,Y_3]$ has odd multiplicity $m$,
does not divide $a$, and depends on some positive jet slot.
Assume transversality
$$
 \mathcal D_0P\not\equiv0\pmod P,\qquad
 \mathcal D_0=\partial_X+\sum_{i=0}^2(i+1)Y_{i+1}\partial_{Y_i}
              +4z_0\partial_{Y_3}.
$$
Then at least one of the three determinants with $r=2jU$ is nonzero.

Normalize the valuation by $\operatorname{ord}P=1$. Adjoin a square
root of the unit $T_0/(4a^2 P^m)$ in an unramified extension of the
local discrete valuation ring, choosing a prime above $P$. Then
$z=z_0+uP^\alpha$ with $u$ that unit root and $\alpha=m/2$.
The coordinate derivations and $\mathcal D_0$ preserve the unramified
local ring by the unit derivative rule for the square root. Split
elements into integral and half-integral powers using the basis
$1,\sqrt P$ over its fraction field. On these functions
$$
 \mathcal D=\mathcal D_0+4uP^\alpha\partial_{Y_3},
 \qquad b_i=-\partial_{Y_{4-i}}z\quad(i>0).
$$
The second summand exchanges the two parts, decreasing valuation by
at most $1-\alpha$, and sends regular integral parts to order at
least $\alpha$. If $P$ is independent of $Y_3$ it increases valuation
by at least $\alpha$. On a half-integral term of order $\lambda$,
$\mathcal D_0$ lowers the order by one with leading multiplier
$\lambda\mathcal D_0P$ whenever $\lambda$ is nonzero in the field.

Let $s$ be the largest positive slot of $P$. Its partial derivative
there is nonzero modulo $P$ by the degree bound. Thus the half part of
$b_{4-s}$ has exact order $\alpha-1$. Earlier $b_i$ have half order
at least $\alpha$, all others at least $\alpha-1$, and their integral
parts are regular. Read the following cases from the exponential
formula. In $I_j$ the highest derivative occurs alone as
$-\mathcal D^{j-1}b_1/j!$.

* For $s=3$, $I_2=b_2-(\mathcal D b_1+b_1^2)/2$ has half order
  $\beta=\alpha-2$. The integral terms have order at least
  $\min(0,2\alpha-2)$, strictly above $\beta$ if negative.
* For $s<3$, if $b_1$ has half order $\alpha$, use $I_3$.
  Its second derivative term gives $\beta=\alpha-2$. Otherwise the
  half order of $\mathcal D b_1$ is at least $\alpha$.
  In this latter case for $s=2$ use $I_2$, where $b_2$ gives
  $\beta=\alpha-1$.
* In the remaining $s=1$ case, if $\mathcal D b_1$ has half order
  $\alpha$, use $I_4$ with $\beta=\alpha-2$ from the third derivative.
  Otherwise use $I_3$ with $\beta=\alpha-1$ from $b_3$.

Here zero has infinite order. For $s<3$ in either derivative case
the input to the last two differentiations has regular integral part
and half order $\alpha$. Its first derivative has regular integral
part and half order $\alpha-1$. The second still has regular integral
part since $2\alpha-1\ge0$. In the remaining terms of $I_3,I_4$
at most one factor can have half order $\alpha-1$ in those cases
by the series degrees (for $I_4$ only $b_3,b_4,\mathcal D^2 b_1$
can do so). This also verifies that the indicated leading terms
cannot cancel.

For every $l\ge32$ used, the leading term of $\mathcal D^l I_j$
comes from differentiating the half term of order $\beta$ throughout
by $\mathcal D_0$. Indeed $\beta\le47/2-1$ since $\deg T_0\le48$.
An integral regular part stays regular until the first exchange,
which creates order at least $\alpha$, too high to compete.
Any starting pole of higher valuation remains higher, and each
exchange costs strictly less than one unit of order. Thus the
leading coefficient is the original one times
$(\mathcal D_0P)^l\prod_{i=0}^{l-1}(\beta-i)$ in the residue field.

The leading determinant after extracting row and column factors
therefore has entries $(x)_{a+b}/(y)_{a+b}$ with rising factorials,
$x=32-\beta$, $y=33$. Its determinant equals
$$
 \prod_{i=0}^{r-1}\frac{i!(x)_i(y-x)_i}{(y)_{r+i-1}} .
$$
Indeed multiply row $i$ by $(y)_{r+i-1}/(x)_i$. Column $j$ now
evaluates $(Z+x)_j(Z+y+j)_{r-1-j}$ at $Z=i$. Evaluating instead
at $-x-i$ changes the Vandermonde by $(-1)^{r(r-1)/2}$ and gives
a triangular matrix with diagonal $(-1)^i i!(y-x)_{r-1-i}$.
This proves the formula. The half-integer factors are nonzero
and their doubled magnitudes, and all factorial indices, are below
the characteristic bound. Every permutation has the same leading
valuation, so this nonzero determinant proves properness.

## Quarter-rate application

Take $n=2^{30}, k=2^{28}, A=474340000, U=405000$ with the prime and
scalar packing assumptions of [graph-quarter](graph-quarter.md).
Assume the same entry caps and prior deletion boards there, stopping
at the irreducible $(23,11,2)$ product. The discounted degree is
bounded by the primary cutoff by additivity, so the characteristic
condition holds. The ladder gives $\mathcal E=39392$. Use any one
proper determinant.

| $j$ | $r$ | Multiplicity at least | High-contact ceiling |
|---|---:|---:|---:|
| 2 | 1620000 | 810000 | 2468775184344754572619509739156992000 |
| 3 | 2430000 | 1215000 | 3703139156001156354914299726908416000 |
| 4 | 3240000 | 1620000 | 4937503127657558137209089714659840000 |

For the remaining regular solutions every chosen set has
$\sum g_a<\Delta+A-D+4-U$. Use the
[shifted quotient](shifted-quarter.md#deletion-before-the-quadratic)
on this population alone with allowance $A-D+4-U$, slope $3/4$
and graded reduction 23, valid since the total degree is 23.
The support $(m,W,v,c,C)=(24000000,23457299,42409669,3915180,115438928)$
gives signed surplus minus loss
$179978794498751780918087814766603829904982504>0$.
Thus one auxiliary equation misses the irreducible factor and
vanishes on this population. The [cylinder charge](differential-cuts.md)
$4(k+80)^3\Phi(23,12;23,11;v,W)$ has ceiling
$10874828723584619139531798847176179712$.

Add the small, singular and outside charges and the three earlier
deletion charges from [graph-quarter](graph-quarter.md#population)
at this $A$, using outside caps $(215,124)$ and aggregate deletion
caps $(107,62),(41,12),(24,4)$. Rounding once after adding these
and the two regular populations gives the stated worst ceiling,
leaving $136635855562618221056409758218694402099$ of the minimum
budget. No exceptional coefficient roots are needed in this branch.

Run the [probe](../../../scripts/probes/fourth_order_lists/amplified_hankel.py)
with assertions enabled. It checks the conditional arithmetic,
factor ranges and 308 small determinant identities. The proof of
properness for the stated divisors is algebraic. No production-size
determinant is evaluated.

~~~sh
python3 -B scripts/probes/fourth_order_lists/amplified_hankel.py
~~~
