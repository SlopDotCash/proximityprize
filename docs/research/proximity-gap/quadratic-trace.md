# Two coordinates for a quadratic Taylor graph

Let $n=2^{30}$ and $k=2^{28}$. For every injective grid over a prime
field of size $p\ge P_{\rm BLS}$, every positive interleaving width and
every received word, at most $\lfloor p/2^{128}\rfloor$ codewords have
**474,333,122 or more joint agreements**. This gives 599,408,702 safe
errors and a first-failure lower bound of **599,408,703**, up 10,249
from [the projected-coefficient bound](long-quarter.md).

This is a written proof with exact arithmetic checks. The
[determinant multiplicity lemma](amplified-hankel.md#level-and-multiplicity)
has a Lean proof. Formalizing the full geometry and determining the
first failing integer are open.

## Why a failed determinant helps

On a polynomial trajectory with high contact, the coefficients of
the linearized equation simplify after dividing out the locator of
the hits. The resulting rational functions have low height. A large
Hankel determinant then vanishes many times at once, making a cut
of large degree affordable. A possible failure is that the same
determinant vanishes everywhere. The [example below](#a-failed-nonvanishing-conjecture)
shows this happens even at the required degrees.

The obstruction gives information about the branch divisors of the
quadratic. Most become invariant under a derivation, so they cost
nothing in the Taylor recursion. A leading coefficient can still
introduce poles. Clearing those poles uniformly loses too much.
Instead, project a space of functions onto its second coordinate
over the base field. At a split divisor the kernel inherits the
better pole bound of the two branches. At a ramified divisor a unit
of pole order upstairs costs only half a unit downstairs. These
observations together give the degree estimate we need. This is a
refinement of the [trace approach](cubic-trace.md) in this repository.
We make no priority claim.

## The four stopping cases

Use [scalar packing](coupled-incidence.md) and the
[quarter-rate schedule](graph-quarter.md#quotient-tests) with
$A=474333122$, $D=k-1$, $\gamma=A-D+4$, $\ell=31$. Keep Primary,
Early, Middle and the fifteen ordinary Late comparisons, doing
the cubic tests first. Stop as soon as none of these applies.
There are 604 possible remaining triples $(d,w,q)$ of total jet
degree, derivative weight and degree in $z=Y_4$, including the
empty product. The following four require new bounds.

$$
 (23,11,2),\quad (18,12,2),\quad (17,12,2),\quad (12,13,2).
$$

Each product consists of factors involving $z$. At
these four triples it either splits into two last-linear factors,
charged separately, or is irreducible over $K=F(X)$ in the jet
variables. Use the scalar field $F$ after packing. Take a primitive
representative $H$ over $F[X]$ in the irreducible case. The earlier
charges already include singular solutions.

Write $y=(Y_0,Y_1,Y_2,Y_3)$, $H=az^2+bz+c$, $S=H_z$ and
$T=b^2-4ac$. On $H=0,S\ne0$ use the trajectory derivation
$\mathcal D$ and Taylor coefficients $c_i=\mathcal D^iY_0/i!$.
Let $L=k+4$. Choose $U$ from the table below. Use
[forward orders](saturated-contact.md) $g_x$ and discounted degree
$\Delta$. A regular solution is high contact if some choice of
$A$ hits $E_f$ gives
$$
 t=\Delta+\gamma-\sum_{x\in E_f}g_x\le U .
$$
In particular $\sum g_x>\Delta+4$ since $U<A-D$. On all other
regular solutions use the smaller allowance $\gamma-U$.

For $j=2,3,4$ use [the three invariants](amplified-hankel.md)
$I_j$ and their shifted Hankel determinants of size $2jU$.
If any determinant is nonzero in the function field, the high-contact
count is at most
$$
 \mathcal E(16U+70)L^3, \tag{1}
$$
where $\mathcal E$ is the [ladder degree](separant-ladder.md) at
$(\max(d,w),w,2)$. This padding matters for $(12,13,2)$.
In fact the factor for $j$ is $4jU+2j+62$. All indices, the
discounted degree plus four (bounded using the primary cutoff)
and the doubled magnitudes in the moment determinant are below $p$.

## What follows when all three determinants vanish

Factor $T=V^2R$ in $K[y]$, where $R$ is squarefree and includes a
possible scalar. The quadratic field has basis $1,r$ with $r^2=R$
and $z=(-b+Vr)/(2a)$. Put
$$
 D_0=\partial_X+Y_1\partial_0+2Y_2\partial_1+3Y_3\partial_2,
 \qquad A_0=aD_0-2b\partial_3 .
$$
Here $\partial_i$ differentiates in slot $Y_i$. Let $Q$ be the
product of the distinct irreducible factors $P$ of $R$ lying in
$K[Y_0]$ and not dividing $a$. Write $q_0=\deg Q$.

For $P\mid R$ with $P\nmid a$ involving a positive slot, the
[ramification test](amplified-hankel.md#a-sufficient-ramification-test)
gives $P\mid A_0P$. For $P\mid R$ dividing $a$, also $P\mid b$.
By the product rule,
$$
 R\mid Q A_0R . \tag{2}
$$

For $P\mid Q$ write $m=\operatorname{ord}_P T$ and $\alpha=m/2$.
This divisor is transverse since $P_X+Y_1P_{Y_0}$ is nonzero
modulo $P$. We claim
$$
 T/P^m\equiv\lambda_P a^2\pmod P,\qquad
 \lambda_P\in\operatorname{Frac}((K[Y_0]/P)[Y_1,Y_2]). \tag{3}
$$
Indeed write $z=-b/(2a)+uP^\alpha$ as in the ramification test.
If $\partial_3((T/P^m)/a^2)$ is nonzero modulo $P$, then
$b_1=-\partial_3 z$ has a half-integral term of exact order
$\alpha$. In $I_3$ the term $-\mathcal D^2 b_1/6$ gives order
$\alpha-2$. All other half-integral terms have order at least
$\alpha-1$, and the integral terms are regular since $P$ omits
$Y_3$ and $2\alpha-1\ge0$. The same shifted moment determinant
is nonzero, a contradiction. The derivative must vanish. The
numerator and denominator degrees in $Y_3$ are less than $p$.
After cancelling common factors, a derivative-zero fraction of
those degrees is constant in $Y_3$. This proves (3).

Always $q_0\le 2d-2$. If $a$ involves $Y_3$, its weight at most
$w-8\le5$ makes it linear in that slot. In this case
$$
 q_0\le\lfloor(4d-6)/3\rfloor . \tag{4}
$$
To see this, regard $T$ as a polynomial in $Y_3$.

* A nonzero coefficient of degree at least three in that variable
  is divisible by $P^{m+1}$ for each $P\mid Q$ by (3). Hence
  $2q_0\le2d-5$.
* Otherwise write $T=T_2Y_3^2+T_1Y_3+T_0$. If
  $T_1^2-4T_2T_0\ne0$, this polynomial has order at least $2m+1$
  at each such $P$, since the reduced square has zero discriminant.
  Thus $3q_0\le4d-6$.
* If that discriminant is zero, write $T=U_0 B^2$ with $U_0$
  independent of $Y_3$ and $B=B_1Y_3+B_0$ primitive in this slot,
  allowing $B=1$. This follows by taking content and using Gauss's
  lemma. Write $a=a_1Y_3+a_0$. Then $Q\mid U_0$ and (3) gives
  $Q\mid a_1B_0-a_0B_1$. The latter expression is nonzero.
  Otherwise the unique irreducible factor $J$ of $a$ involving
  $Y_3$ divides $B$, so $J^2\mid T$. This forces $J\mid b$ and,
  by primitivity, $J\nmid c$. As $J$ has order one in $a$,
  $T$ has order one at $J$, a contradiction. Thus
  $q_0\le(d-2)+(d-1-q_0/2)-1$, proving the last case.

## Finite poles and degrees at infinity

Set $M=aQ$, $\mathcal A=M\mathcal D$, $N_i=M^i c_i$. For base
functions $f$ we have
$$
\begin{aligned}
 \mathcal A f&=Q(A_0 f+2Vr\partial_3 f),\\
 \mathcal A r&=\frac{Q A_0R}{2R}r+QV\partial_3R,\\
 (i+1)N_{i+1}&=\mathcal A N_i-i(\mathcal D M)N_i,\\
 \mathcal D M&=D_0(aQ)+4zQ\partial_3a .
\end{aligned} \tag{5}
$$
By (2), $\mathcal A$ preserves $K[y,r]$ and hence its localizations.
If $\partial_3a=0$ all $N_i$ belong to that ring. Otherwise
$\partial_3a/a=\partial_3J/J$ for the factor $J$ above, so both
coordinates of every $N_i$ belong to $K[y,1/J]$.

At the generic point of $J$ there are two possibilities.

* If $J\nmid b$ then $T$ reduces to a nonzero square $b^2$.
  There are two split unramified local rings with uniformizer $J$,
  since $r^2-R$ has distinct residue roots. On one branch $z$
  is regular, on the other it has a simple pole by the quadratic
  formula. Thus $\mathcal D M$ is regular on the former and has at
  most a simple pole on the latter. A derivation preserving a
  discrete valuation ring increases pole order by at most one, by
  differentiating a power of the uniformizer. Induction from
  $N_0=Y_0$ gives orders at least $0,-i$ respectively for $N_i$.
* If $J\mid b$ then $J\nmid c$ and $\operatorname{ord}_J T=1$.
  The local algebra is a discrete valuation ring with uniformizer
  $r$, and $v(J)=2$. Thus $v(z)=-1$, $v(\mathcal D M)\ge-1$ and
  (5) gives $v(N_i)\ge-i$.

For either total degree or derivative weight define $\delta$ on
base fractions by subtraction of degrees and set
$$
 \delta(u+vr)=\max(\delta(u),\delta(v)+\delta(R)/2).
$$
This satisfies the degree inequalities for sums and products by
$r^2=R$. Put $E=d-2+q_0$ and $G=w-7$. Formula (5) increases the
pair of bounds by at most $(E,G)$ under $\mathcal A$. Indeed
$aD_0$ costs $(d-2,w-7)$, and both $b$ and $Vr$ have caps
$(d-1,w-4)$ before $\partial_3$ reduces them by $(1,3)$.
The formula for $\mathcal A r$ has the same increment relative to
the assigned degrees of $r$. The same bound holds for
$\mathcal D M$, since the degree of $a$ in the denominator of $z$
cancels against the degree bound for $\partial_3a$. Therefore
$$
 \deg N_i\le 1+iE,\qquad \operatorname{wt}N_i\le iG . \tag{6}
$$
This coordinate argument needs no choice of valuation above infinity.

## Counting the graph

Use the degree-$m$ filtered space spanned by products of at most
$m$ elements of $1,c_0,\ldots,c_{k+3}$. The graph includes the
original coordinates $c_0,\ldots,c_4=y,z$ and agrees with the
hypersurface after inverting $S$, since the recursion only needs
this denominator. Its dimension as a vector space in degree at
most $m$ is at least
$$
 N_{\rm high}\frac{m^4}{4!}+O(m^3).
$$
Indeed the four tails $c_k,\ldots,c_{k+3}$ are parameters at every
high-contact point by [the rank theorem](saturated-contact.md).
For any finite set of these points multiply their tail monomials
by fixed polynomial point separators. In any relation the terms
of smallest total tail degree at each point are independent in
the associated graded local ring. Distinct messages are separated
by $Y_0=f(X)$ over $K$.

To bound the dimension above, now multiply the entire space by
$M^l$ in the function field, $l=mL$. This is injective even when
$M$ vanishes at some target. In particular we have retained points
with $aQ=0$. Each spanning element has form
$$
 M^{l-\sum i e_i}\prod_i N_i^{e_i},\qquad \sum e_i\le m .
$$
Its degree pair is bounded by $l(e,G)$ with $e=E+1/L$ by (6).
For $u\ge h>0$, the leading dimension of the base polynomials
of caps $l(u,h)$ is $l^4 V_3(u,h)/4!$, where
$$
 V_3(u,h)=\frac{h^3}{6}\left(4u-\frac{11h}{6}\right).
$$
Integrate the available exponent of $Y_0$ over the simplex of
positive slots of weights $1,2,3$. Its volume is $h^3/36$ and
the mean sum of the three exponents is $11h/24$.

* If $a$ omits $Y_3$, both coordinates are polynomials. Take
  $C_0=2V_3(e,G)$ using $q_0=2d-2$ as an upper bound.
* At a split divisor, project $u+vr$ onto $v$. In the kernel, $u$
  is regular on one branch, hence regular downstairs. It is
  polynomial. In the image $J^l v$ is polynomial, since $J^l$
  clears both branches and the two residue roots differ by a unit.
  Equivalently subtract the conjugate and divide by $2r$, a unit
  there. Thus take
  $C_s=V_3(e,G)+V_3(e+d-2,G+w-8)$.
* At a ramified divisor, $u$ and $vr$ have opposite valuation
  parity, so each has order at least $-l$. Both coordinates become
  polynomial after multiplication by $J^{\lceil l/2\rceil}$.
  Take $C_r=2V_3(e+(d-2)/2,G+(w-8)/2)$.

Use (4) in $C_s,C_r$. The bounded rounding error disappears from the
leading coefficient. Comparing the two dimensions gives
$$
 N_{\rm high}\le L^4\max(C_0,C_s,C_r). \tag{7}
$$
This proves the alternative to (1) when all determinants vanish.

## Population arithmetic

For the complement of the high-contact population apply the
[shifted quotient estimate](shifted-quarter.md#deletion-before-the-quadratic)
with allowance $\gamma-U$, slope $3/4$ and reduction
$\max(d,5\lfloor w/3\rfloor)$. A monomial of weight $w$ uses
at least $\lceil(w-2)/3\rceil=\lfloor w/3\rfloor$ positive slots
since the last degree is two. Use the following supports in the
order $(m,W,v,c,C)$.
$$
 B_1=(1000000,977300,1766700,163150,4820700),\qquad
 B_2=(1000000,972830,1766700,166310,4821100).
$$

| $(d,w)$ | $U$ | Support | Surplus minus loss |
|---|---:|---|---:|
| $(23,11)$ | 1300000 | $B_1$ | 12585342509375786737389942238318584457 |
| $(18,12)$ | 1700000 | $B_2$ | 15141722213478847458508724997278396707 |
| $(17,12)$ | 4100000 | $B_2$ | 17445733841607364821525123176737651126 |
| $(12,13)$ | 1300000 | $B_2$ | 12520315504886099864205467362955755121 |

In every row $3D\le4(\gamma-U)$. The positive margin gives a
proper auxiliary on this population, priced by the
[cylinder estimate](differential-cuts.md) with $s=\max(d,w+1)$
as $4(k+80)^3\Phi(s,w+1;d,w;v,W)$. Add the larger of (1) and (7)
to this charge. Compare the sum with the cost of a split into
two linear factors and take the larger. Include the
[earlier charges](graph-quarter.md#population) for small, singular,
outside and deleted components. The outside caps are
$(261-2d,146-2w)$. Subtract $(d,w)$ from the entry caps
$(130,73),(64,23),(47,15)$ to price the deletions, skipping a
stage if the remaining weight is less than four.

| $(d,w)$ | $\mathcal E$ | $\lceil C_0\rceil$ | $\lceil C_s\rceil$ | $\lceil C_r\rceil$ | Total ceiling |
|---|---:|---:|---:|---:|---:|
| $(23,11)$ | $39392$ | 5391 | 17286 | 12640 | 91851373773106915065152741351529186052 |
| $(18,12)$ | $351135/8$ | 7952 | 27215 | 19571 | 142639203135951958025243424671908865800 |
| $(17,12)$ | $40581$ | 7452 | 25021 | 17970 | 131230342851702927042543666643700451132 |
| $(12,13)$ | $1400425/36$ | 8425 | 28756 | 20557 | 150607262350769013137871785353875018766 |

The multipliers are rounded for display only. The 600 other cases
retain the earlier Final reserves, an overestimate since no Final
deletion is needed. All 84,660 cofactor comparisons still apply as
the maximum terminal total and weight have not increased. The
largest total ceiling occurs at $(16,12,2)$ and equals
$152960488937152160057336361007710947873$, below the minimum
budget by $1134698684806496371485793519190576612$.
The Primary, Early, Middle and ordinary Late minimum margins are
$212301175992994334$, $4100016997377285690$,
$163386838325026556237157$ and
$735818642709451677873678747731573778694221065$.
At $A-1$ the primary margin is $-112740096631416106$.
This limits the fixed support at multiplicity 31.

## A failed nonvanishing conjecture

Take $\tau=23/3$ and formally set $g=f^\tau$ in a separable
extension. Define $L_i$ by $g^{[i]}=Y_0^{\tau-i}L_i$ for $i=3,4$,
so
$$
 L_i=\sum_{j=1}^i\binom{\tau}{j}Y_0^{i-j}
       [u^i]\left(\sum_{\nu=1}^iY_\nu u^\nu\right)^j .
$$
Then $H=Y_0^{12}L_3L_4^2-1$ has triple $(23,11,2)$, with
$a=\tau^2Y_0^{18}L_3$ and $T=4a$. The primitive linear form
$L_3$ in $Y_3$ is irreducible since its leading coefficient
$\tau Y_0^2$ is coprime to the remaining part, which contains
$\binom{\tau}{3}Y_1^3$. Thus $T$ is nonsquare. Neither $Y_0$ nor
$L_3$ divides the constant coefficient in $z$, proving primitivity
and hence irreducibility of $H$.

The equation becomes $g^{[3]}(g^{[4]})^2=1$. With $Z=g^{[4]}$
and $q=Z^3$ it gives $\mathcal D Z=-2Z^4$ and
$\mathcal Dq=-6q^2$. Its normalized variation series is $1+qu/2$.
The change of variable multiplies a variation by $\tau f^{\tau-1}$.
The same logarithmic cancellation used for the locator removes the
series of this multiplier divided by its constant coefficient.
Therefore the invariants for $H$ are the coefficients through degree
four of
$$
 (1+qu/2)(1+6qu)^{-1/12}.
$$
In degrees two through four these are $11q^2/8,-143q^3/24,3575q^4/128$.
Since $q(X+u)=q(X)/(1+6qu)$ through the required Taylor orders,
each $I_j$ has Taylor coefficients of Hankel rank at most $j$.
All three proposed large determinants vanish identically. This
example has zero forward contact and supplies no failing list.

Run the [population calculation](../../../scripts/probes/fourth_order_lists/quadratic_trace.py)
and the [sparse polynomial check](../../../scripts/probes/fourth_order_lists/trace_example.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/quadratic_trace.py
python3 -B scripts/probes/fourth_order_lists/trace_example.py
~~~
