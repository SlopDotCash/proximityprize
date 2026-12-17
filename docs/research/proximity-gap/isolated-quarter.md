# Isolated trajectories at quarter rate

Let $n=2^{30}$ and $k=2^{28}$. For every injective length-$n$ grid over
a prime field of order $p\ge P_{\rm BLS}$ as in
[coupled incidence](coupled-incidence.md), at every positive interleaving
width, at most $\lfloor p/2^{128}\rfloor$ codewords have at least
**474,549,460** joint agreements with any received word. This
computer-assisted written bound covers **599,192,364** errors.
It improves [clipped tangent](clipped-tangent.md) by 965,520 errors.

For multiplicative cosets with the additional sponsor restriction
$p<2^{256}$, the [cubic construction](new-quotient.md) thus gives
$$
             599192365\le e_{\rm first}\le794820609.
$$
The exact first failure remains open. The lower bound uses the
[saturated contact theorem](saturated-contact.md) on products of
last degree up to three. One quadratic product needs a further
degree estimate. We give two certificates for it.

| Power used on positive jet slots | Agreements $A$ | Safe errors | First failure at least |
|---:|---:|---:|---:|
| 5 | 474549491 | 599192333 | 599192334 |
| 3 | 474549460 | 599192364 | 599192365 |

## Primary interpolation

Pack the interleaving rows as coefficients of an indeterminate over
$\mathbb F_p$. This preserves distinctness and turns joint hits into
scalar hits over a rational function field $F$. Write $K=F(X)$,
$D=k-1$, $B=kn/A$, and $\gamma=A-D+4$. The jet variables
$Y_0,\ldots,Y_4$ have derivative weights $0,\ldots,4$. For a jet
monomial let $t$ be its total degree, $a$ its weight, $x$ its degree
in $Y_1,\ldots,Y_4$ and $r_4$ its last exponent. Use local order
$m$ and caps $(a,t,r_4,t+4x)\le(W,v,c,C)$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2310 | 2264 | 4058 | 416 | 11180 |
| Early | 500 | 488 | 884 | 90 | 2420 |
| Middle | 1800 | 1750 | 3182 | 300 | 8712 |
| Late | 15000 | 14580 | 26520 | 2400 | 72600 |
| Isolated quadratic | 200000 | 194200 | 353600 | 32000 | 966000 |

Use the [clipped counts](clipped-rank.md) for jet count $Z$, sums
$P,U$ of $t,a$, and local rank $R$ allowing all powers of $X$.
For the primary row use subscript 4, multiplicity $\ell=33$ and
power parameter $b=51$. The counts are
$$
\begin{aligned}
 Z_4&=142561961677374,&P_4&=354244515603339837,\\
 U_4&=254515209101611791,&R_4&=56097390569854483.
\end{aligned}
$$
Use the [primary input](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with $L=m_4 A-(\ell-1)(A-D)$.

| $A$ | $L$ | $L-Dv_4$ | $L(Z_4-1)-DP_4-nR_4$ |
|---:|---:|---:|---:|
| 474549491 | 1089613675058 | 302598668 | 11560787407071997344807 |
| 474549460 | 1089613604440 | 302528050 | 11550719966462264618293 |

Here $6\le k<A<n$, $0<\gamma<D$, $4\le\ell\le m_4$,
$\ell^3\le54(\ell-3)^2$, $b\ge10$ and $\lfloor2v_4/\ell\rfloor\ge2$.
All rows have $0<c\le W/4$, $C\ge v$. The characteristic exceeds
$n$, all $m,v+2W+1$, $\ell(10v_4+bW_4)$, $3(k+1)(122+1)$
and $L+5$.

Form the initial squarefree product of the primitive irreducible
factors involving $Y_4$ with common multiplicity at least $\ell$ in
the primary kernel. Write $G$ for this product or any remaining
subproduct. Let $(d,w,q,\mu)$ be its maxima of $(t,a,r_4,t+4x)$,
and $\Delta=\Delta_*(G)$ its maximum of $\deg_X+Dt-a$ on terms.
These are additive on products. By Gauss's lemma $G^\ell$ divides a
nonzero primary equation in the polynomial ring. Hence
$$
 (d,w)\le(d_0,w_0)=(\lfloor v_4/\ell\rfloor,\lfloor W_4/\ell\rfloor)
 =(122,68),\qquad \ell\Delta\le L-1.
$$
In particular $p>\max(k+3,\Delta+4)$ throughout. Set aside the words
off the initial product and its singular solutions as charged below.
Every remaining word solves a unique factor regularly. Since all
factors involve the last variable, squarefreeness and the characteristic
bound give $\gcd(G,G_{Y_4})=1$ for every nonempty product.

## Separating the two classes of solutions

For a solution $f$ of $G$ write $j_4 f$ for its first five Hasse
coefficients. Define
$$
 \mathcal V_G(f)=\left\{v\in F[X]_{<k}\ \middle|\
 \sum_{i=0}^4G_{Y_i}(X,j_4 f)v^{[i]}=0\right\}.
$$
At a site $s$ with received value $y_s$ let $g_s$ be the order
in $T$ of the substitution $X=s+T$, $Y_0=y_s+TU_0$,
$Y_i=U_{i-1}+TU_i$ for $1\le i\le4$. On any $A$ hits the sum
$\sigma$ of these orders satisfies $\sigma\le\Delta+\gamma$ by
the ordinary separant bound. After the ordinary deletions specified
below, use the [rank identity](saturated-contact.md#2-detecting-the-kernel-with-only-r-rows)
at the terminal product.

* When $\mathcal V_G(f)=0$, the four coefficients
  $c_k,c_{k+1},c_{k+2},c_{k+3}$ vanish with independent gradients in
  the four implicit coordinates of the regular hypersurface at the
  transcendental centre $X$. Charge these words on the graph of the
  whole terminal product.
* When $\mathcal V_G(f)\ne0$, the sharp contact bound gives
  $\sigma\le\Delta+4$. Use auxiliary deletions on these words only
  until the product is empty.

The second step needs a property stable under deletion. If $G=HJ$
and $f$ solves $H$ with $J(X,j_4f)\ne0$, every partial of $G$ in the
linearized equation specializes to the corresponding partial of $H$
times this nonzero scalar in $K$. Thus
$\mathcal V_G(f)=\mathcal V_H(f)$. After deleting factors other
than the one solved by $f$, apply the contact bound anew to the
smaller product. This gives allowance four at every step.

## Interpolation and deletion rules

Choose one support per quotient chain. With contact allowance $\eta$
use strict cutoff $mA-i(\Delta+\eta)$ and local thresholds
$(m-ig_s)_+$ at step $i$. By the [graded quotient argument](graded-tilt.md#the-quotient-test)
a sufficient inequality to omit a factor is
$$
 \Sigma=mAZ-DP+U-nR>\mathcal L .
$$
Here the true initial coefficient widths are $(mA-Dt+a)_+$, so
the signed sum is a lower bound even when $Dv>mA$. Use the actual
reduced degrees for cancellation of the intermediate ranks. Given
$\mu_0\le\mu$, the remaining nonnegative differences are bounded by
summing
$$
 (z+\eta)_+-z_+,\qquad z=mA+W-i(Dd+\eta)-Dt
$$
over $i\ge1$ and jets satisfying
$(a,t,r_4,t+4x)\le(W-iw,v-id,c-iq,C-i\mu_0)$.
This uses $\Delta+w\ge Dd$. The resulting sum $\mathcal L$ is
nonincreasing as $d,w,q,\mu_0$ increase at fixed allowance.

Each success provides an equation vanishing on the trajectories
under consideration and coprime to some factor of $G$. Count its
solutions on that factor and remove the factor. Normally take
$\eta=\gamma,\ \mu_0=d$. Since $4q\le w\le4d$ and all degrees can
only decrease, the following rules cover each nonempty product.

1. While $d\ge60$ or $w\ge24$, use the early tests at
   $(60,4,1)$ and $(6,24,1)$.
2. Within $d\le59,w\le23$, while $d\ge44$ or $w\ge15$, use the
   middle tests at $(44,4,1)$ and $(4,15,1)$.
3. Within $d\le43,w\le14$ we have $q\le3$. Keep the products
   through the following degree caps. For each cap below 43 use
   the late support one degree above it, with the exception below.

| Last degree $q$ | Weights | Terminal degree caps in increasing weight order |
|---:|---|---|
| 1 | 4 through 14 | 43, 43, 43, 43, 43, 33, 28, 23, 18, 14, 12 |
| 2 | 8 through 14 | 35, 27, 23, 17, 12, 10, 8 |
| 3 | 12 through 14 | 9, 7, 5 |

At $(w,q)=(11,2)$ start the ordinary late test at degree nineteen.
At degree eighteen let $m_*=32$ for the fifth-power profile and
$m_*=33$ for the cube profile. When $\mu\ge m_*$ use the isolated
quadratic support with $\mu_0=m_*$. Otherwise keep this extra cell
and use the graded graph below. Once the rank split is made, the
early support at $(1,4,1)$ with $\eta=4$ covers all successive
deletions on the deficient class.

| Minimum margin $\Sigma-\mathcal L$ | Fifth powers | Cubes |
|---|---:|---:|
| Early ordinary | 6397286259882223618 | 6396225805666215156 |
| Middle | 7938997214279088525865 | 7936825028593364821518 |
| Late | 46235077001427144128477556 | 45517208748466409795770300 |
| Isolated quadratic | 76419619655692253274336400782 | 82118577667227455018301162779 |
| Deficient class | 72922154411405365224 | 72921073785875815224 |

## Graphs for the four Taylor cuts

Use [the filtered section bound and normalized directional derivatives](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
$\Phi_j$ of (20). On a four-dimensional graph of filtered degree at
most $T$, four equations of filtration level at most $k+4$ cost at
most $T(k+4)^4$ isolated points where their gradients are independent.
Indeed one may keep only components containing such points at each
successive section. Independence of every initial subsequence of
gradients gives proper cuts locally at the target points. This is the
[isolated-point argument](saturated-contact.md#4-the-cost-of-isolated-solutions-at-order-four).
Clearing denominators multiplies gradients by units at the zeros.
Distinct words already have distinct $Y_0=f(X)$ at the transcendental
centre.

Put $E=d-1$ for $d\ge2$ and $E=1$ for $d=1$, and put $J=w-3$.
Write $z=Y_4$, $S=G_z$. The following charts are isomorphic to the
hypersurface on $S\ne0$ and may be used on the entire squarefree
product. In particular the zero locus of a leading coefficient does
not need a separate charge.

**Last degree one.** Retain $z$ and use the [linear graph](isolated-half.md#counting-isolated-trajectories)
with numerator caps $(1+jE,4+jJ)$ for $S^jc_{4+j}$.
Take $T_1=\Phi_4(E,J;(d,w))$.

**Last degree three.** Retain $c_5$ with weight five and exponent
bounded by the filtration level. The two initial equations are
$G=0$ and
$$
 G^{[1]}=\mathcal P G+5Sc_5=0,\qquad
 \mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i}.
$$
They are coprime because $S$ is coprime to $G$. Their actual
tridegrees are $(d,w,0)$ and $(d,w+1,1)$, since jet raising on the
highest-weight part and on the highest-weight part of total degree
$d$ introduces a new highest slot without cancellation. By the
[retained coefficient recurrence](separant-caps.md#3-proper-cuts-and-the-leading-coefficient),
$S^{j-1}c_{4+j}$ for $j\ge1$ has caps
$(1+(j-1)(d-1),4+j+(j-1)(w-4),j)$. These suffice for all four
numerators. The tridegree inclusion-exclusion in
[(24)–(25)](coupled-incidence.md#5-the-charts-used-for-final-factors)
uses just these degrees and coprimality, giving
$$
 T_3=\Phi_5(E,J;(d,w),(d,w+1))
 -\Phi_5(E-1,J-5;(d,w),(d-1,w-4)).
$$

**Last degree two.** We treat three choices of a positive integer
$h$ together. The ordinary graph uses $h=1$. The extra terminal
cell uses $h=5$ or $3$ from the profile. Let $\nu$ be the actual
degree of $G$ in the grading $t+(h-1)x$. Put
$$
 E_h=\nu-1,\qquad C_2=G_{zz},\qquad R_*=\mathcal P G .
$$
On the [separant graph](separant-caps.md#1-the-regular-graph)
adjoin $u=-C_2 R_*/S$, of assigned degree pair $(E_h,J)$ in this
grading and derivative weight. The graph equation is $Su+C_2R_*=0$.
Use the trajectory derivation $\mathcal D=\mathcal P-(R_*/S)\partial_z$
and $\mathcal A=S\mathcal D$. The caps of $S,C_2,R_*$ are respectively
$$
 (\nu-h,w-4),\qquad(\nu-2h,w-8),\qquad(\nu+h-1,w+1).
$$
Indeed $\mathcal P$ raises the two degrees by at most $(h-1,1)$.
Thus $\mathcal A$ raises degrees on the original variables by at
most $(E_h,J)$. Since $(C_2)_z=0$, differentiating the graph relation
gives
$$
 \mathcal A u=-(\mathcal P C_2)R_*-C_2\mathcal P R_*
              -u(R_*)_z-u(\mathcal P S+u).
$$
The first two terms have caps $(2\nu-2,2w-6)$ and both $(R_*)_z$
and $\mathcal P S$ fit $(E_h,J)$. This proves the increment on the
whole graph algebra. With $N_j=S^jc_{4+j}$,
$$
 N_0=z,\qquad
 (5+j)N_{j+1}=\mathcal A N_j-j(\mathcal P S+u)N_j .
$$
The caps $(h+jE_h,4+jJ)$ follow and fit level $k+4$ for the four
Taylor numerators.

### Converting the grading to ordinary degree

Over an algebraic closure take $Y_0=Z_0$ and
$Y_i=b_i+Z_i^h$ for $1\le i\le4$. Choose the shifts to avoid all
target coordinates, possible since the list is finite. The target
points have $h^4$ distinct lifts with invertible differential since
$p>h$. Compute the Taylor numerators **before** pulling back. Their
independent gradients remain independent after pullback. Ordinary
total degree on the lifted variables implements the chosen grading,
and weights $0,\ldots,4$ on the lifted variables multiply derivative
weight by $h$ on leading terms. The highest terms remain distinct,
so the hypersurface has actual pair $P_h=(\nu,hw)$. Give $u$ pair
$D_h=(E_h,hJ)$ and use shift $R_h=(\nu-h,h(w-4))$ for $S$.

Multiplication by $S$ is injective modulo $G$ by coprimality in the
polynomial ring, even for reducible $G$. It stays injective after
scalar extension and pullback since the coordinate substitution is
finite free with basis $\prod_{i=1}^4 Z_i^{e_i}$, $0\le e_i<h$.
Let $H(a,b)$ be the dimension of the cap space on the lifted
hypersurface, zero at negative caps. It equals the ambient monomial
count minus the count shifted by $P_h$. As in the
[graph degree argument](separant-caps.md#2-degree-of-the-graph),
the dimension at level $l$ on the graph closure is bounded by
$$
 H(lD_h)+\sum_{i=0}^{l-1}\big(H(iD_h)-H(iD_h-R_h)\big).
$$
Indeed in the summand for power $u^{l-i}$ the leading coefficients
of relations obtained from $u^{l-i-1}(Su+C_2 R_*)$ admit multipliers
of caps $iD_h-R_h$. The lower term fits since $C_2R_*$ has caps
$D_h+R_h$. The coefficients are independent by injectivity and taking
the largest power of $u$ handles relations at different powers.
The shifted space need only fit, so no equality of the caps of $S$
with its actual degrees is assumed.

The two finite differences and summation give normalized degree
at most $\Phi_4(D_h;P_h)+\Phi_4(D_h;P_h,R_h)$, writing a pair as
the first argument. This uses the same ordinary monomial counts as
in the separant graph calculation, including at chamber walls. After
division by the number of lifts the multiplier is
$$
 T_2(h,\nu,w)=
 \frac{\Phi_4(D_h;P_h)+\Phi_4(D_h;P_h,R_h)}{h^4}.
$$
For ordinary quadratic products use $h=1,\nu=d$. At $(18,11,2)$
we know $t\le18$ and $t+4x<m_*$ for each monomial. With fifth
powers this gives $18\le\nu\le31$. With cubes, if $x\le3$ then
$t+2x\le18+6$, and if $x\ge4$ then $t+2x\le32-2x\le24$.
Thus $18\le\nu\le24$ even though we admit $\mu=32$. Taking the
maximum over every integer in the relevant range gives
$$
 T_2(5,31,11)=391744/15,\qquad T_2(3,24,11)=1423729/54.
$$

## Total charge

Fix the initial squarefree product weight $r$ and the degrees
$(d,w,q)$ at the rank split, using $(0,0,0)$ if the product is
empty. Use [conditional outside accounting](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product).
Away from the initial product divide the primary family by the
exceptional factors to their actual common minimum multiplicities.
This preserves independence and local multiplicity there and removes
all common exceptional factors of multiplicity at least $\ell$.
Since the initial total degree was at least $d$, the residual caps
may be taken as
$$
                 v'=4058-33d,\qquad W'=\max(132,2264-33r).
$$
Use $C_{\rm off}(v',W')/2$ from (2) of coupled incidence and the
[single-copy cofactor estimate](terminal-caps.md#paying-for-each-possible-final-product).
For each pair the verifier checks $v'\ge W'$, $\lfloor2v'/\ell\rfloor\ge2$,
$10\lfloor v'/\ell\rfloor+b\lfloor W'/\ell\rfloor\ge10+4b$
and the pinned cost. For the [initial singular points](conditional-eighth.md#singular-points-on-the-exceptional-product)
including intersections of factors, use
$$
 C_{\rm sing}=\Phi_4(121,64;(122,68),(121,64))\sum_{i=0}^3(2B)^i .
$$
Here $1\le64\le121$ and $36\cdot121\ge25\cdot64$.

Use $J_*(s,t;v,W)$ from [the cylinder calculation (4)](separant-caps.md#4-charging-deletions-on-a-cylinder),
the minimum of the two deletion bounds after increasing $s$ to
$\max(s,t)$, with zero cost when $t<4$. The total multiplier for
deletions is bounded by
$$
\begin{aligned}
 J_{\rm all}={}&J_*(122-d,r-w;884,488)
 +J_*(59,23;3182,1750)\\
 &+J_*(43,14;26520,14580)
 +\mathbf1_{w\le7}J_*(18,11;353600,194200)\\
 &+J_*(43,14;884,488).
\end{aligned}
$$
The early deletions fit the difference between initial and terminal
budgets. The middle and late phases each use their full entry caps.
The isolated deletion occurs at most once, since removing any factor
there reduces weight from eleven to at most seven. The last term
covers the deficient class after the split.

For terminal graph multiplier $T$ as above, zero in the empty case,
maximize
$$
 C_{\rm off}(v',W')/2+C_{\rm sing}+B^3J_{\rm all}+(k+4)^4T .
$$
Enumerate all degrees through the caps with $4d\ge w$, the extra
quadratic cell and the empty case. For $w\le r\le68$ omit
$0<r-w<4$ as no deletion can have that weight. Both calculations
cover 457 terminal triples and 26,339 joint cases. The maxima by
last degree, rounded up after summing, are

| $(d,w,q,r)$ | Fifth powers | Cubes |
|---|---:|---:|
| $(0,0,0,0)$ | 31167307478490046981344504441531819306 | 31167313586514666443589183638037708703 |
| $(12,14,1,14)$ | 135341121216618491079290503140896892167 | 135341123634141987822416969940938510707 |
| $(17,11,2,11)$ | 152724455336239966033628359554709725597 | 152724458060924389636404523627207159231 |
| $(9,12,3,12)$ | 127717850481692602166253480315440882402 | 127717853298707287205325092981204731176 |

Both maxima use $T=26736$ at $(17,11,2,11)$ and are below
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/isolated_quarter.py)
with assertions enabled from the repository root.

~~~sh
python3 -B scripts/probes/fourth_order_lists/isolated_quarter.py
~~~

Each JSON line includes recalculated ranks, all 22 tests and
the charge maxima. The verifier also compares the two graded graph
terms before division by $h^4$ with fourth and third finite
differences of exact monomial counts at step twelve on two windows.
At one fewer agreement the isolated test gives margins
$-52900852423254950075411747079$ and $-47202011217030355357094091296$,
respectively. These are failures of the specified sufficient tests.
The arithmetic checks rely on the written geometric arguments and
leave the end-to-end Lean proof open.
