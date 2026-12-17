# A smaller graph for regular quadratic factors

Let $n=2^{30}$ and take any injective grid in a prime field of order
$p\ge P_{\rm BLS}$. At every positive interleaving width and every
centre the number of Reed–Solomon words of dimension $k$ having at
least $A$ agreements is at most $\lfloor p/2^{128}\rfloor$ for the
following parameters.

| Rate | Agreements $A$ | Safe errors | First failure at least |
|---|---:|---:|---:|
| $1/8$ | 312,360,050 | 761,381,774 | **761,381,775** |
| $1/16$ | 205,994,970 | 867,746,854 | **867,746,855** |

These are computer-assisted written lower bounds on the first failure.
The exact thresholds remain open. We use the packing and primary
theorem of [coupled incidence](coupled-incidence.md#1-fields-degrees-and-the-primary-input),
the [tangent deletion argument](tangent-caps.md), and the
[cubic trace estimate](cubic-trace.md). The change for a quadratic is
to record the derivative of its separant instead of keeping the fifth
Taylor coefficient as an independent variable. At $(d,w)=(19,9)$ the
resulting degree bound decreases from $1278395/96$ to $43839/4$.

## 1. The regular graph

Write $D=k-1$, $U=kn/A$, $K=F(X)$ after scalar packing, and use $X$ as
a transcendental Taylor centre. Let $y=(Y_0,\ldots,Y_3)$ and $z=Y_4$
be the first Taylor coordinates. Let $H=Bz^2+Lz+P$ be irreducible
over $K$, of total jet degree $d$ and derivative weight $w$ (slot $j$
has weight $j$). Here $B,L,P\in K[y]$. Put
$$
 E=d-1,\quad G=w-3,\quad S=H_z,\quad C=H_{zz}=2B,\qquad
 \mathcal P=\partial_X+\sum_{j=0}^3(j+1)Y_{j+1}\partial_{Y_j},
 \quad R=\mathcal P H.
$$
The operator $\mathcal P$ holds $z$ fixed. On $H=0,S\ne0$ the
trajectory derivation is $\mathcal D=\mathcal P-(R/S)\partial_z$.
Adjoin
$$
 t=C\mathcal D z=-CR/S,\qquad St+CR=0.
$$
Thus $\mathcal D S=\mathcal P S+t$ and $t=5Cc_5$. This graph is
isomorphic to the regular open hypersurface, including points where
$B=0$. Give $t$ degree pair $(E,G)$.

For $\mathcal A=S\mathcal D$ we have
$\mathcal A f=S\mathcal P f-R\partial_z f$ on the original variables.
The caps of $S$ and $R$ are $(E,G-1)$ and $(d,w+1)$, respectively.
Thus $\mathcal A$ increases each pair by at most $(E,G)$. To check
the new generator, differentiate $St=-CR$. Since $C_z=0$,
$$
 \mathcal A t=-(\mathcal P C)R-C\mathcal P R-tR_z-t(\mathcal P S+t).
$$
In particular the sign of the $R_z$ term follows from $CR/S=-t$.
The first term has caps $(d-2,w-7)+(d,w+1)=(2E,2G)$, the second
has caps $(d-2,w-8)+(d,w+2)$, and $R_z,\mathcal P S$ both fit
$(E,G)$. This proves the same increment on all graph polynomials.
For higher last degrees the calculation would also introduce
$H_{zzz}R^2/S$. We use the new graph only for quadratics.

Put $N_j=S^j c_{4+j}$, where $c_i$ denotes the Taylor coefficient
of order $i$. Starting with $N_0=z$, the identity
$(5+j)c_{5+j}=\mathcal D c_{4+j}$ gives
$$
 (5+j)N_{j+1}=\mathcal A N_j-j(\mathcal P S+t)N_j.
$$
Consequently $N_j$ has caps $(1+jE,4+jG)$, including $5N_1=-R$.
An affine condition on the first $r\ge5$ coefficients clears to
$S^{r-5}$ and fits $(rE,rG)$ since $E\ge1,G\ge5$. Shorter prefixes
use the retained coordinates. The numerator $N_{k-4}$ fits level $k$.
The first five coordinates recover the point and determine $t$, so
the map to Taylor prefixes of length $k$ has finite fibres. Regularity
at the transcendental centre does not require nonvanishing at each
evaluation site.

## 2. Degree of the graph

Use the simultaneous-cap volumes $V_j$ and normalized directional
derivatives $\Phi_j$ of
[coupled incidence (20)](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).
For the image of the cap space $(a,b)$ on $K[y,z]/(H)$ write
$V(a,b)$ and $h(a,b)=\dim_K V(a,b)$, taking zero at negative caps.
Before imposing the graph relation the level-$r$ space is
$$
 \bigoplus_{j=0}^r t^j V((r-j)E,(r-j)G).
$$
For $j\ge1$ multiply $St+CR$ by
$t^{j-1}V((r-j)E-E,(r-j)G-G+1)$. The lower term fits because $CR$
has caps $(2E,2G-1)$. The leading coefficients are independent for
a basis of each multiplier space, since $S$ acts injectively on the
hypersurface ring. Taking the largest power of $t$ in any dependence
gives independence across the different $j$. Restricting to the graph
and taking its closure therefore gives
$$
 H_{\rm graph}(r)\le h(rE,rG)+
 \sum_{i=0}^{r-1}\big[h(iE,iG)-h(iE-E,iG-G+1)\big].             \tag{1}
$$
The shift $(E,G-1)$ selects a space of admissible relations. It need
not equal the actual pair of $S$.

For $h$ itself the exact difference of the ambient counts uses the
actual degrees $(d,w)$ of $H$. The first term in (1) has leading
coefficient $\Phi_4(E,G;(d,w))/4!$. The summand has leading term
$i^3\Phi_4(E,G;(d,w),(E,G-1))/3!$ by the two finite differences.
The [restricted partition calculation](filtered-incidence.md) bounds
the remaining contributions by $O(i^2)$, including at chamber walls.
Summation and normalization by $4!$ give the upper bound
$$
 T_{\rm sep}=\Phi_4(E,G;(d,w))+
             \Phi_4(E,G;(d,w),(E,G-1)).                       \tag{2}
$$

## 3. Proper cuts and the leading coefficient

For last degree $q=2,3$ let $T$ denote the retained-$c_5$ bound of
[coupled incidence (25)](coupled-incidence.md#5-the-charts-used-for-final-factors).
This bound also works for a cubic. The two equations $H,H^{[1]}$
have actual tridegrees $(d,w,0),(d,w+1,1)$ and the second is linear
in $c_5$ with coefficient $5S$. In the Taylor recurrence at offset
$j\ge2$, after removing the unknown term, the positive excesses
$i+a-4$ of factors in slot $i$ at offset $a$ are each below $j$ and
sum to at most $j$. Their denominator exponents sum to at most $j-2$.
This gives the same $S^{j-1}$ denominator after division, with
numerator bounds (24), irrespective of the number of last-slot
factors. In particular the $c_5$ degree is at most $j$.
Put $T_*=\min(T,T_{\rm sep})$ for a quadratic and $T_*=T$ for a cubic.

If $c_k$ is generically nonzero, its numerator cuts properly at level
at most $k$ on either available chart. Multiplication by the numerator
remains injective under scalar extension. A polynomial of degree below
$k$ has $c_k=0$, so the filtered section and pinned incidence bounds
charge at most $kT_*U^3$.

If $c_k$ vanishes generically, first charge the locus $B=0$, where
$B=[z^q]H$. It is a proper cut since $H$ is irreducible of positive
last degree. Its pair is at most $(d-q,w-4q)$ and it has level at
most one on both charts. This costs at most $T_*U^3$. On $B\ne0$ use
the following bounds.

* For a quadratic, the [invariant discriminant chart](quadratic-discriminant.md#6-the-invariant-case)
  gives $2V_3(\max(1,d-2),w-7)U^4$. Its prefix of length $r$ clears
  to $B^{r-1}$.
* For a cubic, the [trace argument](cubic-trace.md) bounds the degrees
  of the integral $B^jc_j$ by $(1+j(d-3),j(w-11))$. On the actual
  Taylor graph give $c_j$ level $j+1$. Multiplying the level-$r$
  space by $B^r$ is injective. A monomial with
  $\sum(j+1)m_j\le r$ then has total degree at most
  $r(d-3)+\sum m_j\le r(d-2)$ and weight at most $r(w-11)$.
  Pairing with the three basis elements $1,Bz,(Bz)^2$ adds only fixed
  shifts. We thus use $3V_3(d-2,w-11)U^4$. The extra unit in the
  total cap pays in particular for the power $c_0^r$.

Hence, in units of $U^4$, the verifier takes
$$
 \max\left\{(A/n)T_*,\quad q V_3(\max(1,d-2),w-4q+1)+T_*/U\right\}.                         \tag{3}
$$
For last degree one use (23) of coupled incidence. For any reducible
product of last degree two or three, some factor has last degree one
because every factor involves $z$. Maximize also over the sum of the
linear multiplier and that of the complementary product, recursively,
using all splits with $4q_i\le w_i\le4d_i$. This includes three
linear factors. Denote the resulting multiplier by $M_A(d,w,q)$,
with zero for the empty product.

## 4. Charging deletions on a cylinder

Let $(a,b)$ bound the sum of the actual degree pairs of deleted
factors in one phase and let $(v,W)$ bound each auxiliary. There
are no deletions if $b<4$. Otherwise replace $a$ by $\max(a,b)$,
put $E=a-1,G=b-3$ and define
$$
 \lambda=\max\{a/E,(b+1)/G\},\qquad
 J_*(a,b;v,W)=
 \min\{J(a,b;v,W),4\lambda\Phi_4(E,G;(a,b),(v,W))\}.          \tag{4}
$$
Here $J$ is the [ordinary deletion bound (27)](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains).
Both entries use the enlarged $a$.

To prove the second entry, intersect one deleted irreducible $H_i$
and its coprime auxiliary $Q_i$ in the five original coordinates.
Keep the three-dimensional intersection cycle, with generic lengths,
on components meeting $S_i=(H_i)_z\ne0$. The two-equation calculation
bounds its degree by $\Phi_4$ with the **actual** equation directions.
Indeed the bounded multiples and their intersection give the Hilbert
function bound on the scheme quotient before taking any reduction.
The [multiplicity argument](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
passes this bound to the cycle with lengths.

Adjoin $c_5$ with its own cap $r$ at level $r$, while retaining
$(rE,rG)$ on the base. On each component the cylinder Hilbert function
is exactly $r+1$ times the original. Its normalized degree is thus four
times the original, since its dimension is four. On the cylinder impose
$$
 H_i^{[1]}=\mathcal P H_i+5S_i c_5=0.
$$
This is a proper section on each retained component. Its base caps are
$(a,b+1)$, and it is linear in $c_5$. For an integer $l$ clearing the
denominator of $\lambda$, the $l$th power lies in level $l\lambda$.
Its section cycle has $l$ times the original multiplicities, by the
filtration of the quotient by successive powers of a nonzerodivisor.
Thus the section costs a factor at most $\lambda$. On $S_i\ne0$ the
linear graph equation induces an isomorphism of local rings, preserving
the local lengths and point multiplicities of the base intersection.

The retained-$c_5$ recurrence used above works also for these factors
of arbitrary last degree. Ignoring the contributions of $c_5$ to the
first two degrees only relaxes the prefix bounds. Incidence therefore
costs at most $4\lambda U^3$ times the base filtered degree.
In the chamber $E\ge G\ge1$ the mixed derivative has coefficients
$$
 \Phi_4(E,G;(d_i,w_i),(v_i,W_i))
 =\frac{G^2}{24}\left[G(d_i W_i+v_i w_i)
        +(3E-25G/12)w_i W_i\right],
$$
all nonnegative. We can now enlarge each auxiliary direction and sum
the factor directions using $(a,b)$. The ordinary bound is in its
nonnegative chamber as well. Both bounds apply to the same collection
of deletions, proving (4).

## 5. Primary and tangent phases

The primary data are $(m_4,W_4,v_4,c_4,\ell,b)$ with $b$ the
power-map parameter. Both auxiliaries use $(m,W,v,c)$ with
$v=\lfloor mA/D\rfloor$ and no further positive-order clipping.
The verifier computes the ranks from [Taylor compression](compressed-contact.md)
and the exact signed band sum. The primary cutoff $L_4$ is the least
integer with $L_4(Z-1)>DP+nR$ for jet count $Z$, total-degree moment
$P$ and local rank $R$. The margin is $m_4A-L_4-(\ell-1)(A-D)$.
The degree and weight caps $(d_0,w_0,q_0)$ are the floors of
$(v_4,W_4,c_4)/\ell$.

| Input or check | $1/8$ | $1/16$ |
|---|---:|---:|
| Primary | $(2352,2799,5399,442,47,51)$ | $(1962,2813,5921,414,39,58)$ |
| $L_4$ | 726476290689 | 398865369798 |
| Primary margin | 53 | 19089276 |
| $(d_0,w_0,q_0)$ | $(114,59,9)$ | $(151,72,10)$ |
| $M=\lfloor(L_4-1)/\ell\rfloor$ | 15456942355 | 10227317174 |
| Early auxiliary | $(11035,13030,25681,1827)$ | $(10805,15441,33166,2135)$ |
| Transition $(s,t)$ | $(65,18)$ | $(90,24)$ |
| Late auxiliary | $(66000,78200,153599,10700)$ | $(64800,92700,198907,12900)$ |

Both multiplicities satisfy $\ell^3\le54(\ell-3)^2$, so the
[single-copy cofactor bound](terminal-caps.md#paying-for-each-possible-final-product)
applies. The verifier checks the pinned cost against $C_{\rm off}/2$
where $C_{\rm off}$ is the doubled cross-order allowance. The
characteristic exceeds $k(2d_0+5)$, $3(k+1)(d_0+1)$, all support
indices, all power-map bounds and the tangent order.

For the early phase use the [ordered tangent cutoff](tangent-caps.md#2-the-cost-of-forcing-the-derivatives)
at order six. Write $\gamma=A-D+4$, $\theta=2\gamma-1$. For product
degree $\Delta=\Delta_*(G)$ the cutoff after $i$ divisions is
$$
 L_i=mA-6(\Delta+\theta)-(i-6)_+(\Delta+\gamma).
$$
In addition to the ordinary quotient loss, subtract
$6\theta Z+M\sum_{j=1}^6(Z-Z_j^-)$ from the initial surplus.
Here $Z_j^-$ counts the jets with caps
$$
 \left(\min\{v-jd_0,\lfloor(mA-6(M+\theta)-M)/D\rfloor\},
 W-jw_0,c-jq_0\right).
$$
The penalties are $10767595951851171287901188408$ and
$19435547078152737842310127088$. The tests at
$(s+1,4,1)$ and $(\lceil(t+1)/4\rceil,t+1,1)$ both have positive
margin at each rate. By monotonicity they force a deletion whenever
the current product has degree above $s$ or weight above $t$.
The resulting section vanishes to order at least seven at each
regular trajectory charged to the omitted factor. By
[multiplicity-weighted incidence](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
this divides the early deletion charge by seven in either chart.

## 6. Late phase and final maximization

Once the product fits $(s,t)$, use ordinary quotient deletion with
the late auxiliary, without a tangent discount. The table gives
upper bounds on surviving total degrees at consecutive weights
starting at $4q$.

| Rate | Last degree $q$ | Successive caps |
|---|---:|---|
| $1/8$ | 1 | 45, 43, 42, 39, 35, 25, 18, 14, 11, 10 |
| $1/8$ | 2 | 33, 19, 12, 9, 8, 7 |
| $1/8$ | 3 | none |
| $1/16$ | 1 | 60, 58, 56, 53, 50, 47, 43, 31, 24, 19, 16, 12 |
| $1/16$ | 2 | 45, 40, 34, 26, 19, 14, 11, 9 |
| $1/16$ | 3 | 11, 6, 5 |

Test one above each cap, then the first missing weight $w$ at degree
$\lceil w/4\rceil$. The last cubic test also covers $q\ge4$ since
its weight is at most sixteen and its degree at most four. All
tests use the ordinary allowance $\gamma$ except the eighth-rate
boundary $(13,10,2)$. There apply the [second derivative alternative](tangent-caps.md#4-a-later-phase-and-the-second-derivative)
with $u=5000000$. The two tests use
$$
 (\gamma-u,Dd-w),\qquad
 (\gamma,\max\{Dd-w,D-4+4(A-u)+5(D-4-u)_+\})
$$
as allowance and degree lower bound. These cover larger degrees at
the same weight because the lower bound is nondecreasing and the
support shrinks. Multiplying the auxiliary by $G_{Y_4Y_4}$ covers
its exceptional trajectories. This coefficient omits $Y_4$, so it
is coprime to every remaining factor. To pay for the multiplication,
add the entire transition pair $(s,t)$ to the late auxiliary caps
at both rates.

For each allowed final $(d,w,q)$, including $(0,0,0)$, compute
$$
 \frac{C_{\rm off}}2+
 \frac{U^3}{7}J_*(d_0-d,w_0-w;v_e,W_e)+
 U^3J_*(s-d,t-w;v_l+s,W_l+t)+U^4 M_A(d,w,q).
$$
The subscripts $e,l$ refer to early and late supports. The early
allowance conservatively includes degrees later spent in the late
phase. Both $J_*$ terms enlarge their first argument as in (4).
Use the maximum of the complete sums, so the degrees deducted from
both deletion allowances belong to the product being charged.

| Check | $1/8$ | $1/16$ |
|---|---:|---:|
| Late tests | 20 | 26 |
| Smallest margin at | $(20,9,2)$ | $(20,12,2)$ |
| Smallest margin | 586396348709487654842272348156 | 1128235770567177036307539960 |
| Cells including empty | 344 | 643 |
| Maximizer | $(19,9,2)$ | $(24,12,1)$ |
| Ceiling | 153361489027220016611852633941351423581 | 148561193694505522621617210273659617953 |
| Budget slack | 733698594738639816969520585550100904 | 5533993927453133807204944253241906532 |

Both ceilings are below the smallest budget
$154095187621958656428822154526901524485$. This proves the stated
safety bounds. At one fewer agreement the fixed eighth-rate primary
margin is $-2253$ and the sixteenth-rate late margin at $(20,12,2)$
is $-98705933684637338432774819$. These failures concern the
particular certificates only.

## Reproduction

From the repository root run
[the verifier](../../../scripts/probes/fourth_order_lists/separant_caps.py)
with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/separant_caps.py
```

It checks (2) against fourth finite differences of the counting bound
(1) on two successive windows of the step-12 subsequence, at 180
distinct quadratic degree pairs. This is a numerical cross-check of
the degree formula. It then regenerates all six support ranks and
emits one JSON record per rate with the margins, charges and
adjacent-agreement tests. The algebraic geometry and its application
to these thresholds are written arguments.
