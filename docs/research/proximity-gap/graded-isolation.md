# A third degree bound for isolated Taylor intersections at half rate

For $n=2^{30}$, $k=2^{29}$ and any injective grid over a prime field
of order $p\ge P_{\rm BLS}$, at every positive interleaving width,
**350,292,339 errors are safe**. The first failing error count is at
least **350,292,340**, an improvement of 22,339 over
[isolated trajectories](isolated-half.md). This is a computer-assisted
written bound. The exact first failure remains open.

The new case is a last factor of degree thirteen and weight eight. If
its graded degree is large, division removes enough monomials to pass
the auxiliary interpolation test. Otherwise its terms of degree thirteen
have low derivative weight. This restricts the four Taylor equations
simultaneously and lowers their intersection cost.

## Parameters and interpolation

Use the [primary hypotheses and packing](isolated-half.md#inputs-and-primary-interpolation)
with $A=723449485$ agreements, $D=k-1$, $B=kn/A$ and
$\gamma=A-D+4=186578578$. Packing with an indeterminate preserves
the common agreement sites and distinctness of interleaved words.
For a monomial in $Y_0,\ldots,Y_4$, let $t$ be total degree, $a$ its
weight with weights $0,1,2,3,4$, and $x$ its degree in the four
positive-order variables. Use local order $m$ and caps
$(a,t,\deg_{Y_4},3t+2x)\le(W,v,c,C)$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Light | 1000 | 724 | 1348 | 100 | 4721 |
| Middle | 6000 | 4344 | 8088 | 570 | 28326 |
| Linear | 32000 | 23168 | 43136 | 4272 | 151072 |
| Isolated | 120000 | 86880 | 161760 | 16020 | 566520 |

Write $Z,P,U$ for the count and sums of $t,a$ on a support and
$R$ for its [unrestricted local rank](clipped-rank.md). With primary
multiplicity $\ell=35$ and power parameter 47 the cutoff is
$L_4=m_4 A-(\ell-1)(A-D)=1679293628534$. The primary margin
$L_4(Z_4-1)-DP_4-nR_4$ is $190263522670034158266$. The squarefree
exceptional product has degree and weight bounded by
$(d_0,w_0)=(88,48)$. The verifier checks the primary inequalities,
including $Dv_4<L_4$ and the characteristic bounds for Taylor orders.

For a current product $G$ write $(d,w,q)$ for its total degree,
weight and degree in $Y_4$. Thus $4q\le w\le3d+q\le4d$.
Write $\Delta=\Delta_*(G)$ for the degree with weights $1$ on $X$
and $D-j$ on $Y_j$. Let $\sigma$ be the contact sum on a fixed
choice of $A$ hits for each trajectory. Use the
[quotient test](graded-tilt.md#the-quotient-test) with
$\sigma\le\Delta+\eta$, $\Delta+w\ge Dd+e$ and
$\mu(G)=\deg_{3t+2x}G\ge\mu_0$. Unless specified otherwise take
$(\eta,e,\mu_0)=(\gamma,0,3d)$.

At quotient step $i\ge1$ the loss is bounded by summing
$(z+\eta)_+-z_+$, where $z=mA+W-i(Dd+e+\eta)-Dt$, under the
four caps reduced by $i(w,d,q,\mu_0)$. The comparison first uses
the actual graded degree in both sources, then enlarges the support
for this nonnegative difference. A strict surplus over the total
loss lets us delete a factor by the
[regular-trajectory argument](isolated-half.md#deletions-and-source-widths).

The initial surplus has signed lower bound $mAZ-DP+U-nR$.
For the isolated support we improve this bound. The true coefficient
width $(mA-Dt+a)_+$ exceeds its signed value by
$(Dt-mA-a)_+\ge(Dt-mA-W)_+$. With $z_t$ the number of retained
monomials of degree exactly $t$, add
$$
                 \sum_t z_t(Dt-mA-W)_+
                 =58085719975400265194341909796.
$$
Successive differences of the original clipped prefix counts give
$z_t$. The local rank remains unrestricted.

## Choosing deletions

For $q\ge2$ use the
[higher-product contact bounds](isolated-half.md#products-with-last-degree-at-least-two).

* For $w\ge12$ the light support passes at $(3,12,2)$, sufficient
  because $4d\ge w$.
* For $w=8$ use the middle support. Through degree eleven use
  $(2,8,2)$ with the hit-frequency allowance $\Gamma+8=132754046$.
  From degree twelve use $(12,8,2)$ with ordinary contact.
* For $9\le w\le11$ use the middle support at $(3,9,2)$ with
  $u=10000000$. Either the allowance $\gamma-u$ works or a witness
  forces $\Delta\ge D-4+4(A-u)$. In the latter case use ordinary
  contact and $Dd+e=\max(Dd,D-4+4(A-u)+w)$, nondecreasing in both
  degrees. At the test boundary $e=1780056123$.

For $q=1$ only one irreducible factor remains. The linear support
passes at one degree above each entry below. It also passes at
$(3,10,1)$, covering every $w\ge10$ since $w\le3d+1$.

| Weight $w$ | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| Largest $d$ for a possible contact split | 26 | 24 | 21 | 18 | 13 | 7 |

At $(13,8,1)$, if $\mu(G)\ge43$, delete the factor using the
isolated support with $\mu_0=43$. Otherwise retain it for the
contact split. On every retained factor, delete the trajectories with
$\sigma\le\Delta+4$ using the light test at $(1,4,1)$ with
$\eta=4$. The loss decreases as the covered degrees increase. Count
the remaining trajectories by four independent Taylor equations.
The split is made only on the last factor, so no later deletion
depends on which population was counted.

| Tests | Minimum surplus minus loss |
|---|---:|
| Light, higher product | 85691565245640383370 |
| Middle | 277612570999204618475574 |
| Linear | 18016053005933288472045275699 |
| Isolated with $\mu_0=43$ | 535982600261647827819349232 |
| Light, allowance four | 1152860845798972787478 |

## An additional degree on the retained graph

Consider the remaining $(13,8,1)$ factor $H=S Y_4-P_0$. Now
$\mu(H)\le42$. At $t=13$ we have $39+2x\le42$, hence $x\le1$
and $a\le4$. At $t\le12$ we have $a\le8$. Consequently
$\lambda=4t+a$ is at most 56 throughout $H$ and at most 48 in $S$.

Work over the function field of the transcendental Taylor centre.
On $S\ne0$ retain $Y_4$ and use the trajectory derivation
$\mathcal D X=1$, $\mathcal D Y_i=(i+1)Y_{i+1}$ for $i<4$ and
$$
 S\mathcal D Y_4=-H_X-\sum_{i<4}(i+1)Y_{i+1}H_{Y_i}.
$$
The right side has $\lambda$-degree at most 57. Since $Y_4$ has
degree eight, $S\mathcal D$ raises degree by at most
$\max(48+1,57-8)=49$. Also $\mathcal D S$ is polynomial of degree
at most 49 since $S$ omits $Y_4$. This works even if $S$ involves $Y_3$.

Write $c_{4+h}=N_h/S^h$. Starting at $N_0=Y_4$, the recurrence is
$$
 (5+h)N_{h+1}=S\mathcal D N_h-hN_h\mathcal D S .
$$
Combining with the [two existing bounds](isolated-half.md#counting-isolated-trajectories)
gives degrees at most $(1+12h,4+5h,8+49h)$ in $(t,a,\lambda)$.
Thus the numerators for $c_k,\ldots,c_{k+3}$ all belong to level
$k+4$ in the filtration with caps
$$
                   t\le12r,\qquad a\le5r,\qquad 4t+a\le49r.
$$
For $\sigma>\Delta+4$, [saturated contact](saturated-contact.md)
gives four independent differentials on the regular graph at each
target point. Multiplying by powers of the nonzero $S$ preserves
independence at the zeros. Each successive section is therefore proper
on components through those points. The regular recurrence determines
a word from its initial coordinates.

## Filtered degree of the graph

Let $C(r)$ count the level-$r$ monomials. Let $C^-(r)$ use the
same caps decreased by $(13,8,56)$. Multiplication by $H$ injects
the latter space into the former, so the Hilbert function on the
graph is at most $C(r)-C^-(r)$. The bound remains valid if the actual
third degree of $H$ is smaller.

For each weight $a$, let $p(a)$ count partitions into parts
$1,2,3,4$ and $u(a)$ count all parts over these partitions.
The generating series are
$$
 P(z)=\prod_{i=1}^4(1-z^i)^{-1},\qquad
 P(z)\sum_{i=1}^4\frac{z^i}{1-z^i}.
$$
At one, the leading pole coefficients are $1/24$ and
$(25/12)/24$, and all other poles have lower order. Hence
$p(a)=a^3/144+O(a^2)$ and $u(a)=25a^4/6912+O(a^3)$.
For a total-degree cap $T\ge a$ the layer has
$(T+1)p(a)-u(a)$ monomials by filling out the $Y_0$ exponent.

With $L=\lfloor(49r-a)/4\rfloor$ the two total-degree caps are
$\min(12r,L)$ and $\min(12r-13,L-14)$. Both exceed $a$ on their
respective layers for large $r$. On the common range $0\le a\le5r-8$
their difference is thirteen below $a=r$ and fourteen above it,
apart from boundedly many transition layers contributing $O(r^3)$.
The eight additional layers have $a=5r+O(1)$ and $T=11r+O(1)$.
Summing and normalizing by $4!/r^4$ gives the upper bound
$$
 T_*(13,8)=
 \frac{13+14(5^4-1)}{24}
 +\frac{8\cdot5^3}{6}\left(11-\frac{25}{48}\cdot5\right)
 =\frac{126997}{72}.
$$
The simultaneous caps define a rational polyhedral cone. The
[filtered section inequality](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
therefore applies to the successive proper cuts. The isolated charge
is $T_*(13,8)(k+4)^4=146534698621151471135005968993781765536$.
For all other retained cells let $T_*(d,w)$ be the original
two-cap degree from [isolated trajectories](isolated-half.md#counting-isolated-trajectories).

## Joint incidence count

Use the [conditional accounting](isolated-half.md#incidence-accounting).
Write $O(r)$ for the single-copy outside bound with weight cap
$\max(4\ell,1714-\ell r)$ when the initial product weight is $r$.
Dividing by the common powers preserves independence and multiplicity
away from that product. The pinned cost is checked for each cap.
Reserve $X_0=49n^2$ for frequency exceptions and
$$
 C_{\rm sing}=\Phi_4(87,44;(88,48),(87,44))\sum_{i=0}^3(2B)^i
$$
for singular points of the initial product. Let $J_L,J_M,J_A,J_I$
denote the [deletion multipliers](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains)
for the light, middle, linear and isolated supports.

Without a contact split the linear support dominates the light and
middle deletion degrees. The isolated support can be used only once
on the final $(13,8)$ factor. An upper bound is therefore
$$
 O(0)+C_{\rm sing}+X_0+B^3[J_A(88,48)+J_I(13,8)],
$$
with ceiling $136608907670245699822049265127212208079$.

For a contact split on $(d,w)$ with $w\ge8$, every earlier product
has weight at least $w+4\ge12$ because every removed factor involves
$Y_4$. Thus all earlier deletions used the light support. For $w<8$
the middle support dominates the earlier choices. Set $J_*=J_L$ or
$J_M$ respectively. The joint bound is
$$
 O(r)+C_{\rm sing}+X_0+B^3[J_*(88-d,r-w)+J_L(\max(d,w),w)]
 +(k+4)^4 T_*(d,w).
$$
The first term inside the brackets uses the remaining degree budgets
after reserving the terminal factor. In the second term raising $d$
to at least $w$ ensures nonnegative directional coefficients.

Enumerate $\lceil w/4\rceil\le d$ through the displayed caps and
$w\le r\le48$, skipping $0<r-w<4$. The maximum over 4,139 cells
occurs at $(d,w,r)=(13,8,8)$, with no earlier deletion. The complete
ceiling, rounding after addition, is
$$
 153600080570188227599839578806739006132
 <154095187621958656428822154526901524485
 =\lfloor P_{\rm BLS}/2^{128}\rfloor.
$$

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/graded_isolation.py)
from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/graded_isolation.py
```

It recomputes all five support ranks and moments, the quotient losses,
the graph degree and the conditional maximum. Small monomial enumerations
and fourth differences along four progressions check the degree calculation.
At one fewer agreement the corrected isolated margin is
$-893349428493841157415123040$. This only limits this certificate.
