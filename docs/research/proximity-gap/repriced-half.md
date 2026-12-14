# Half-rate interpolation with prices selected at a nearby agreement count

For $n=2^{30}$ and $k=2^{29}$, take any injective grid over a prime
field $p\ge P_{\rm BLS}$, any positive interleaving width and any
received word. At most $\lfloor p/2^{128}\rfloor$ messages have at
least **723,108,067 agreements**. Thus **350,633,757 errors** are
safe and first failure is at least **350,633,758**. This gains
36,933 errors over [the previous signed schedule](signed-half.md).
The proof is written with an [exact arithmetic verifier](../../../scripts/probes/fourth_order_lists/repriced_half.py).
The exact first failure and an end-to-end Lean proof remain open.

## The primary equations

Put $A=723108067$, $D=k-1$, $\gamma=A-D+4=186237160$. Use the
[packed scalar reduction](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Packing in powers of an indeterminate preserves distinctness and
joint agreement. For a nonempty list mark $A$ hits per word.
In the five Hasse jet variables use total degree $t$, degree $x$
in the four positive slots, derivative weight with slot weights
$0,1,2,3,4$ and grade $3t+2x$. A support $(m,W,v,c,C)$ has local
order $m$ and caps on weight, $t$, last exponent and grade respectively.

Apply [Hermite trajectory rank](hermite-trajectory-rank.md) at
multiplicity $\ell=40$ to the down-set
$(2480,1853,3317,337,11681)$. Write $Z,P,U$ for its jet count
and sums of total degrees and weights, $R$ for the enlarged
[triangular rank](triangular-contact.md#formula). The exact values are
$$
 \begin{aligned}
 Z&=51519425945218,& R&=33914362938594762,\\
 P&=103680598061743575,& U&=75079176428155888,\\
 C_0&=DP-U+nR=92078366980838670677216825,\\
 L&=mA-\tfrac{65}{2}\gamma=1787255298460,\\
 (Z-1)L-C_0&=13368006267248995,& Z-\lfloor C_0/L\rfloor&=7481 .
 \end{aligned}
$$
The strict comparison fails one agreement lower on this fixed
support. Since $Dv<L_0=1+\lfloor C_0/(Z-1)\rfloor=1787255298201\le L$,
choose two equations independent over the function field with
polynomial coefficients, discounted degree below $L_0$ and order at
least 40 on every listed jet. Discounted degree assigns weight one
to $X$ and $D-i$ to $Y_i$. The ordinary cutoff is at most $L_0+W$.

As in [the Hermite decomposition](hermite-half.md#increasing-primary-multiplicity),
take the squarefree product of the primitive common irreducible
last-slot factors of minimum exponent at least 40. The caps are
$(82,46)$ in total degree and weight. The discounted degree of the
product times 40 is below $L_0$ by additivity and primitivity. In
particular each factor has discounted degree plus four below $p$.
Off this product divide out its factors to the actual common powers.
Independence and order 40 there persist and the reduced pair has
no further common last-slot factor of minimum exponent 40. Use the
original caps in the [primary cylinder](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
bound. The compressed caps are $(165,92)$ and the verifier checks
4,952 cofactor inequalities including endpoint repetitions.

## Deletion comparisons

Reserve the initial singular locus, including factor intersections.
For the current nonempty product write $(d,w,q,\mu)$ for its actual
total degree, weight, last degree and grade, and
$\Delta=dD-w+e$ for its discounted degree, $e\ge0$. The forward
orders $g_a$ lie in $[0,d+w]$ by
[primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary).
On any $A$ hits per regular trajectory their sum is at most
$\Delta+\gamma$ by the [separant bound](dual-sixteenth.md#the-dual-comparison).
A comparison on the full remaining population supplies an equation
missing at least one factor. Cut on that factor, delete it and restart.
Whenever two subpopulations use separate equations below, the product
is irreducible and each cut is proper on that same factor.

### Ordinary tests

Use the [width count](stopped-half.md#shared-parameters-and-width-count)
with zero excess lower bound, slope $\lfloor6\eta/D\rfloor/6$ and
allowance $\eta=\gamma$ except as specified. The following are the
[Hermite supports](hermite-half.md#increasing-primary-multiplicity)
with an additional Middle variant changing only the fourth-degree cap.

| Support | $(m,W,v,c,C)$ |
|---|---|
| Light | $(2200,1592,2966,300,10386)$ |
| Low contact | $(1100,796,1483,116,5193)$ |
| Middle | $(256000,184320,345088,26112,1208320)$ |
| Middle variant | $(256000,184320,345088,27904,1208320)$ |
| Adaptive | $(384000,276864,517632,36864,1812096)$ |
| Linear | $(5120000,3748800,6897440,695200,24155200)$ |

The table lists lower bounds on the four degrees. The last column
is the surplus after loss divided by $mZ$ and rounded down.

| Support | $(d',w',q',\mu')$ | Allowance | Floor |
|---|---|---|---:|
| Light | $(3,12,2,15)$ | $\gamma$ | 103929 |
| Light | $(4,12,1,12)$ | $\gamma$ | 117879 |
| Low contact | $(1,4,1,3)$ | 4 | 2114937 |
| Middle | $(40,4,1,120)$ | $\gamma$ | 436333 |
| Middle | $(2,8,2,6)$ | 132688837 | 251327 |
| Middle | $(14,9,2,42)$ | $\gamma$ | 3912 |
| Middle variant | $(8,10,2,24)$ | $\gamma$ | 2447 |
| Adaptive | $(19,8,2,57)$ | $\gamma$ | 12993 |
| Linear | $(24,7,1,72)$ | $\gamma$ | 50191 |
| Linear | $(20,8,1,60)$ | $\gamma$ | 16588 |
| Linear | $(15,9,1,45)$ | $\gamma$ | 835 |
| Linear | $(9,10,1,27)$ | $\gamma$ | 9382 |
| Linear | $(6,11,1,18)$ | $\gamma$ | 138840 |

### Signed tests

Use [the signed quotient comparison](signed-half.md#one-comparison-for-an-entire-excess-interval).
For caps $(W,v,c,C)$ the multiplier caps are
$(W-w,v-d,c-q,C-\mu)$. Write primes for their moments and enlarged
local ranks. Use the exact triangular equality on each space with
arbitrary local coefficient powers. At fixed $t$ the grade bound is
a bound on $x$, and ordinate translation preserves both supports.
With intercept $b$ and price $\alpha$, put
$$
 T_\alpha(g)=n\big[R(b-\alpha g)-R'(b-(\alpha+1)g)\big].
$$
The sufficient positive surplus is
$$
 F(A,e)=(bA-\alpha(\Delta+\gamma))(Z-Z')
 -D(P-P')+U-U'+\Delta Z'-\max_{0\le g\le d+w}T_\alpha(g).
$$
This works for reducible products by the same multiplication argument
under the contrary assumption that all vanishing equations are
multiples of the product. It permits signed global cutoffs, and
[differential cuts](differential-cuts.md#the-count) use only the
auxiliary jet caps over the function field.

Select prices at $A_0=723120000$. Set $e_0=10^9$ for $(16,8,1)$
and zero otherwise. With $j$ from the table use $b=m+j\alpha$,
including in the trial at $\lambda$. Set
$$
 \lambda=\left\lfloor\frac{Z'}{Z-Z'}\right\rfloor,\quad
 g_0=\left\lfloor\frac{dD-w+e_0+A_0-D+4}{A_0}\right\rfloor,\quad
 \alpha=\lambda-\max\left(0,\left\lfloor
 \frac{T_\lambda(g_0)-T_\lambda(g_0+1)}{A_0(Z-Z')}
 \right\rfloor\right).
$$
Check $0<\alpha\le\lambda$, $b>(\alpha+1)(d+w)$ and all integer
contacts through $d+w$. Holding the selected prices fixed gives
$$
 F(A,e)=F(A_0,e_0)+(A-A_0)(b-\alpha)(Z-Z')
                   +(e-e_0)(Z'-\alpha(Z-Z')).
$$
The final coefficient is nonnegative, so the normalized floor at
$e_0$ with denominator $(b-\alpha)(Z-Z')$ drops by exactly 11933.
Every comparison therefore covers the full interval $e\ge e_0$.

The parameters below are physical integers. For $q=1$ take
$v=3400000$. For $q=2$ take $v=340000$ except at weight eight,
where $v=485714$. For the row marked by a star, take degrees
3 through 12 at weight nine and 3 through 6 at weights ten and eleven.
Use $j$ from $(3,4,4,5,6,7,8,8,9,10)$ indexed by $d-3$ from zero.

| $q$ | $w$ | $d$ | Grade condition | $(m,W,c,C)$ | $j$ |
|---:|---:|---|---|---|---:|
| 1 | 8 | 16 | all | $(2517750,1947150,385650,11910050)$ | 13 |
| 1 | 8 | 18–19 | all | $(2517750,1947150,385650,11910050)$ | 14 |
| 1 | 9 | 10 | all | $(2504000,1685000,319000,11900000)$ | 8 |
| 1 | 9 | 11 | all | $(2504000,1700000,319000,11900000)$ | 9 |
| 1 | 9 | 12 | $\mu\le44$ | $(2504000,1730000,319000,12000000)$ | 10 |
| 1 | 9 | 12 | $\mu\ge45$ | $(2504000,1730000,319000,11900000)$ | 10 |
| 1 | 9 | 13 | all | $(2513000,1750000,323000,11900000)$ | 10 |
| 1 | 9 | 14 | $\mu\le50$ | $(2504000,1775000,323000,12000000)$ | 11 |
| 1 | 9 | 14 | $\mu\ge51$ | $(2513000,1775000,323000,11875000)$ | 11 |
| 1 | 10 | 7–8 | all | $(2504000,1550000,285000,11987500)$ | 6 |
| 2 | 8 | 17–18 | all | $(360714,269285,29142,1714285)$ | $d-4$ |
| 2 | 9–11 | star | all | $(250400,168550,20250,1198750)$ | star |
| 2 | 9 | 13 | all | $(252000,172500,20250,1187000)$ | 10 |
| 2 | 10–11 | 7 | all | $(250400,168550,20250,1198750)$ | 5 |

Test $\max(3d,15)\le\mu\le\min(5d,3d+2w)$ by $x\le t,w$ and the
need for at least three positive letters at weight nine or more.
Every weight-eight row here has $3d\ge15$. The 178 linear grades
and 4,043 contacts have minimum floor 272 at
$(d,w,\mu,g)=(13,9,57,10)$ with $\alpha=41282,b=2925820$.
The 284 quadratic grades and 5,515 contacts have minimum floor 2545
at $(10,9,48,8)$ with $\alpha=3961,b=282088$.

## Exhausting the cases

Follow [the deletion procedure](half-cuts.md#which-factors-are-removed).
At $w\ge12$, Light applies using the first ordinary row for $q\ge2$
or the second for $q=1$. There must be at least three positive
letters at weight twelve, and $w\le3d+q$. At $w\le11$ we have
$1\le q\le2$ since $4q\le w$.

For $q=2$, at weight nine apply ordinary Middle for $d\ge14$.
At weights ten and eleven use its variant for $d\ge8$. In both
cases the signed table covers all lower degrees starting at three.
At weight eight let $M$ be the ordinate degree of the coefficient
of $Y_4^2$, which involves only $X,Y_0$.

* If $M\le9$, apply the
  [frequency estimate](split-covariance-half.md#setup-and-first-comparisons)
  with Middle and allowance $\Gamma+8=132688837$. The verifier
  checks $0<2(3A-4D+8)\le\Gamma+8<\gamma$ and the frequency
  inequalities $n^2-14\ge n(A-D)$ and $150A+300kn<n^2A$.
* Otherwise apply ordinary Adaptive for $d\ge19$ and signed
  Adaptive for $d=17,18$.
* For $d\le16$ we now have $10\le M\le d-2\le14$. If the product
  splits, take the [two weight-four counts](split-covariance-half.md#setup-and-first-comparisons).
  Their isolated charges sum to at most
  $828459834562916889965387259049704384$, within the single
  weight-four allowance. If irreducible use the
  [weighted covariance comparisons](weighted-curvature.md#quadratic-covariance)
  on one quarter of Adaptive, with the same four bands in $M$.
  The 369 local checks and the covariance inequalities are replayed
  at the present $A$. The non-tight and weighted floors are
  $10457,10072$ for $M=10,11$, then $23911,24271$ for $M=12$,
  $16570,22858$ for $M=13$ and $10417,29954$ for $M=14$.

For $q=1$, ordinary Middle handles $d\ge40$. Below that, apply the
ordinary Linear rows at their thresholds and the signed rows at
their exact degrees. Two special cases at weight eight complete
the comparisons.

* At degree 17 use [the separate degree-seventeen proof](seventeen-linear.md)
  at the present $A$. For $e\ge600000000$ it takes a signed
  chain on full Linear, with minimum floor 46820. Below that split
  use the same factor-dependent choice of gap and moment as there.
  The verifier repeats all 303 duals and 665,099 local tests with
  minimum moment floor 1131616. The non-tight and tight floors on
  half supports are $56085,46671$ and $49476,35341$ at lower
  grades 51 and 56 respectively. This gives one deletion, with
  the two smaller cuts and at most 14 coefficient roots included
  in its population bound.
* At degree 16 and $e<10^9$ use the
  [retained linear factor](weighted-curvature.md#retained-linear-factor)
  with gap $13700000$ and moment $45408/100000$. Rechecking the
  233 duals gives minimum floor 4774883. The two interpolation
  floors on one sixteenth of Linear are 10820 and 42917. For high
  contact these two cuts plus 13 exceptions cost
  $75237704433533940488504030896656893$, below the full allowance
  $601901635468271523908032247173255026$. The signed table handles
  the disjoint case $e\ge10^9$.

Thus the remaining isolated degrees for weights four through eleven
have caps $39,39,39,23,16,9,6,5$. Use Low contact with allowance
four on solved factors for words of contact sum at most $\Delta+4$.
Above this threshold [saturated contact](saturated-contact.md)
gives four independent Taylor gradients. This split includes the
retained degree-sixteen case. The degree-seventeen deletion already
counts its entire regular population.

## Population and arithmetic

Recompute the [Hermite ledger](hermite-half.md#population) with
$B=kn/A$ and $K_2=1+2B+4B^2$ using the actual primary weight 1853.
With the [threefold and deletion charges](half-cuts.md#charges)
the common terms are
$$
 C_3(82,46)+47n^2+J_{\rm Light}(82,46)
 +V_4(3317,1853)K_2+C_3(165,92)+J_{\rm Middle}(82,11).
$$
These cover the singular locus, exceptions, Light, the exterior
population and Middle. The reserve covers the frequency exceptions
and at most 14 excluded roots in the covariance case. There are at
most 46 deletions since each spends positive weight. The Light
allowance also covers Low contact on distinct factors. Middle starts
at weight at most eleven, and its variant and the quadratic signed
supports at weights nine through eleven fit its total degree and
weight caps. These charges add over disjoint sets of deleted factors
by linearity in their caps.

For an Adaptive or Linear deletion, the empty remainder or the
weight-four case, add
$$
 2J_{\rm Adaptive}(82,8)+
 \max\{J_{\rm Linear}(39,11),\ \text{single weight-four allowance}\}.
$$
At weight eight an Adaptive deletion leaves weight at most four,
or two subpopulation comparisons finish the same irreducible
product. A Linear deletion removes the only remaining factor.
In particular the degree-seventeen charge
$4256121536016157611667414901888778254$ fits
$J_{\rm Linear}(39,11)=23986409021578639319305904974158888960$.
The total ceiling here is **32234038290191687835659783222058496431**.

For a final isolated factor add the maximum of the same 166 cases
as in the Hermite ledger. At weights eight and nine use the
[previous isolated charges](stronger-linear-half.md#population-and-verification)
with the degree-sixteen allowance above. At other weights take
$\Phi_4(\max(1,d-1),w-3;(d,w))(k+4)^4$.
The maximum is still at $(15,8)$, with total ceiling
**151517646469936226442600702977856029578**.
This leaves $2577541152022429986221451549045494907$ below the
minimum budget $\lfloor P_{\rm BLS}/2^{128}\rfloor$.

The [primary hypotheses](isolated-half.md#inputs-and-primary-interpolation)
use power parameter 47 and $40^3\le54(40-3)^2$, with the Hermite
comparison supplying multiplicity directly. All necessary derivative
indices, power-map exponents and $L_0+5$ are below the characteristic.
In the [differential count](differential-cuts.md#the-count) we have
$6A\ge n$, $10(A-k)\ge n$, and all starting levels including the
doubled primary caps are at most $6897440<k-2600$. The threefold
charges with cut multipliers are below $p$. The isolated estimates
use the separate four-section argument. Run from the repository
root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/repriced_half.py
