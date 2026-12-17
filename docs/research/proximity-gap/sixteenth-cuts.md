# Differential cuts at rate one sixteenth

At length $n=2^{30}$ and dimension $k=2^{26}$, take any injective
grid in a prime field of size $p\ge P_{\rm BLS}$. For every positive
interleaving width and every received word, **204,347,883 agreements**
suffice for list size at most $\lfloor p/2^{128}\rfloor$. Thus the
first failure is at least **869,393,942**, improving the
[shared weight bound](shared-weight.md) by 65,451 errors. This is a
computer-assisted written proof. The exact threshold remains open.

The [differential cut theorem](differential-cuts.md#the-count) counts
all regular trajectories in each intersection. This allows the same
calculation on both sides of the contact split in the previous
proof. Early deletions use a small support. Only after the remaining
weight has dropped to 34 do we use the largest support, whose degree
would be too expensive on the full exceptional product.

## The interpolation tests

Use [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
and work at a transcendental Taylor centre over $K=F(X)$. Write
$A=204347883$, $D=k-1$ and $\gamma=A-D+4$. Use the
[discounted cutoff and ordinary quotient tests](primary-cylinder.md#the-two-supports).
Each row gives $(m,W,v,c)$ for multiplicity, derivative weight,
total jet degree and last degree. The last support also imposes
$x\le300720$, where $x$ is the total number of positive-order factors
in a monomial, counted with multiplicity.

| Support | Tuple | Local rank |
|---|---|---:|
| Primary | $(1962,2813,5943,414)$ | 75963640644040231 |
| Early | $(1100,1590,3355,235)$ | $2448144235475058$ |
| Middle | $(10805,15441,33166,2135)$ | 2051934153526218794439 |
| Late | $(240000,350640,730800,51840)$ | $269080478616079176519529329004$ |

For primary multiplicity $\ell=16$, the strict cutoff
$L=398861940503$ gives $mA-L-15\gamma=10020583$. The interpolating
family therefore vanishes to the required order. Let $G$ be the
squarefree product of all common factors involving $Y_4$ whose
minimum multiplicity is at least 16. Since $G^{16}$ divides each
nonzero member, the initial caps are
$(d_0,w_0,q_0)=(371,175,25)$. The three coordinates denote total
jet degree, derivative weight and degree in $Y_4$.

Run the following tests on the remaining squarefree product, starting
with $G$. A positive surplus over the ordinary loss gives an auxiliary
polynomial missing at least one factor. Delete one such factor and
restart. Use the earliest applicable test. Monotonicity of loss in
the three degrees allows each boundary to cover all larger triples.

1. Use the early support at $(161,4,1)$ and $(11,42,1)$. A factor
   involving $Y_4$ has weight at least four and total degree at least
   one fourth of its weight. On leaving this step the pair is at most
   $(160,41)$.
2. In the [verifier](../../../scripts/probes/fourth_order_lists/sixteenth_cuts.py),
   row $q$ of `CAPS` begins at weight $4q$. Test one degree above each
   entry, the first weight beyond each row and $(8,32,8)$. The
   remaining triple is bounded by $(133,34,7)$.
3. At the 32 triples `CUTS`, use the late support to exclude the
   indicated degree and all higher degrees at that same weight and
   last degree. The [clipped quotient calculation](clipped-rank.md#quotients)
   keeps $x\le300720$ throughout. This is a valid enlargement since
   the positive-order degree of the product is nonnegative.
   Recompute the source moments and rank by the
   [triangular count](triangular-count.md). Here $Dv\le m(A-1)$,
   so the signed width already counts every column exactly.

The early and middle tests refund negative widths from the first
layer above $(mA+W)/D$. The late test at $(53,27,3)$ has the smallest
margin, $1365950098076158315297594989938$. At one fewer agreement the same test has margin
$-2138847293799364416684608893562$. This adjacent failure concerns only this choice of support
and boundary.

## The charts and their costs

Set $B=kn/A$, $K_2=4B^2+2B+1$, $L_3=k+80$, $L_4=k+260$ and
$C=4L_3^3+K_2$. Write $V_h$ for the simultaneous-cap volume in
slots zero through $h$, and use the mixed degree $\Phi$ of
[the primary cylinder](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product).
Define
$$
 P(V,T)=\Phi(V,T+1;V,T;V,T),\qquad
 J(V,T)=V_3(V,T+1)C+V_2(V,T+1)K_2 .
$$
On a three-dimensional component use the
[retained Taylor coefficient chart](differential-cuts.md#a-three-dimensional-component)
with caps dominating the total degree and one above the weight
of its regular equation. Its open part costs $4L_3^3$ per unit
of base degree. The
[complementary section](differential-cuts.md#applying-the-open-charts)
costs $K_2$ more, giving $C$.

The leading equation in slots zero through three has degree pair
bounded by $(V,T)$. Allow weight $T+1$ even if the compressed
equation omits $Y_4$ entirely. Its leading coefficient in $Y_3$
is covered by the previous lower-dimensional stratification at
cost $V_2(V,T+1)K_2$, including the case of an equation omitting
$Y_3$. The remaining hypersurface costs at most $V_3(V,T+1)C$ by
a level-one cut and the order-three chart. This proves the bound
$J$.

Let $(d,w,q)$ denote the terminal triple, including the empty
triple. Charge three classes of trajectories.

* **Away from the initial product.** Divide out its factors to
  their actual minimum exponents. As in
  [conditional accounting](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product)
  this preserves the required vanishing order away from $G=0$.
  Since the terminal product divides $G$, use residual caps
  $(5943-16d,2813-16w)$ and compressed caps
  $(V,T)=(742-2d,351-2w)$. Charge
  $V_4(5943,2813)K_2+J(V,T)+P(V,T)C$.
  For the proper intersections use the actual factor pairs and the
  cofactor inequalities of the primary cylinder. The verifier tests
  every weight subtraction through 34 at the degree endpoints
  0 and 133, including all permitted multiplicities and factor
  weights. No discount for local intersection multiplicity is needed.
* **Singular points of the initial product.** Include all pairwise
  intersections, even with factors subsequently deleted. Unless
  $G=1$, the equations $G$ and $G_{Y_4}$ are coprime by
  squarefreeness and $q_0<p$. Their degrees fit the directions
  $(d_0,w_0)$ on the regular charts with caps $(d_0,w_0+1)$.
  Add $J(d_0,w_0)+P(d_0,w_0)C$.
* **Regular points of the initial product.** Each lies on just one
  factor. Use the next two estimates according to whether that
  factor is deleted or retained.

For the deleted factors of one stage, let $(s,t)$ bound their
aggregate degree and weight. The three successive bounds are
$$
 (371-d,175-w),\qquad(160-d,41-w),\qquad(133-d,34-w).
$$
Indeed, after the first use of a support, the product can only
shrink, and it always contains the terminal product. If $t<4$
there are no such factors. Otherwise put $s'=\max(s,t+1)$.
With auxiliary caps $(v,W)$ add
$$
                4L_3^3\Phi(s',t+1;s',t;v,W).
$$
Each deleted factor meets its own auxiliary properly. On its regular
open set no additional complementary section is needed. The common
filtration $(s',t+1)$ works for all these charts. The mixed formula
is linear in the factor pair with nonnegative coefficients here,
so one may sum the actual pairs before enlarging to $(s',t)$.

For each retained factor of actual triple $(i,j,h)$ use the
[four-dimensional charts](differential-cuts.md#four-dimensional-components).
If $h=1$ take the hypersurface degree for caps
$(\max(1,i-1),j-3)$ as in [filtered incidence](filtered-incidence.md).
Otherwise take the smaller of $5i^5$ and the
[successive derivative graph bound](separant-ladder.md) at
$(\max(i,j),j,h)$, retaining terms only through index four by
the fixed-offset argument for $h>5$. Multiply by $L_4^4$.
Maximize the sum over all partitions of the terminal triple into
positive last degrees with $4h\le j\le4i$. The empty sum is zero.

## Checking the numerical hypotheses

The rate conditions follow from $k>10^4$, $k<A<n$,
$6A\ge n$ and $10(A-k)\ge n$. The characteristic exceeds
$k+1300$. Before any normalization the primary equations,
factors and cofactors have caps bounded by twice the original caps.
Indeed the separant contributes at most one factor pair, and the
other term is bounded by the original caps in the
[cofactor construction](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product).
The auxiliary equations themselves have caps at most 730800.
Since the chart caps in both coordinates are positive integers,
these bounds put all starting equations at levels at most
$730800<k-2600$. The chart identities and prefix bounds are in
[the differential cut proof](differential-cuts.md#which-charts-have-these-level-bounds).

For each starting chart the product of cycle degree and $L_s^s$
is bounded by its corresponding charge. All charges are nonnegative,
and each is checked to be below the minimum sponsor budget, hence
strictly below $p$. The verifier checks 254,144 cofactor inequalities
and maximizes the total charge over 8,526 terminal triples.
The maximum occurs at $(69,25,3)$. Rounding the sum up once gives
**153915181328042013279513480825577897958**, leaving slack
180006293916643149308673701323626527.

Run `python3 -B scripts/probes/fourth_order_lists/sixteenth_cuts.py`
with assertions enabled from the repository root to reproduce the
four ranks, 169 quotient tests, adjacent test and list bound.
The geometry and the numerical certificate remain outside Lean.
