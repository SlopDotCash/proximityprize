# Differential cuts and graded base points at half rate

For $n=2^{30}$ and $k=2^{29}$ take any injective grid in a prime
field with $p\ge P_{\rm BLS}$. At every positive interleaving width
and every received word, **723,347,518 agreements** suffice for list
size at most $\lfloor p/2^{128}\rfloor$. Thus the first failing
error count is at least **350,394,307**, a gain of 1,166 over
[graded Taylor base points](graded-bases.md). This is a written
proof with exact arithmetic checks. The exact first failure is open.

We use [differential cuts](differential-cuts.md) for the primary
intersections and the factors removed by auxiliary equations. This
leaves room for a larger quadratic support. For the last linear
factor the earlier base-point subtraction is important, especially
at total degree fifteen and weight eight.

## Support choices

Use [the primary setup](isolated-half.md#inputs-and-primary-interpolation)
with scalar packing, $A=723347518$, $D=k-1$, $\gamma=A-D+4=186476611$,
$\ell=33$ and power parameter 47. On monomials of total jet degree
$t$ let $x$ be the degree in slots one through four. At local order
$m$ impose the caps $W,v,c,C$ on derivative weight, $t$, degree
in $Y_4$ and $3t+2x$, respectively.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Light | 1000 | 724 | 1348 | 100 | 4721 |
| Middle | 8000 | 5792 | 10784 | 760 | 37768 |
| Linear | 32000 | 23168 | 43136 | 4272 | 151072 |
| Graded linear | 120000 | 87120 | 161760 | 16080 | 566040 |
| Quadratic | 1200000 | 860700 | 1617600 | 110400 | 5658000 |

Let $Z,P,U$ denote the number of jet monomials and the sums of their
total degrees and derivative weights. Write $R$ for the local rank
bound from the [triangular count](triangular-count.md). The primary
cutoff $L=mA-32(A-D)=1679432465516$ exceeds $Dv$. Its margin
$L(Z-1)-DP-nR$ is 5152869203341191877344. Hence we have two
independent primary equations with order at least 33 on listed jets.
The squarefree product of all common factors involving $Y_4$ with
minimum multiplicity at least 33 has degree and weight caps $(93,51)$.

For each auxiliary add the positive-width correction to the signed
surplus. With $Z_t$ the number of allowed jets of degree exactly $t$,
the lower bound is
$$
             mAZ-DP+U-nR+\sum_t (Dt-mA-W)_+ Z_t .
$$
Use [the graded quotient test](graded-tilt.md#the-quotient-test).
Write $(d,w,q)$ for total degree, derivative weight and last degree
of the remaining squarefree product, $\mu$ for its $3t+2x$ degree,
and $\Delta$ for its degree with weights one on $X$ and $D-i$ on
$Y_i$. At contact allowance $\eta$, degree excess $e$ and lower
bound $\mu_0$ for $\mu$, the loss uses $\Delta+w\ge Dd+e$ and
subtracts $i\mu_0$ from $C$ at step $i$. The ordinary parameters
are $(\eta,e,\mu_0)=(\gamma,0,3d)$. Increasing any degree reduction
at fixed allowance can only lower the loss.

## Which factors are removed

Apply the following rules to a nonempty current product. Each
successful comparison gives an auxiliary equation missing some
factor. Remove one such factor and repeat. Use the
[graded base-point tests](graded-bases.md#supports-and-deletion-tests)
with the choices below.

* At $w\ge12$, Light tests $(3,12,2)$ if $q\ge2$ and $(4,12,1)$
  otherwise. Indeed $4q\le w\le3d+q\le4d$.
* When $w\le11$ and $q\ge2$, necessarily $q=2$. At weights ten and
  eleven use Middle at $(3,10,2)$. At weight nine use Middle at
  $(3,9,2)$ with the [second derivative alternative](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
  at $u=15000000$. The two choices of $(\eta,e)$ at the test
  boundary are $(171476611,0)$ and $(186476611,4369002790)$.
  In the latter case retain the maximum of the witness lower bound
  for $\Delta+w$ and the actual $Dd$.
* At $(w,q)=(8,2)$ the coefficient of $Y_4^2$ involves only
  $X,Y_0$. If $d\le11$ or $\mu\le39$, its degree in $Y_0$ is at
  most nine, since $Y_0^jY_4^2$ has total degree $j+2$ and graded
  degree $3j+10$. This is precisely the bound needed for the
  [frequency argument](filtered-incidence.md#high-contact-on-the-quadratic-product).
  Use Middle at $(2,8,2)$ with allowance $\Gamma+8=132734705$.
  All other cases have $d\ge12$ and $\mu\ge40$. A single Quadratic
  test at $(12,8,2)$ with $\mu_0=40$ and ordinary allowance covers
  every such case.
* For $q=1$ and $w\le11$, first use Middle at $(40,4,1)$ if
  $d\ge40$. Otherwise use Linear at $(3,10,1)$ for weights ten
  and eleven, and one above the following caps at smaller weights.

| Weight | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| Last retained degree | 27 | 25 | 22 | 19 | 15 | 9 |

At $(15,8,1)$ use Graded linear with $\mu_0=49$ if $\mu\ge49$.
Thus the retained case has $\mu\le48$. On the final factor,
use Light at $(1,4,1)$ with allowance four for trajectories of
contact sum at most $\Delta+4$. For the others
[saturated contact](saturated-contact.md) gives four independent
Taylor differentials on the regular chart.

## Charges

Put $B=kn/A$, $K_2=1+2B+4B^2$, $L_3=k+80$ and $M=4L_3^3+K_2$.
Follow the [three-dimensional accounting](quarter-cuts.md#charging-all-trajectories)
with $V_j$ the simultaneous-cap volume and $\Phi$ the two-directional
degree from [the primary cylinder](primary-cylinder.md). Define
$$
 C_3(s,t)=[V_3(s,t+1)+\Phi(s,t+1;s,t;s,t)]M+V_2(s,t)K_2.
$$
Outside the initial product, divide out the actual common powers and
keep the full primary caps. The compressed pair is $(187,103)$.
The resulting charge is $V_4(3100,1714)K_2+C_3(187,103)$.
The verifier checks the primary cofactor inequality at the factor
degree endpoints, with 4,424 comparisons. The weight cap $t+1$
allows the order-three chart even if the compressed equation omits
$Y_4$. Add $C_3(93,51)$ for the initial singular locus, including
all intersections of different factors. Squarefreeness and dependence
on the last slot ensure coprimality with the last partial.

For a collection of deleted factors with aggregate caps $(s,t)$
whose auxiliary caps are bounded by $(v,W)$, add
$$
                       4L_3^3\Phi(s,t+1;s,t;v,W).
$$
The auxiliary cuts its factor properly, and the targets here lie on
the regular open set. Use the common cylinder filtration $(s,t+1)$
and sum the actual factor pairs by linearity. The mixed coefficients
are nonnegative because $s\ge t+1$ in every call.

| Auxiliary bounds | Aggregate caps | Reason |
|---|---|---|
| Light | $(93,51)$ | All Light deletions and the possible final low-contact cut use distinct factors of the initial product. |
| Middle | $(93,11)$ | Every Middle deletion happens at remaining weight at most eleven. |
| Graded linear | $(39,11)$ | The last factor uses at most one of Linear and Graded linear for deletion. The latter dominates both degree caps. |
| Quadratic | $(93,8)$ | This support applies only at weight eight. |

Reserve $52n^2$ for the frequency and second derivative exceptions.
Each deletion uses at least four units of weight and at most one
exceptional set. The bounds $n^2-9\ge n(A-D)$ and
$150+300kn/A<n^2$ hold.

For the remaining isolated solutions use the
[graded base-point subtraction](graded-bases.md#filtered-degree-and-the-subtraction)
without any change of cells. In the six cases $12\le d\le15$ at
weight eight and $8\le d\le9$ at weight nine, subtract
$M_0(k-3)^4/6$ from $V k^4$, where $M_0$ counts the simple base
points and $V$ is the corresponding hypersurface degree. In the
other cases use the ordinary isolated bound $T(d,w)(k+4)^4$.
The maximum over 111 pairs occurs at $(15,8)$. There
$V=154747/72$ and $M_0=840+840+300+480+220=2680$.
The isolated charge rounds up to 141446244162132911479903238081801814245.

## Verification

The [differential-cut hypotheses](differential-cuts.md#the-count)
hold with $k>10^4$, $6A\ge n$, $10(A-k)\ge n$ and $p>k+1300$.
The original primary caps doubled cover the cofactor times the
separant. The maximum of these doubled caps and all auxiliary degree
and weight caps is $1617600<k-2600$. Thus each actual starting
equation fits the allowed level. Every threefold degree times
$L_3^3$ is bounded by its nonnegative charge in the sum below,
which is itself below $p$. The isolated class uses the earlier
four-section argument separately.

The [verifier](../../../scripts/probes/fourth_order_lists/half_cuts.py)
recomputes six ranks, the width corrections and all 17 auxiliary
tests. The smallest margin for each support is shown below.

| Support | Tests | Weakest triple | Surplus minus loss |
|---|---:|---|---:|
| Light | 3 | $(4,12,1)$ | 15591690556621311840 |
| Middle | 5 | $(3,10,2)$ | 3476516314459031173411137 |
| Linear | 7 | $(23,6,1)$ | 8934276195209618861572069535 |
| Graded linear | 1 | $(15,8,1)$ | 1974553204355586733527021009291 |
| Quadratic | 1 | $(12,8,2)$ | 1108409528498880780387332419963924 |

Adding all charges and rounding up once gives
**150799959980625922843546752423365985586**. The minimum sponsor
budget exceeds this by 3295227641332733585275402103535538899.
At one fewer agreement the same Quadratic test has margin
$-198378150241365495147958919366587$. This limits the fixed
certificate, leaving the actual list size there open.

Run `python3 -B scripts/probes/fourth_order_lists/half_cuts.py`
from the repository root with assertions enabled. The geometric
proof and the numerical certificate remain outside Lean.
