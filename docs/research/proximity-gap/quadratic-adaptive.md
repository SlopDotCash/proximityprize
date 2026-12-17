# From quadratic contact to weighted Adaptive orders

This develops the tight irreducible quadratic branch of the
[signed comparison](signed-half.md) at $A=723145000$ on an
arbitrary injective grid of size $n=2^{30}$. Set $D=536870911$,
$\gamma=A-D+4$ and take the four bands of
[graded curvature](graded-curvature.md#a-direct-square-for-the-quadratic-bands).
For each band the goal is one integer site order per grid point,
simultaneously meeting the common hit threshold and bounding the
sum of local matrix ranks. These are inputs to the Adaptive quotient
comparison. This result alone does not establish a safety threshold.

## Two coefficient minima suffice

At a marked point $(a,z)$, translate the coefficient polynomial
$F$ by writing $X=a+T$, $Y=z+Z$. Let $b$ and $b+y$ be the minima
of $u+j$ and $2u+j$ respectively over nonzero terms $T^uZ^j$.
Both minima are additive on products by taking the largest ordinate
exponent in case of a tie. For primitive specialization one has
$0\le y\le b$ and $b+y\le d=\deg_Y F$.

There is a direct denominator-two proof of the discriminant estimate.
The pair $x=(b+y,b-y)$ is a valid
[Sylvester profile](newton-sylvester.md). Indeed if the parameter
order of coefficient $j$ is $u$, the required inequality is
$$
 (b+y-j)_+ + (b-y-j)_+\le 2u .
$$
For $j\le b-y$ use $b\le u+j$. Otherwise use $b+y\le 2u+j$.
The diagonal price is $2(b(b-1)+y^2)$. After removing the leading
coefficient of the derivative resultant, the total charge on
distinct sites is therefore
$$
 \sum_a [b_a(b_a-1)+y_a^2]\le d(d-1)D+2(d-1)E
$$
if $\deg_X F_j+jD\le dD+E$. This only needs the stated degree of the
derivative and a nonzero resultant. In particular it works at a zero
of the leading coefficient. See
[NewtonTwoOrders](../../../ArkLib/Research/ProximityGap/Frontier/NewtonTwoOrders.lean).

## Forward coefficient extraction

Work in characteristic different from two with all positive-slot keys
of weight at most eight. The leading key $e$ is $Y_4^2$ and its
bivariate coefficient is $B$. For every mixed term $(u,j)$ in the
translated $B$, forward contact $g$ gives
$$
 g\le u+j+\min(u,2).
$$
To see this, group terms in the [forward expansion](trace-bands.md)
by total degree $j+2$ and parameter order minus derivative weight
$u-8$. Input keys $f$ of weight less than $8-u$ cannot contribute.
Take the sparse combinations of output columns in
[QuadraticForward](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticForward.lean)
for $u=0,1$ and the lone column $e$ with coefficient two for
$u\ge2$. The exact integer checks give coefficient two at $e$
and zero on every other eligible key. The column weights are at
most $6+\min(u,2)$, so the entire combination vanishes if
$g>u+j+\min(u,2)$. This contradiction gives the displayed bound.
In particular $g\le b+y$ and $g\le b+2$ for the two minima of $B$.

## Aggregating the factors

Write $B=P L\prod_i F_i$ where $P$ is scalar content, $L$ the
product of primitive linear factors and $F_i$ the nonlinear
primitive factors of degrees $d_i\ge2$, repeated with multiplicity.
Assume $U=\sum_i d_i\le h\le14$. Write $v_a$ for the order of $P$
and $l_a$ for the ordinary order of $L$ at the mark. The two minima
of $L$ agree since $y=0$ at degree one. They are $v_a,2v_a$ for
the content. Let $E_i$ be the excess budgets above, $E=\sum_i E_i$,
and suppose $g_a\le24$. Put
$$
 w_a=(g_a-l_a-3/2-3U/8)_+,\qquad
 p_{ia}=(b_{ia}+y_{ia}/4-3d_i/8)_+ .
$$
Take one quarter of the first forward inequality and three quarters
of the second. This yields $w_a\le5v_a/4+\sum_i p_{ia}$.
Each $p_{ia}\le5d_i/8$ and $w_a\le23$.

[NewtonMarkBudget](../../../ArkLib/Research/ProximityGap/Frontier/NewtonMarkBudget.lean)
checks the two prices for all 369 states of the
[quadratic proof](split-covariance-half.md#mark-estimates-through-ordinate-degree-fourteen)
using integers. The scaled cost is $8p_{ia}$. Applying the two-order
discriminant bound gives
$$
 \sum_a p_{ia}\le3nd_i/8+
 \min\{3E_i/2,4E_i/3+\mathbf1_{d_i=4}n/36\}.
$$
At most three indices have $d_i=4$, even with repetitions. Thus
[QuadraticMarks](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticMarks.lean)
gives both upper estimates required for covariance.

Let $R$ bound the weighted degree of $L$. If a message $f$ of
degree at most $D$ agrees on $J$ and $L(X,f)\ne0$, then
$\sum_{a\in J}l_a\le R$ by mixed-order divisibility and evaluation.
Suppose the contact sum on each selected $J$ of size $A$ satisfies
$$
 \sum_{a\in J}g_a+T\ge 1260015907+DU+R+\deg P+E .
$$
Here $1260015907=2D-8+\gamma$. This follows from the usual tight
condition whenever the weighted degree budget of the leading
coefficient covers $DU+R+\deg P+E$. Subtraction using the
definition of $w_a$ and $\sum_a v_a\le\deg P$ gives
$$
 \sum_{a\in J} w_a\ge175298407+265691536U+E+\sum_a v_a-T.
$$
See [QuadraticTight](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticTight.lean).

## Output and boundary

[QuadraticAdaptive](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticAdaptive.lean)
combines these estimates with [the common-order construction](graded-curvature.md)
at $(m,W,V,c,C)=(96000,69216,129408,9216,453024)$ and $l=76698$.
It supplies natural $m_a$ for which each selected hit set receives
at least $95999A+76698nV_0$ total order. For any admitted finite
monomial family the sum of actual local ranks is at most
$$
 nR_{\rm tri}(96000)+Pn(9l^2V_0/14+l/20+15/8).
$$
Here $P$ in the rank formula denotes the number of positive tuples
in the chosen cover, unrelated to the content polynomial.

The combined theorem takes the factorization, the two minima for
each factor, derivative degrees and nonzero resultants, primitive
specializations, the degree budgets, the coefficient form of
forward contact, the contact cap and the tight nonroot hits as
inputs. Existence of two minima for any nonzero factor and
multiplicativity are proved separately. Deriving the hypotheses
from the original interpolation objects, paying for the discarded
words, computing the production sums in Lean and the remaining
global quotient and population arguments are outside this result.

[QuadraticPrimitive](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticPrimitive.lean)
proves the contact cap of 24 when a coefficient specializes nontrivially
on the site under the stated support assumptions.
[NewtonHeight](../../../ArkLib/Research/ProximityGap/Frontier/NewtonHeight.lean)
derives the factor degree budget from a weighted coefficient cap.

[QuadraticFromCoefficient](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticFromCoefficient.lean)
combines the cap and degree arguments with the rank proof. It starts
with the original coefficient height bound and the supplied
factorization, specialization, nonzero derivative resultant and
contact hypotheses. It derives the two local orders and the
component budgets. The common cutoff and local rank sum hold for
the same choice of integer orders.

## Factoring the leading coefficient

[QuadraticFactors](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticFactors.lean)
constructs the factorization of a nonzero leading coefficient over
the original polynomial ring, with repetitions. It proves
primitivity after specialization at any site and nonvanishing of
the derivative resultant for irreducible nonlinear factors whose
degree survives in the field.

[QuadraticHitFamily](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticHitFamily.lean)
uses this result for a finite set of messages and a chosen hit set
of size 723,145,000 per message. It assumes the nonzero coefficient
of ordinate degree at most fourteen, the original weighted cap,
characteristic zero or greater than fourteen, contact, a primitive
witness at each site, the tight hit condition, and the indicated
band and support bounds. It constructs the factors and the needed
orders internally. There are at most fourteen messages on which
the entire leading coefficient evaluates to zero. Either this
already bounds the whole list or removing those messages gives the
same simultaneous hit and rank bounds as above. This counts
exceptions inside the tight family only. The remaining populations
and the global interpolation argument are outside this theorem.

## From local ranks to a quotient equation

[GradedStack](../../../ArkLib/Research/ProximityGap/Frontier/GradedStack.lean)
forms a single matrix, allowing a different row index at each
site. Its rank is at most the sum of the site ranks.
[QuadraticKernel](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticKernel.lean)
applies this to the tight family. A surplus larger than the dimension
of a specified forbidden subspace supplies a simultaneous solution
outside that subspace.

There is a cheaper test when the unwanted equations contain a factor
$G$. At level $i$ ask whether $G^i Q$ lies in the original contact
space. [GradedQuotient](../../../ArkLib/Research/ProximityGap/Frontier/GradedQuotient.lean)
proves that if every surviving equation at this level is divisible by
$G$, division carries the space into the enlarged next level. Cutting
back to the prescribed window loses at most the difference of the
two window dimensions. The resulting telescoping inequality and an
injective coefficient map give
[quotient_of_rank](../../../ArkLib/Research/ProximityGap/Frontier/QuotientRank.lean).
A strict excess of columns over the rank bound plus all window losses
then gives a surviving equation indivisible by $G$.

[GradedWidths](../../../ArkLib/Research/ProximityGap/Frontier/GradedWidths.lean)
verifies the inclusions, termination and monomial counts for the
polynomial windows. [GradedPullContact](../../../ArkLib/Research/ProximityGap/Frontier/GradedPullContact.lean)
shows that cancelling $i$ factors of exact local order $g$ retains
order at least $m-i g$. It gives vanishing on a marked word under
the strict degree inequality. These statements still require the
appropriate rank and loss comparison, the embedding of the coefficient
kernel into the contact space and the specialization degree bound.
They treat a branch of the interpolation proof. They do not establish
an end-to-end list bound.

## An equation outside the multiples of G

The following Lean results apply to the **723,145,000** agreement
calculation here. For comparison, [the later half-rate
argument](combined-w-half.md) works at 723,050,000 agreements with
different schedules.

[GradedSynthesis](../../../ArkLib/Research/ProximityGap/Frontier/GradedSynthesis.lean)
constructs a polynomial from a vector of coefficients. Simultaneous
membership in the contact kernels becomes the actual local constraints.
[GradedSource](../../../ArkLib/Research/ProximityGap/Frontier/GradedSource.lean)
counts the columns by their parameter widths and
[GradedLoss](../../../ArkLib/Research/ProximityGap/Frontier/GradedLoss.lean)
bounds the losses on division by the intervening powers of $G$.
[GradedTrajectory](../../../ArkLib/Research/ProximityGap/Frontier/GradedTrajectory.lean)
controls the degree on each message after division. These results come
together in [GradedInterpolation](../../../ArkLib/Research/ProximityGap/Frontier/GradedInterpolation.lean).
A strict numerical margin and the stated contact and degree hypotheses
give an auxiliary polynomial $Q$ which vanishes on the chosen messages
and satisfies $G\nmid Q$.

For the last-quadratic family,
[GradedTop](../../../ArkLib/Research/ProximityGap/Frontier/GradedTop.lean)
reads the entire coefficient of $Y_4^2$ as a bivariate polynomial $B$.
Under the weight-eight and degree-sixteen constraints, $B\ne0$ and
$\deg_{Y_0} B\le14$. [GradedTight](../../../ArkLib/Research/ProximityGap/Frontier/GradedTight.lean)
applies the adaptive rank bound and the quotient argument. Either the
family already has size at most $\deg_{Y_0}B$, or the construction gives
$Q$ at some level $0\le i<9217$ after at most $\deg_{Y_0}B$ exceptions.

Two inputs to this argument require particular care.

* The separant is the partial derivative of $G$ in the highest jet.
  [GradedSeparant](../../../ArkLib/Research/ProximityGap/Frontier/GradedSeparant.lean)
  proves the upper bound $\sum_{i\in H_f} g_i + D-4\le \Delta+|H_f|$
  from local contact and nonvanishing of the specialized separant.
  Each hit gives a root of multiplicity at least $g_i-1$.
* Reading a forward coefficient entails cancellations among distinct
  input terms. [GradedChart](../../../ArkLib/Research/ProximityGap/Frontier/GradedChart.lean)
  and [GradedBivar](../../../ArkLib/Research/ProximityGap/Frontier/GradedBivar.lean)
  give the coordinate change, while [ForwardPicks](../../../ArkLib/Research/ProximityGap/Frontier/ForwardPicks.lean)
  and [ForwardSum](../../../ArkLib/Research/ProximityGap/Frontier/ForwardSum.lean)
  show that each fixed input block contributes at most one choice of
  the four binomial indices to a given output coefficient.

The [exact replay](../../../scripts/probes/fourth_order_lists/four_margins.py)
uses the full source widths, the rank bound with curvature correction,
and the loss at slope $1/3$. It finds 37,958,161,527,770,201 derivative
tuples and 3,743,115,204,853,314,594,989 source jets. The table divides
each surplus by $96000$ times the number of source jets and rounds down.

| Degree of $B$ | Variance cap | Window cutoff | Surplus per order and jet |
|---|---:|---:|---:|
| 10 or 11 | 0.00061 | 69,471,432,703,754 | 46,762 |
| 12 | 0.00047 | 69,459,903,164,696 | 60,968 |
| 13 | 0.00038 | 69,452,491,318,158 | 59,562 |
| 14 | 0.00031 | 69,446,726,548,629 | 66,673 |

The large sums are evaluated outside Lean. The numerical margin is a
hypothesis in Lean. To give a list bound one also needs the other
factor cases, bounds on the number of solutions in proper sections,
and the total population comparison.

[ForwardExpand](../../../ArkLib/Research/ProximityGap/Frontier/ForwardExpand.lean)
expands an actual bivariate coefficient times the four positive jet
powers into the monomials indexed by these choices. The product formula
keeps the four binomial factors in the coefficient field.

## The regular case directly from the differential equation

[QuadraticRegular](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticRegular.lean)
combines the coefficient expansion and the rank argument. Its theorem
`interpolate_four_bands` uses a finite family, an injective grid of
$2^{30}$ sites, a received word, and 723,145,000 marked hits on each
message of degree at most $D=536870911$. The characteristic must preserve
the integers from 1 to 14. The initial equation $G$ has total jet
degree at most 16, derivative weight at most eight and last degree at
least two. Its top coefficient has ordinate degree at least ten.
At every grid point $a$ the parameter factor $X-a$ must not divide $G$.

On each message require regularity and local orders witnessing the
chosen degree band's tightness estimate. The witnesses can differ
between messages sharing a site. Primitivity gives contact at most 24,
so choosing the greatest true contact up to 24 dominates all those
witnesses. The separant bounds the total of these greatest orders on
each marked message. In particular the theorem no longer needs a
supplied coefficient decomposition, common contact orders, a separate
rank estimate or an assumed upper budget for the orders.

The remaining numerical hypothesis `FourMargins` is a conjunction of
four specified inequalities involving finite sums. The positive
external replay is recorded above. The theorem constructs an auxiliary
equation outside the multiples of $G$ after at most 14 exceptions, or
bounds the family by 14 immediately. This result concerns one regular
branch. It still requires the input tightness witnesses and the separate
arithmetic and population arguments.
