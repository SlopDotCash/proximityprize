# A first-order Hankel cut at a quadratic branch

For [#4788](https://github.com/SlopDotCash/proximityprize/issues/4788) the proposed
determinant works at a transverse branch. Its multiplier is $4L$ for
numerator degree below $L$ and denominator degree at most $L$. The contact histogram alone cannot
force such a low height for the binding half-rate example at 722,000,000
hits. The arithmetic below gives a specific obstruction in the relaxed
problem. It does not assert existence of a word with that histogram.

## Cancellation on one trajectory

Use the [variation operator](indicial-list.md#the-locator-and-the-variation-operator),
the [separant filtration](separant-ladder.md) and the hypotheses of
[amplified Hankel counting](amplified-hankel.md). In particular $H$ is
primitive and irreducible over $F(X)$, $z=Y_4$, $S=H_z$, $R=\mathcal P H$,
$\mathcal D=\mathcal P-(R/S)\partial_z$ and $\mathcal P Y_3=4z$.
The degree and derivative weight caps are $d,w$ with $d\ge w\ge8$.
Fix one regular polynomial trajectory and **one set of $A$ marked hits**.
Use its forward orders $g_a$, locator $P$, contact product $J$,
$u=\Delta+A-D+4-\sum g_a$, and $Q=S_f P/J$. Equation (2) of the variation
argument gives
$$
 \frac{Q_3}Q=\frac{(H_{Y_3})_f}{S_f}+\frac{P'}P,\qquad
 \deg Q\le u,\quad \deg Q_3\le u-1
$$
with the zero polynomial allowed. Here $D=k-1$ and $S_f\ne0$. Thus
$$
 F_c=\frac{\mathcal D S+cH_{Y_3}}S,\qquad
 F_c(f)=\frac{Q'+cQ_3}{Q}+\sum_{a\in E}\frac{g_a-1-c}{X-a}.
$$
This calculation also handles $g_a=0$ because $S_f=QJ/P$ as a
rational function. Write $b$ for the number of nonzero residues in the
displayed sum. Multiplying by $Q$ and the $b$ distinct linear factors
gives a numerator of degree strictly less than $u+b$ and a denominator
of degree $h\le u+b$. In fact $Q'+cQ_3$ has degree at most $u-1$, and
each summand from a marked pole has numerator of degree at most
$\deg Q+b-1$. If $\deg Q<u$, the rational function may have a
polynomial part. The recurrence below uses both degree bounds.

There is a useful extension for two different typical contact orders.
If $S=C S_0$ as polynomials with $C$ independent of $z$, add
$\lambda\mathcal D C/C$ to $F_c$. For several such factors take a
linear combination. In the sum over the marks replace each residue by
$$
 g_a-1-c+\sum_i\lambda_i\,\mathrm{ord}_a (C_i)_f .
$$
Away from the marks every root of $(C_i)_f$ is a root of $Q$. Hence the
remaining proper fractions still fit over $Q$, by partial fractions over
an algebraic closure. Logarithmic derivatives have only simple poles,
also in positive characteristic. Both degree bounds still hold.
For example the pairs $(g,\mathrm{ord}\ C_f)=(18,0),(19,1)$ are both
cancelled by $c=17,\lambda=-1$. Equal valuations at these two orders
cannot be separated by any such coefficient. This test requires a
factor with the specified valuations, which the histogram of $g$
alone does not supply.

## Degree and multiplicity

On the graph write $t_1=H_{zz}R/S$. Then
$SF_c=\mathcal P S-t_1+cH_{Y_3}$ has level one at caps
$(d-1,w-3)$. Indeed $\mathcal P$ raises derivative weight by at most
one, and $t_1$ is the level-one variable. A factor correction costs
$S_0\mathcal P C$, also of level at most one by additivity of weighted
degrees of products. Put $a_j=\mathcal D^j F_c/j!$ including any chosen
corrections, and $B_j=S^{j+1}a_j$. The identity
$$
 (j+1)B_{j+1}=S\mathcal D B_j-(j+1)(\mathcal D S)B_j
$$
bounds the level by $j+1$ inductively. Every term of the cleared
$m$ by $m$ Hankel determinant has level at most $m^2$ since
$\sum_i(i+\pi(i)+1)=m^2$.

Take $1\le L<A-D$, $u+b\le L$, $m=2L$. At the target use the Taylor
series in an increment of $X$ over $F(X)$, so the denominator constant
is a unit. Normalize it to one and pad to length $L+1$. The numerator
has degree below $L$, so every coefficient of the product from index
$L$ onwards vanishes.
Lift the denominator coefficients to the local ring. The
[column recurrence](../../../ArkLib/Research/ProximityGap/Frontier/HankelMultiplicity.lean)
puts the determinant in the $(m-L)$th power of the maximal ideal.
Multiplying by the unit $S^{m^2}$ preserves this. Also $u\le L<A-D$
gives $\sum g_a>\Delta+4$, so the four Taylor tails remain local
parameters. Provided the determinant is nonzero on the component,
the [filtered count](amplified-hankel.md#level-and-multiplicity) is
$\mathcal E(k+4)^3 m^2/(m-L)=4L\mathcal E(k+4)^3$.
The square $(m-2L)^2$ shows optimality among these square determinants.

## Nonvanishing without a formal time series

Write $H=az^2+b_0z+d_0$ and $T=b_0^2-4ad_0=S^2$ on the graph.
On the base, where $a$ is a unit, write $\mathcal D T=r+vS$ by
substituting $z=(S-b_0)/(2a)$, so $v=2T_{Y_3}/a$. Use a divisor
above a simple zero of $T$ on which $a,r,v$ are units. At a smooth
point as in the issue with $arv\ne0$, simplicity follows from
$T_{Y_3}\ne0$. The parameter is $S$ in the local ring at the generic
point of the divisor. The derivation of a regular base coefficient is
regular and $\mathcal D S=(r+vS)/(2S)$. In this ring $\mathcal D$
lowers $S$-order by at most two. In particular it suffices to use
finite congruences. Assume characteristic zero or $p>\max(5,2m)$,
in addition to the Taylor and filtration hypotheses.

Put $\tau=S^2/r-2vS^3/(3r^2)$. Then $\mathcal D\tau=1+O(S^2)$.
Differentiating $S^2=T+4aH$ with respect to $Y_3$ before restricting
to the graph gives $H_{Y_3}=-v/8+O(S)$. Thus
$$
 \tau F_c=\tfrac12+\beta S+O(S^2),\qquad
 \beta=(1/6-c/8)v/r.
$$
The correction terms are regular here because every $z$-independent
factor of $S$ divides $2a$. For $c=18$ the coefficient is
$-25v/(12r)$. For $c=17$ it is $-47v/(24r)$, so also exclude
characteristic $47$ when using that choice.

Set $a_j^*=(-1)^j\tau^{j+1}\mathcal D^j F_c/j!$.
The recurrence
$$
 a_{j+1}^*=(\mathcal D\tau)a_j^*-\tau\mathcal D a_j^*/(j+1)
$$
preserves $O(S^2)$ errors. Since $\tau\mathcal D S=S/2+O(S^2)$,
the linear coefficient is multiplied by $(2j+1)/(2j+2)$ at step $j$.
Through $2m-2$ this gives
$a_j^*=1/2+\beta S\binom{2j}{j}/4^j+O(S^2)$. Only the denominators
$j+1$ with $j+1\le2m-2$ and the small constants were inverted.
No factorial of order $4m$ is needed.

## Two determinant identities

Let $B_{ij}=\binom{2(i+j)}{i+j}/4^{i+j}$ for $0\le i,j<m$.
In $\mathbb Z[1/2]$ take $L_{ij}=4^{-i}\binom{2i}{i-j}$ for
$j\le i$ and zero otherwise. These are the nonnegative Laurent
coefficients of $((X+2+X^{-1})/4)^i$. Negative coefficients have
the same values. With $w=(1,2,\ldots,2)$, evaluation at $1$ gives
$Lw=\mathbf1$, and taking the constant term of the product gives
$B=L\,\mathrm{diag}(w)L^T$. Therefore
$$
 \det(B+t\mathbf1\mathbf1^T)
 =(\det L)^2\prod_i w_i\,(1+t\sum_i w_i)
 =2^{-(m-1)(2m-1)}(1+(2m-1)t).
$$
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/HankelBranch.lean)
proves the weighted Gram update over any commutative ring and the
optimal size inequality. The Laurent calculation and valuation proof
here are written.

After the row and column rescalings the matrix is
$\frac12\mathbf1\mathbf1^T+\beta SB+O(S^2)$. Two constant columns
force zero. Its determinant coefficient at $S^{m-1}$ is
$\frac12\beta^{m-1}(2m-1)\det B$, nonzero under the hypotheses.
This proves properness on this component.

Several boundary cases explain the hypotheses. For $H=z^2-X$ the
discriminant has $v=0$ and $F_c=1/(2X)$ has rank one. For
$H=z^2-X^3$ the zero at $X=0$ is repeated and $F_c=3/(2X)$
also has rank one. With $H=z^2-Y_3-X$, at a transverse branch
$c=4/3$ cancels the fractional coefficient. The leading test is then
inconclusive. More broadly the [subset family](trajectory-obstruction.md)
shows why transverse polynomial solutions alone do not imply the
lower-dimensional count.

## Exact contact and charge comparison

Use the same reserve $146759943553630590310599705471681762236$,
graph degrees and cofactor supports as the
[four-block test](four-observables.md#7-arithmetic-and-scope).
For $(q,w,d,\nu)=(2,11,25,32)$ choose the largest integral cutoff
below the reserve, imposing evenness on the four-block cutoff.
The bill includes one cofactor section and one determinant. The log
test uses $u+b\le L$ and begins the complement at $u=L+1$.
This is the optimistic case where every trajectory with $u\le L$
has $b\le L-u$. The other tests cover $u<U$. Margins are the
cofactor comparison at the actual complementary cutoff. Each bill
is the same at both markings because the support is fixed.

| Section | $L$ or $U$ | Bill | Margin at 722,296,729 | Margin at 722,000,000 |
|---|---:|---:|---:|---:|
| Log derivative | 5401315 | 146759940775641889043269116920358965248 | −3234131 | −31910631 |
| Scalar | 2700657 | 146759927278793985716474943997516134400 | −5934790 | −34611290 |
| Four blocks | 2880700 | 146759900285098179062886598151830472704 | −5754747 | −34431247 |

All six quadratic rows of the inherited schedule fail the cofactor
comparison for all three methods at both markings. Even if properness
and cancellation hold, these supports do not close the count. If
using several choices of $c$ or factor corrections, charge the
cofactor once plus $4\mathcal E(k+4)^3\sum L_i$ over the distinct
log sections required on that component. In particular the full
single-section allowance cannot be assigned to each section.

For a second obstruction, fix excess zero and the
[marked-contact schedule](marked-contact-half.md#the-limiting-degree-25-comparison).
Allocate the exact budget $24D+A-7$ over the marks using only
orders 18 and 19. Give every unmarked site order 19. The two marked
orders tie at the optimal tilted price. These are feasible integer
populations for the relaxed constraints.

| Marking | Order 18 | Order 19 | Signed comparison margin |
|---:|---:|---:|---:|
| 722296729 | 116439265 | 605857464 | 2826531860670106670791222621438 |
| 722000000 | 111098143 | 610901857 | −3880016190786519222126308607950104 |

Here $u=0$. For one scalar $c$ the least $u+b$ is the smaller count.
The first marking is already excluded by the positive signed comparison.
At the second, even the best single order costs at least 111,098,143
in the height test, against an allowance of 5,401,315. As $Q$ is
constant the surviving poles are genuine. The example refutes the
deduction from this inventory alone. In fact, the
[common coefficient estimate](coefficient-list.md#the-two-order-example)
rules out this entire excess-zero inventory for an actual equation.
It does not force the required concentration at all positive excesses.

From the repository root run
`python3 -B -m scripts.probes.fourth_order_lists.log_derivative_hankel`
with assertions enabled. The [probe](../../../scripts/probes/fourth_order_lists/log_derivative_hankel.py)
replays both comparisons, all 36 charges, the degeneracies and 27
Gram and rank-one checks including singular specializations.
Run `scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/HankelBranch.lean`
for the two Lean lemmas.
