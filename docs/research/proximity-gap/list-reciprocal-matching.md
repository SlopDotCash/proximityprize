# The information in a pair of missing roots

## The proposed mechanism

Imagine knowing 31 of the 33 places where a polynomial message is
correct. One coefficient is still free. Each possible choice of its
last two correct places pins down that coefficient. If the list is
large, many choices must work for the same 31 places. A typical large
list would therefore have to survive the loss of almost any two of
its agreements.

Now look at the same experiment from the other end. Fix the two new
places. Which two old places could have been deleted? The answer
is often unique. When there are many answers, they have a symmetry
that makes the constraint unusually easy to specify. This second
way of reading an exchange gives a way to pay for identifying the
unknown rational function behind it.

There is a tension here. With many local choices one can identify
the function in many ways. Once it is identified, the last several
roots of an agreement set are forced. We can spend those roots to
pay for the identification. Disjoint pairs allow the information
from many different deletions to enter the same count. Sampling
pairs independently inside one agreement set would allow a single
label to appear in every deletion.

The [earlier three-error count](list-fibre-directions.md) recognized
pencils by comparing alternative locators in a small window.
Here the object being recovered is the **quotient after division
by all 33 roots**. It changes between messages. This explains why
trying to find a common leftover factor for the entire list can
fail. The argument counts just how many different quotients can
occur among the messages that matter. This is the proposed new
combination of ideas in this study. No claim of historical priority
is needed.

## Statement and scope

Use any prime $p\ge p_{\rm BLS}$ with $256\mid p-1$. Write
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Let $S$ be any 254 of the 256th roots of unity. Let $w$ be a word
on $S$. Count distinct polynomials $f$ of degree at most 31 with at
least 33 agreements. This is the [scalar subproblem](list-structure.md#5-the-remaining-mathematical-question)
inside the eighth-rate problem.

**Theorem.** Suppose $w=A/D$ on $S$, where $A,D$ are relatively
prime binary forms of degrees $31+d,d$ and $D$ has no zero on $S$.
For $3\le d\le 6$, the number $M$ of these messages is **less than
$0.96B$**. There is no restriction on any additional prediction.
For $d=7$ the bound is $0.99B$.
The pole divisor may have multiplicities, nonrational points, or a
point at infinity. The cases $0\le d\le2$ also have fewer than $B$
messages if predictions at a fixed missing root $b$ must belong to
a palette of size at most $2^{22}$.

This is a written proof. The [arithmetic replay](../../../scripts/probes/probe_list_reciprocal_matching.py)
checks all pair spacings directly over the BLS field and verifies the
numerical inequalities using rational arithmetic. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListReciprocalMatching.lean)
covers the reciprocal charge, the weighted tuple count and the tangent
inequality. The algebraic inputs and their assembly are written here.
The [quadratic transfer](list-ratio-height.md#a-direct-check-for-pairs)
makes these pair counts valid throughout the stated prime range.
The Laurent case uses the [uniform anchor bound](list-uniform-anchor.md).
There is no assumption that every received word admits these degrees.

## 1. What does an exchange cost?

Write $L_I=\prod_{a\in I}(Y-aZ)$ and identify a pair $Q$ with its
locator when evaluating it. Homogenize messages to degree 31. Choose
one 33-set $T$ of agreements per message. Distinct selectors cannot
share 32 sites by interpolation. For $d\ge3$ write

$$
 A-Df=L_T H,\qquad \deg H=r=d-2.
$$

The form $H$ is nonzero and coprime to $D$. Its projective class
suffices. Set $R=H/D$. Use affine evaluations on the grid.

Let $m_I$ count selectors containing a given 31-set $I$. For
$Q\subset T$ of size two and $I=T\setminus Q$, each other message
through $I$ has an extension pair $E=\{x,y\}$ disjoint from $T$.
Its difference from $f$ is a nonzero scalar multiple of $L_I$.
Dividing at $x,y$ gives

$$
 Q(x)R(x)=Q(y)R(y)\ne0. \tag{1}
$$

Extra agreements of $f$ do not cause trouble. They cannot be in a
gained pair because the difference is nonzero there.

Put $X=\binom{254}2=32131$. For each $Q$ in $S$ let $d_Q$ count
all disjoint $E$ in $S$ satisfying (1), even if they do not give
actual neighbours. This depends only on $[H]$ for fixed $D$.
Different extensions have different $E$, so $1+d_Q\ge m_I$. Put
$c_T=\frac1{528}\sum_{Q\subset T}1/m_{T\setminus Q}$, with all sums
over pairs. Grouping by $I$ gives

$$
 \sum_T c_T\le \binom{254}{31}/528 < uB,
 \qquad u=0.078606. \tag{2}
$$

Call a selector good if $c_T\le0.085$. By the harmonic mean bound
it has $\sum_{Q\subset T}d_Q\ge528/0.085-528>5680$.

## 2. Where uniqueness comes from

Fix $[H]$. Any $k=34-d$ sites of a selector determine it. Indeed,
cancel their locator and $H$ after subtracting two suitably scaled
factorizations modulo $D$. This gives divisibility by $D$ of the
difference of two proportionality-adjusted forms of degree $d-1$.
That difference vanishes, so the two missing locators agree up to
scale. Their roots are identical. Homogeneous divisibility makes this
argument valid even at infinity and at repeated poles.

Set $m=\lfloor k/2\rfloor$ and $a=\sum_Q d_Q/X$. On each selector
sample an ordered sequence of $m$ disjoint unordered pairs uniformly.
For every nonnegative integer $j$ we use

$$
 e^{-13/(1+j)}\le s(j+\epsilon),\quad s=0.031,\quad
 \epsilon=0.00017. \tag{3}
$$

For $j\le32$ use the Taylor polynomial of order 100 for the reciprocal
exponential $e^{13/(1+j)}$ as a lower bound. Above 32 the right side
exceeds one. Multiplying (3) over the sample and using $e^z\ge1+z$
shows that $1+13m(u-c_T)$ is at most the mean product of the weights
$s(d_Q+\epsilon)$ times $e^{13mu}$. Each position has a uniform
marginal among the 528 pairs by symmetry.

For a fixed $[H]$, sum the resulting upper bounds over good selectors.
One may first choose a uniform $k$-subset of $T$ and then the matching
in that subset. Every such $k$-subset occurs at most once. Enlarge to
all $k$-subsets of $S$. The matching is now uniform among matchings in
$S$. Enlarge the numerator once more by allowing tuples of arbitrary
pairs, retaining the denominator for disjoint pairs. Thus the sum of
credits divided by $B$ is at most

$$
 K_d\frac{(a+\epsilon)^m}{X^r},\qquad
 K_d=\frac{\binom{254}k}{B\binom{33}k}
 \frac{X^{m+r}s^m e^{13mu}}{\prod_{i=0}^{m-1}\binom{254-2i}2}.
 \tag{4}
$$

The extra $X^r$ in $K_d$ anticipates the cost of identifying $[H]$.

## 3. Read (1) backwards

For a fixed gained pair $E$ and $R(x)R(y)\ne0$, group candidate
$Q$'s by the ratio $Q(x)/Q(y)$ on the **whole** grid, avoiding $E$.
Each bucket is a matching. Once one root is fixed, the other is
determined by the injective fractional linear map $z\mapsto(x-z)/(y-z)$.
At most 126 candidates in one bucket use only sites of $S$.

For the finite calculation at BLS take $p=p_{\rm BLS}$. Rotate and choose
an orientation so $x=1$ and $y=g^v$, $1\le v\le128$, where
$g=7^{(p-1)/256}$ has order 256. Multiply the ratios of the two
individual roots for each of the $\binom{254}2$ disjoint candidates.
The replay checks the following statements.

* Every bucket of size at least three consists of pairs of product
  $xy$ with ratio $x/y$, or of antipodal pairs with ratio 1 when
  $y=-x$.
* At most 374 buckets have size exactly two for nonantipodal $E$.
  For antipodal $E$ there are 15876 double buckets.

Each $E$ with some candidate in $S$ satisfying (1) selects one bucket.
Call $E$ exceptional if this full bucket has size at least three.
Its equation is either $xR(x)=yR(y)$ or the antipodal equation
$R(x)=R(y)$. Write $e$ for the number of exceptional $E$. The first
map $x\mapsto xR(x)$ is nonconstant of degree at most $d$ by
coprimality and $d\ge3$. Hence

$$
 e\le127(d-1)+127,\qquad a\le 2+124e/X. \tag{5}
$$

Every bucket gives one homogeneous linear equation in the $r+1$
coefficients of $H$. All equations used are nonzero. A proper
subspace of the $r$-dimensional space annihilating $H$ kills a second
form $H'$ independent of $H$. At the endpoints of any active row in
that subspace, $H$ is nonzero and $H'/H$ takes equal values. That is
a nonconstant map of degree at most $r$. Thus at most
$L=127(d-3)$ distinct active $E$ occur in the subspace. This estimate
applies at **each** stage of choosing independent rows.

An ordered $r$-tuple of independent rows specifies $[H]$ uniquely.
If the available tuples have total weight at most $U_0$, and each
eligible $[H]$ is specified by weight at least $V_H>0$, the sum of
(4) in this class is at most

$$
 K_d \max_H \frac{U_0(a+\epsilon)^m}{X^r V_H}. \tag{6}
$$

Indeed $\sum_H V_H\le U_0$. All weights on tuple descriptions below
are fixed by the grid and $D$, independently of which $H$ is recovered.

## 4. Identifying the quotient

### Cubics and quartics

Use descriptions $(E,Q)$ of weight one, at most $X^2$ choices per
row. At most $126L$ active descriptions are in any proper span, of
which at most $16L$ have $Q\subset T$ by the matching property. Thus
at each stage for a good selector there are at least $Xc$ choices
outside the span, with

$$
 c=\max\{(5680-16L)/X,\ a-126L/X\}.
$$

In (6) this costs $K_d\max (a+\epsilon)^{15}/c^r$.
The maximum is taken from $(5680-16L)/X$ up to $2+124\cdot127d/X$.

### Quintics and sextics

First discard selectors containing 11 pairs of the same product
or 11 antipodal pairs. The 256 product matchings and the antipodal
matching each have at most 127 pairs on $S$. The number discarded
is bounded by
$$
 \Delta B=257\binom{127}{11}\binom{232}{11}<0.008B.
$$
Keep the original core multiplicities throughout. In a retained
selector each exceptional $E$ now contributes at most 10 pairs.

For an ordinary active bucket of size one give the row weight one.
For an ordinary active double bucket give the row weight 12. This
weight counts the bucket once, even when both choices lie in $S$.
The weight of the whole ordinary universe is at most $WX^2$ where
$W=1+12\cdot450/X$. Indeed singleton rows using $S$ number at most
$X^2$, and the double buckets number at most
$374X+127\cdot15876<450X$.
Exceptional rows have weight one and universe at most $VX$ with
$V=1+127/X$. This cheap description of a high-multiplicity bucket
is the crucial saving.

Let $wX$ be the active ordinary weight. If the singleton and double
counts are $xX,yX$ then $x+y\le1$, $w=x+12y$. Therefore
$$
 0\le w\le12,\qquad
 a\le A(w,e)=\min\{w,1+(w-1)/11\}+126e/X.
$$
Outside a proper span, at least $Xc$ ordinary weight remains, with
$$
 c=\max\{(5680-10e-2L)/X,\ w-12L/X\}.
$$
For the first term, at most $L$ **ordinary buckets** lie in the span.
Each can account for at most two local incidences. The second term
just subtracts the full weight of the occupied buckets.

Choose $j$ exceptional rows first and the rest ordinary. Two distinct
active exceptional pairs have independent rows, since evaluations
of a form of degree at least three on at most four sites are
independent and both endpoints occur with nonzero coefficients.
Subsequent choices lose at most $L$ pairs each. Use the following
three disjoint classes.

| Range of $e$ | $j$ | Minimum number $P_j$ of exceptional prefixes |
|---|---:|---:|
| 0 or 1 | 0 | 1 |
| 2 through 410 | 2 | $e(e-1)$ |
| 411 through $127d$ | $r$ | $e(e-1)(e-L)^{r-2}$ |

In the first two classes $c$ is positive even with $2L$ subtracted.
In the third class no ordinary rows are required. By (6) the total
credit divided by $B$ in each class is bounded by
$$
 K_d\max_{e,w}\frac{(A(w,e)+\epsilon)^{14}V^j}{P_j}
          (W/c)^{r-j},
$$
omitting the last factor for $j=r$.

### Exact evaluation

In either calculation split the continuous variable at the indicated
linear breakpoints. On each piece the ratio is a positive affine
function to power $m$ divided by another to power $h<m$, with
nonnegative slopes. The sign of its derivative is the sign of an
affine function with nonnegative slope. Hence only endpoints are
needed. The replay loops over integer $e$ and evaluates those endpoints.
For $e^{13mu}$ the order-100 Taylor polynomial plus one further copy
of its last term is an upper bound by a geometric tail estimate.

Let $C_d$ bound the resulting credit divided by $B$, summed over the
classes. A selector with $c_T>0.085$ has negative credit. By (2) the
sum over **all** retained selectors is at least
$(1+13mu)(M-\Delta B)-13muB$. Put $\Delta=0$ in degrees three and
four. Therefore
$$
 M/B\le \Delta+\frac{C_d+13mu}{1+13mu}.
$$

| $d$ | Upper bound on $C_d$ | Upper bound on $M/B$ |
|---:|---:|---:|
| 3 | 0.000056 | 0.938760 |
| 4 | 0.050110 | 0.941826 |
| 5 | 0.003003 | 0.942520 |
| 6 | 0.214989 | 0.956370 |

## 5. The small pole divisors

Below degree two, $A-Df$ has degree below 33, so at most one message
is possible. For degree two, $H$ is a nonzero constant. If a core
has at least four extensions then for any one extension $E$ the
others have the same ratio $Q(x)/Q(y)=D(x)/D(y)$. The bucket
calculation forces the whole family to be antipodal or to have
one product $t$. Furthermore $D$ lies in the span of two distinct
extension locators by subtraction of the factorizations. In the
common product case this is the span of $YZ$ and $Y^2+tZ^2$.
Thus at most one product is possible for a fixed $D$ unless
$D$ is proportional to $YZ$. Outside this last case every selector
has at least $528-32=496$ pairs with core multiplicity at most three.
Equation (2) gives $M\le3\binom{254}{31}/496<B$.

If $D$ is proportional to $YZ$, comparing the top and bottom
coefficients fixes the scalar $H$ and the product of $T$. Each
allowed value of $f(b)$ determines a nonzero $L_T(b)$, since $b$
lies off $S$. The [uniform anchor bound](list-uniform-anchor.md)
now gives at most $2^{22}\cdot2748060743418748785683452687<B$
messages. This is the one case where we used the palette.

## 6. The odd site and three rows at once

There is another way to specify a quotient. Three exchanges with
the same deleted pair require only four pairs to describe them.
If the three gained pairs are disjoint the three equations are
automatically independent on forms of degree five. This observation
extends the theorem to **$d=7$ with $M<0.99B$**, still without any
palette condition.

### A matching with a triangle

Here $r=5$ and $k=27$. Choose twelve disjoint pairs and an ordered
triple on the remaining three sampled sites. Give each edge of the
triangle half weight in the exponent. All marginals are still uniform
and the effective sample size is $m=27/2$. Use the slightly sharper
$s=0.0308$ in (3), verified by the same test, and put
$b_Q=d_Q+\epsilon$.

For the triangle numerator take the symmetric matrix with off-diagonal
entries $\sqrt{b_{\{x,y\}}}$ and zero diagonal. Its cubic trace is
bounded by the cube of its Frobenius norm by summing over the real
eigenvalues. Thus the ordered triple costs at most
$(2\sum b_Q)^{3/2}$ when disjointness from the other pairs is dropped.

For the other twelve pairs retain disjointness. At fixed total weight
the ordered matching polynomial on nonnegative edge weights is
bounded by
$$
 (\textstyle\sum b_Q)^{12}\prod_{i=0}^{11}(1-i/127).
$$
Indeed two intersecting edges never occur in one term, so transferring
all their weight to the one with larger coefficient does not decrease
the polynomial. Repeat until the support is a matching, then pad to
127 edges and apply the elementary symmetric mean inequality.

Consequently (4) holds with $K_7$ replaced by the following number,
bounded by squaring and rational arithmetic.
$$
 \frac{\binom{254}{27}}{B\binom{33}{27}}\,
 X^5 s^{27/2} e^{13mu}
 \frac{(2X)^{3/2}}{230\cdot229\cdot228}
 \prod_{i=0}^{11}\frac{X(1-i/127)}{\binom{254-2i}2}
 <3.373.
$$

### How many rows can be dependent?

For spans of successive ranks zero through four the numbers of
distinct active $E$ inside are bounded by
$$
 (L_0,\ldots,L_4)=(0,1,3,128,508).
$$
The last entry follows from Section 3. For the others, normalize
the evaluation at each active site $x$ by dividing by $H(x)$.
The rows are now proportional to differences of normalized
evaluations. On at most six sites the evaluations are independent,
so every forest there gives independent rows. This gives the first
three entries immediately. In rank three, a connected component
with at least five vertices would contain a four-edge tree. A
four-vertex component cannot coexist with another edge outside it.
Two three-vertex components are impossible as well. Thus there are
at most six edges on a lone four-vertex component or at most
$3+\lfloor251/2\rfloor=128$ edges with all components of order at
most three.

Discard selectors with eleven antipodal or same-product pairs as
before. Put $zX$ equal to the number of ordinary incidences $(E,Q)$
in Section 3, and $yX$ equal to the number of active full-grid double
buckets. We have $0\le y\le1$, $0\le z\le1+y$ and
$a\le z+126e/X$. For continuing an independent prefix use ordinary
incidences of weight one and exceptional equations of weight ten.
The universe weighs at most $WX^2$, with
$V=1.004$ and $W=1+10V/X$. Each continuation has weight at least
$Xc$ where
$$
 c=\max(600/X,z-1016/X).
$$
Indeed any proper span covers at most $508\cdot10$ local incidences
or at most $508\cdot2$ ordinary global incidences.

Use the following three alternatives for the factor multiplying
$3.373(z+126e/X+\epsilon)^{27/2}$ in (6).

* **Repeated triple.** Write $j_Q=m_{T\setminus Q}-1$ for the
  actual exchange counts of one good retained selector. They sum to
  more than 5680. By discrete convexity
  $\sum_Q j_Q(j_Q-1)(j_Q-2)\ge128\cdot10\cdot9\cdot8+
  400\cdot11\cdot10\cdot9>15X$. For a fixed $Q$ the gained pairs
  are disjoint by interpolation, so these give independent triples.
  Their universe has size at most $X^4$. Use $(W/c)^2/15$.
* **Exceptional prefix of length $j$.** Use
  $V^j(W/c)^{5-j}/\prod_{i<j}(e-L_i)$.
* **Five double buckets.** Use $450^5/\prod_{i<5}(yX-L_i)$.
  Each choice specifies an equation using only its full bucket.

| $e$ | $y$ | Prefix | Upper bound on credit divided by $B$ |
|---|---|---|---:|
| 0–6 | $\le0.05$ | Repeated triple | 0.567 |
| 7–25 | $\le0.05$ | Three exceptional | 0.054 |
| 0–25 | $>0.05$ | Five double | 0.060 |
| 26–150 | $\le0.2$ | Three exceptional | 0.006 |
| 26–150 | $>0.2$ | Five double | 0.017 |
| 151–889 | All | Four exceptional | 0.032 |

For the double-bucket bound substitute $z=1+y$ and the upper limit
on $e$. Up to positive factors the derivative has the sign of
$27/2-\sum_{i<5}(y+C)/(y-L_i/X)$ for a positive constant $C$,
an increasing function. Hence the endpoints suffice. The other
cases use the same piecewise endpoint test as before. The total is
below 0.736. Including the discarded selectors gives
$M/B<0.989813$.

## 7. What breaks beyond this theorem?

The expense of specifying a general row grows too fast. For example,
with $d=7$, $a=1$ and ordinary singleton rows only, even replacing
the bound on choices lost to a proper span by zero leaves $K_7>18$.
Section 6 works around that failure with an extra encoding. It gives
no uniform way to handle growing $d$.

For arbitrary data, $R(x)=(w(x)-f(x))/L_T(x)$ still makes sense off
$T$. Equation (1) and the reciprocal charge remain valid. The missing
ingredient is a way to identify such a function cheaply enough to
recover part of $T$. A repeated value of $xR(x)$ produces a Laurent
function $f+cL_T/Y$ agreeing with the data on those additional sites.
Different values produce different functions. Combining their
populations, and controlling exchanges between different values, are
genuine extra problems. The scalar result also leaves messages with
dispersed physical agreements and the other rates open.

Run the numerical check from the repository root.

~~~sh
python3 scripts/probes/probe_list_reciprocal_matching.py
~~~
