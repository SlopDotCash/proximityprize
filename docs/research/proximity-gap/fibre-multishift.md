# How many residue classes can occur in a half-rate list?

**Written proof with a finite arithmetic replay.** Let $n=2^{30}$,
$k=n/2$, $a=722350000$, $p$ at least the BLS scalar prime, and let the
grid be a multiplicative coset of size $n$ over the prime field. Fix
one scalar received word $U$. Use all degree-below-$k$ messages with
at least $a$ agreements. For $m\mid k$ and $0\le r<m$, a class means
one coset of $X^r\mathbb F_p[X^m]$ in this message space, restricted to
the list. Its ancestor at $h\mid m$ is its class modulo $h$ with residue
$r\bmod h$. Its parent uses $h=m/2$. Let $N=n/m$.

The code for all arithmetic is [the arithmetic verifier](../../../scripts/probes/probe_fibre_multishift.py), runnable by
`python3 -B scripts/probes/probe_fibre_multishift.py` with no external dependencies. It verifies
the finite inequalities. The geometric steps remain written.

For the joint caps marking **722,292,558** see §6. The elementary
Sidon property and the two- and three-member obstruction in §5 apply
at both markings. The verifier prints the comparisons for both thresholds.

## Results

1. **Elementary concentration.** For $m\ge4$, if one class contains six
   or more messages, **every class with at least five** lies in its
   parent. If one contains ten or more, **every class with at least
   four** lies in its parent. Always at most four parents contain classes
   of size at least five. At $m\ge8$ all such classes share a grandparent.
2. **Few small classes outside one ancestor.** The following bounds
   count classes of size **at least four**, allowing any number in the
   indicated exceptional ancestor. The exception can be omitted when
   every ancestor has at most fourteen messages, by using three times
   the middle column as the total bound.

| Minimum $m$ | Number of covering ancestors | Modulus of each ancestor | Classes outside one ancestor |
|---:|---:|---:|---:|
| 8 | 202 | $m/4$ | 603 |
| 16 | 8 | $m/8$ | 21 |
| 32 | 5 | $m/16$ | 12 |
| 64 | 4 | $m/32$ | 9 |

3. **Counting inside the parent.** For every $m\ge2$, at most $436N$
   classes contain eight or more messages and at most $172N$ contain
   nine or more. For $m\ge4$, at most $183430n$ classes contain four
   or more **outside one parent**. These assertions use first-order
   interpolation.
4. **A cap including the exceptional class.** For every $m\ge1024$
   the size of any individual class is at most $B(N)$ from §4, independent
   of $p$. For example,

| $m$ | $N$ | Upper bound on one class |
|---:|---:|---:|
| 1,024 | 1,048,576 | $4.332\cdot10^{37}$ |
| 2,048 | 524,288 | $2.709\cdot10^{36}$ |
| 4,096 | 262,144 | $1.695\cdot10^{35}$ |
| 16,384 | 65,536 | $6.663\cdot10^{32}$ |
| 1,048,576 | 1,024 | $7.603\cdot10^{26}$ |

   This uses fourth-order interpolation and weighted Taylor incidence.
   Combining results 2 and 4, for $m\ge32768$ the total number of
   messages belonging to **all** classes of size at least four is
   at most $B(32N)+42$. Each of the other three ancestors contributes
   at most fourteen messages. Other rows work the same way as soon as
   the ancestor modulus is at least 1,024.

The [joint caps](joint-caps-half.md)
already give written safety for the unrestricted list down to 722,292,558
hits, a stronger radius than the marking used here. The BLS budget is
about $1.541\cdot10^{38}$. The [single-shift argument](fibre-class-separation.md)
covers classes with ten or more messages. The results here sharpen structural
counts. They do not advance the unrestricted radius, count all classes
of sizes one to three, or give a new cap for an exceptional class
at every smaller modulus. A parent splits into disjoint children for
**one fixed lifted residue**. Splits for different lifted residues are
different partitions and cannot be added.

## 1. Several shifts at once

Take $L$ distinct messages in a class with base $F$, and denote their
quotients by $Q_i$, of degree below $N/2$. Write
$V(x)=(U(x)-F(x))/x^r$. Fix an order-$m$ element $\tau$. For each $x$
and power of two $q\le m$, observe $V(\tau^j x)$ for $0\le j<q$.
Let $b_v$ denote the multiplicity of symbol $v$ among the observations
and $c_v$ its multiplicity among $Q_i(x^m)$. Define

$$
 s_x=\sum_v b_v(b_v-1),\qquad H_x=\sum_v b_vc_v,\qquad
 D_x=\sum_v c_v(c_v-1).
$$

Summing over $x$ gives $\sum H_x\ge qLa$ by permutation of the grid.
Each ordered pair of distinct quotients agrees on at most $N/2-1$
fibres. Thus $\sum D_x\le (n/2-m)L(L-1)$.

For each row below, the integral inequality
$s_x\ge A H_x-B D_x+C$ holds. To check it, enumerate partitions
$c_1+\cdots+c_s=L$ into positive parts. Start with $f_0(0)=0$ and
$+\infty$ elsewhere. Compute
$f_j(i)=\min_{0\le t\le i}(f_{j-1}(i-t)+t(t-1)-A c_jt)$.
The minimum of $f_s(i)$ for $i\le q$ plus
$B\sum c_j(c_j-1)$ is at least $C$. Unused observations have
nonnegative pair cost, so this includes every possible symbol pattern.
The replay checks every partition. This is the edge charge of
`FibreEdgeBound.lean` extended to a larger set of observations.

| $q$ | $L$ | $A$ | $B$ | $C$ | $z$ approximately | Cover | $j$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|4|4|3|2|−12|0.690963| | |
|4|5|2|1|−8|0.742470|4|3|
|4|6|2|1|−8|0.774297|1|1|
|4|10|7/6|1/3|−20/3|0.810659|1|1|
|8|5|14/3|5|−100/3|0.754374|1|1|
|8|4|5|6|−32|0.707831|202|143|
|16|4|11|82/3|−136|0.723373|8|6|
|32|4|23|116|−560|0.730392|5|4|
|64|4|45|450|−2088|0.734617|4|3|

For each class let $S$ be the triples $(x,i,j)$ with $0\le i,j<q$,
$i\ne j$, and $V(\tau^ix)=V(\tau^jx)$. In this universe of size
$M=nq(q-1)$ the preceding calculation gives

$$
 |S|/M\ge z=\frac{AqLa/n-BL(L-1)/2+C}{q(q-1)}.
$$

Two classes in **distinct ancestors modulo $2m/q$** have
$|S\cap S'|< M/2$. Indeed $\tau^{j-i}$ has order divisible by $2m/q$,
as $0<|j-i|<q$. Writing $P=F-G$ for the base difference and
$\lambda=\tau^{j-i}$, a simultaneous match forces $\tau^ix$ to be
a root of $P(\lambda X)-\lambda^rP(X)$. This polynomial has degree
below $k$ and is nonzero by the coefficient test and the distinct
ancestors. Sum the root bound over ordered pairs. It is important to
take **consecutive powers of the order-$m$ generator** here.

For $t$ representatives from distinct ancestors, the integral packing
inequality from `FibrePackingIntegral.lean` yields
$4jt z\le2j(j+1)+t(t-1)$ by summing $(d-j)(d-j-1)\ge0$ over
point multiplicities $d$. The displayed choices of $j$ contradict
this at $t$ one more than the cover. For two different thresholds,
the intersection bound implies $z+z'\le3/2$. Both the pair $(5,6)$
and the pair $(4,10)$ at $q=4$ violate this, giving the two mixed
claims. At a fixed ancestor modulus at most one class has size at
least fifteen by `FibreClassCounts.unique15` from the separate snapshot.
All others contain at most three disjoint children of size four or more.

## 2. Sampling a quotient word

For a list of polynomials evaluated on $N$ distinct sites, let each
site give a probability distribution on observed values. Suppose
every candidate's sum of hit probabilities is at least $t$ for an
integer $t$. Independently draw one value per site. Each candidate
has probability at least $1/2$ to reach $t$ actual agreements. Thus
a list bound $C$ for every unweighted word at $t$ gives $2C$ for
the original list by linearity of expectation.

Here is a proof of the probability assertion. Reduce success probabilities
to make the mean exactly $t$ by coupling. Among independent Bernoulli
vectors with this mean minimize the upper tail probability and, among
minimizers, the number of nondeterministic variables. Two unequal
interior probabilities cannot occur. At fixed sum the objective is
affine in their product by conditioning on the others, so either moving
to the boundary or equalizing strictly improves it, or the objective
is constant and the boundary reduces their number. After deterministic
terms are removed we have a binomial with parameters $u+v,u/(u+v)$,
where $u,v$ are positive integers unless everything is deterministic.

For $u\le v$ let $f$ be its mass function. The ratios
$f(u+i)/f(u-1-i)$ for $0\le i<u$ start at $(v+1)/v$ and are
nondecreasing. Indeed the ratio of consecutive ratios is
$u^2(v-i)(v+2+i)/(v^2(u+1+i)(u-1-i))\ge1$. This proves the upper
tail claim. For the opposite tail at $u$ compare $f(u+i)/f(u-i)$
for $0\le i\le u$. The sign of its change from $i$ to $i+1$ is
that of $uv(u-v)+i(i+1)(v^2-u^2)$. Hence
$f(u-i)-f(u+i)$ for $i\ge1$ changes sign at most once, from positive
to negative, counting zero masses outside the support. Its sum weighted
by $i$ is zero by the mean, so its unweighted sum is nonnegative.
This proves the lower tail claim. Reflection gives the needed upper
tail for $u>v$ as well.

## 3. First-order bounds for the children of one parent

For $L=8,9$, apply `FibreEdgeBound.Large.edge` with $d=6,c=12,e=18$,
retaining the exact $N/2-1$ agreement cap in its vote-energy step.
For the shift $\tau$, the number of matching sites satisfies

$$
 s\ge n\sigma_L+mL(L-1)/18,\qquad
 \sigma_L=\frac{24La/n-L(L-1)-48}{36}.
$$

By §1 all these children share a parent when $m\ge4$. For $m=2$
there is only one parent. Subtract its base and divide by $x^r$ to
give $W(x)$. Put $j=(r+m/2)\bmod m$. Every candidate in it now has the form
$A(x^m)+x^{j-r}B(x^m)$ with both polynomials of degree below $N/2$. Distinct children are indexed by distinct $B$. A
matching edge in that child means

$$
 B(x^m)=\frac{W(x)-W(\tau x)}{2x^{j-r}},
$$

since $\tau^{j-r}=-1$. Choose $x$ uniformly within each fibre to
obtain a distribution of observations of $B$ at its $N$ sites.
The expected score is at least $T=\lfloor N\sigma_L+L(L-1)/18\rfloor$.

Apply the first-order [normalized curve estimate](first-order-normalized-curve.md)
and its [slot formula](first-order-integral-families.md).
With $D=N/2-1$, multiplicity $r_0$, jet degree $b$ and derivative cap
$v$, the unweighted list is bounded by

$$
 2bv-v^2+b+D(4bv-2b-2v^2)+v(N-D)/(T-D).
$$

The replay checks the strict slot surplus and the charge at each
dyadic $4\le N\le2^{29}$ with $T\le N$. Take
$(r_0,b,v)=(20,27,5)$ for eight and $(14,19,3)$ for nine.
The bounds are $218N$ and $86N$, respectively, before §2. If $T>N$
the classes are impossible. For $N=2$ all quotients are constants
and at most one can pass half the sites.

For the separate size-four assertion in result 3, the $q=4$ bound
implies that some shift $\lambda=\tau^d$, $d=1,2,3$, gives at
least $\lfloor z n\rfloor$ hits of the polynomial
$F(\lambda X)-\lambda^rF(X)$ against $U(\lambda x)-\lambda^rU(x)$.
At $N=n$ the same first-order test with $(222,306,68)$ bounds this
list by $36686n$. For $d=1,3$ the map is injective on classes. For
$d=2$ it is injective on parents, each with at most three such children
aside from the unique possible parent with at least fifteen messages.
This gives $(1+1+3)36686n$ outside that parent.

## 4. Bounding an exceptional class directly

Apply §2 to the observation $V(x)$ for uniform $x$ in each $m$-fibre.
Each quotient in this fixed class has expected score at least $a/m$.
Use $T=\lfloor a/m\rfloor$, $K=N/2$, $D=K-1$. For $N\le8$, two
members of the class have at least $2a-n$ common hits, which exceeds
$m(N/2-1)$ for $N\le4$. For $N=8$ use Cauchy on the site hit counts
to get $L(a/n)^2\le1+(L-1)(1/2-1/N)$ and thus $L\le8$.
Set $B(2)=B(4)=1$ and $B(8)=8$.

**Interpolation on the quotient.** For $16\le N\le2^{20}$ use
$(r_0,W,v)=(500,350,675)$ except at $N=1024$ where we use
$(800,560,1080)$. For the order-four Hasse jets $Y_0,\ldots,Y_4$
take all monomials $X^x Y^b$ with $t=\sum b_i\le v$,
$w=\sum i b_i\le W$, $x+Dt<r_0T$. Let $C(t,l)$ count four
nonnegative integers of sum at most $t$ and weight below $l$ with
weights $1,2,3,4$. A lower bound for the source is

$$
 r_0 T\sum_{t=0}^v C(t,W+1)-D\sum_{t=0}^v t C(t,W+1).
$$

At a single site translate $X$ and $Y_0$ to zero, which preserves
the support. Write $Y_0=E+XY_1-X^2Y_2+X^3Y_3-X^4Y_4$.
For an agreeing polynomial, $E$ has order at least five by Taylor
expansion at $X$ back to zero. Impose vanishing on coefficients with
$X$ exponent plus five times $E$ exponent below $r_0$. A source
monomial in block $(t,i=w-x)$ only meets outputs with contact
$t-i+c_2+2c_3+3c_4+4\epsilon$, where $c_j$ are the exponents on
$Y_j$ and $\epsilon$ is the exponent on $E$. These four indices
determine the output in this block. Counting the smaller of rows and
columns gives the per-site rank bound

$$
 R_0=\sum_{t=0}^v\sum_{i=1-r_0}^W
 \min\{C(t,i+r_0-t)-C(t,i-t), C(t,W+1)-C(t,i)\}.
$$

The replay gives the two source coefficients and the rank in order,

| $r_0$ | First sum | Second sum | $R_0$ |
|---:|---:|---:|---:|
|500|14691239140|5999214658505|1941907696485|
|800|150440044611|98285129989171|31783013028971|

The source exceeds $NR_0$ at all stated lengths. Thus a nonzero
equation $H$ exists. It vanishes identically on every polynomial with
at least $T$ hits by degree and multiplicity.

**Counting.** Use the regular estimate from
[weighted pinned Taylor](weighted-pinned-taylor.md)
at order four, and the singular intersection argument of
[weighted separant lists](weighted-separant-lists.md).
The following gives the details of the combination. Define

$$
 J=v+5W,\qquad M=\prod_{i=0}^4(1+5i),\qquad
 R=KN(5+2(J-21))/T,\qquad P=KN(2v-2)/T.
$$

Factor $H$ over the rational function field in the grid variable.
Each factor has jet degree at most $v$ and index at most $W$.
The weighted degrees $J_G$ for weights $1+5i$ sum to at most $J$.
At an independent transcendental centre, regular solutions of each
order-four factor $G$ are distinguished by their five initial jets.
A shifted power lift of these jets has $M$ points per jet, using
shifts off the finite coordinate sets. All weights are prime to $p$.
On any subset with more than $R\ge M$ lifted points there are two
distinct messages, so fewer than $K$ sites are common hits. If $b$
sites are common, read the first $K-b$ Taylor coefficients and the
common values. This determines every test by affine interpolation.
The weighted Taylor recurrence, clearing powers of the separant, gives
degree at most $(K-b)(5+2(J-21))$ upstairs. Thus
$(N-b)(K-b)(5+2(J-21))\le R(T-b)$. On a variety of dimension at most
$j$ and sum of degrees $d$, the incidence bound is $dR^j$: on each
positive-dimensional component with more than $R$ points, discard
common hits, cut with each other test, apply Bézout and induct. A miss
makes the corresponding section proper. Small subsets and points
satisfy the same bound directly at their respective dimensions.
This charges at most $J_G R^4/M$ for the regular branch.

For a singular trajectory with some nonzero last-slot derivative,
let $h\ge2$ be the first nonvanishing order. It is regular on
$\partial_{Y_4}^{h-1}G$ and lies also on $G$. The two equations are
coprime by irreducibility and the strict drop of last degree. The
initial centre is transcendental, so codimension at least two is
preserved there, under algebraic closure and under the finite shifted
power map. After lifting the intersection has degree sum at most
$J_G^2$ and dimension at most three. Apply the same tests using the
derivative equation, charging $J_G^2R^3/M$ per $h$. There are at
most $v$ derivative choices. All degree and separability guards hold
since $p$ exceeds the interpolation orders, degrees and $N$.

If all last derivatives vanish, so does the leading coefficient in
$Y_4$. Combine these coefficients and all lower-order factors into a
single nonzero equation of order at most three and jet degree at most
$v$. At each lower order, solutions regular on the equation or on any
of its successive last-variable derivatives cost at most $vP^3$ per
derivative, by the same pinned estimate with unit weights. There are
at most $v$ choices including derivative zero before reaching a leading
coefficient independent of the last slot. Continue on that leading
coefficient for the remaining cases. Order zero costs at most $v$
by the polynomial root bound. Thus $4v^2P^3$ covers all lower orders.

Adding the branches, dividing out the lift as indicated and using
the factor two from §2 gives the claimed cap

$$
 B(N)=\left\lfloor 2\left(\frac{JR^4+vJ^2R^3}{M}
                          +4v^2P^3\right)\right\rfloor .
$$

This directly bounds the original class even with incomplete fibres.
The random draw does not require that a single transversal recover
every candidate.

## 5. Two- and three-member classes without geometric inputs

The [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListSidon.lean)
`evalList_unique` proves the next statement even for arbitrary finite
interleavings. The proof counts agreements of whole symbols, then uses
a differing coordinate to bound the number of common roots. The
specialization `half_rate_unique` covers the lower [coupled boundary
threshold](joint-boundary-list.md) of 722,283,000 hits as well. The
numerical multishift bounds in §6 use the older, higher threshold.

**Sidon property of the full list.** On any injective grid in odd
characteristic, if $3a>n+2(k-1)$ then each nonzero polynomial difference
$h$ occurs for **at most one ordered pair** in the entire list. First,
any three distinct collinear messages agree all together at no more
than $k-1$ sites. At any other site at most one hits, so such a triple
would imply $3a\le n+2(k-1)$.

If $(f,f+h)$ and $(f+g,f+g+h)$ are distinct pairs, then $g\ne0$.
When $g=\pm h$ these messages include a forbidden three-term progression.
Otherwise all four of $h,g,h+g,h-g$ are nonzero. At a given site let
$t$ be the number of hits among the four messages and $R$ the number
of zeros among these four difference polynomials. At least three hits
force $h=g=0$ at that site, so $R=4$. Two hits force $R\ge1$.
Consequently $3t\le4+2R$ pointwise. Summation would imply
$12a\le4n+8(k-1)$, a contradiction.

This threshold is sharp on every such grid. Choose a nonzero $h$
vanishing on exactly $k-1$ grid sites, for instance their monic
vanishing polynomial. On these sites take $U=0$. Split the other
$n-k+1$ sites as evenly as possible among $0,h,2h$, setting $U$ to
the designated value. Each of the three messages has at least
$\lfloor(n+2(k-1))/3\rfloor$ hits and the difference $h$ occurs twice.

Here is a direct numerical reduction for fixed $(m,r)$. Let $L_i$
be all the nonempty class sizes and $D=N/2-1$. Every within-class
difference is $X^r H(X^m)$ for a nonzero polynomial $H$ of degree
at most $D$. Since the pair has at least $2a-n$ common hits, $H$
has at least $u=\lceil(2a-n)/m\rceil$ roots on the $N$ quotient sites.
By uniqueness of oriented differences,

$$
 \sum_i L_i(L_i-1)\le
 \begin{cases}
 {N\choose u}(p^{D+1-u}-1),&u\le D,\\
 0,&u>D.
 \end{cases}
$$

Indeed for each fixed set of $u$ roots divide by its monic vanishing
polynomial. This gives one simultaneous budget for pairs and triples,
with each size-two class costing two units and each size-three class
costing six. The same reduction applies to **any restricted inventory**
of possible differences, without the binomial union bound.

The Lean corollary `evalList_palette` also works without a root count.
Suppose distinct translates of one finite set of words $P$ contribute
subsets of sizes $L_i$ to the list. Any ordered pair of distinct elements
of $P$ can occur together in at most one of these translates. Otherwise
its nonzero difference repeats. Thus $\sum_i L_i(L_i-1)\le |P|(|P|-1)$.
This controls the number of two- and three-member classes when the
collection of allowed quotient words is small. The theorem imposes no
bound on the size of that collection.

Furthermore each triple within a class gives linearly independent
$H,G$ from one anchor. The number $z$ of their common quotient roots
satisfies
$$
 \lceil(3a-2n)/m\rceil\le z\le
 3D-\lceil(3a-n)/m\rceil.
$$
The lower bound uses the triple intersection. For the upper bound,
the three pairwise difference root sets meet exactly at the common
roots. Count one possible hit everywhere, a second on their union,
and a third at common roots. This gives $3a\le n+m(3D-z)$.
In particular $z\le D-1$ also follows from independence.
These counts do not control the number of unrestricted differences
at large $N$ sharply enough for the production cutoff.

**Why packing the observations alone stops before three.** The following
are exact feasible examples in the relaxation retaining hit frequencies,
within-class pair agreement and intersections of shift-match sets.
For each abstract fibre choose a vote configuration, then sample the
observations independently conditional on that configuration. Distinct
sites on a fibre have the same collision probability for *every*
nonidentity shift. The listed pair agreement probabilities are strictly
below $1/2$.

* For two votes use a single double symbol with probability $49/100$.
  In this case observe it with probability $91/100$ and a fresh symbol
  with the remainder. Otherwise use two singleton symbols with
  observation probabilities $455/1000$ each and one fresh symbol with
  the remainder. Each candidate's score fraction is $13559/20000$,
  pair agreement is $49/100$, and shift match is $1250069/2000000$.
* For three votes use a triple symbol with probability $24/100$ and
  always observe it. Otherwise choose the singleton uniformly, with
  its two companions sharing a symbol. Observe the pair symbol with
  probability $71/100$ and the singleton with probability $29/100$.
  Each score fraction is $1683/2500$, each pair agreement $37/75$,
  and shift match $85879/125000$.

Both score fractions exceed $722350000/n$. Take independent products
of any finite number of these abstract classes. Two classes intersect
in shift matches with probability the product of their two shift-match
frequencies, strictly less than $1/2$. All probabilities are rational
and can be realized on a finite multiset of abstract fibres. Hence
no bound on the number of size-two or size-three classes follows
from just these scale-independent linear statistics and pairwise
shift packing. This example does not enforce a fixed production
length, actual low-degree polynomials or the algebraic compatibility
of their base differences on a common received word. It does not
assert that such lists exist.

## 6. Joint caps marking at 722,292,558

All numerical inputs below are checked afresh by the second half of
the replay. The Sidon inequality remains strict. For §1 the same
local certificates give these lower bounds and packing counts.

| $q$ | $L$ | $z$ exactly | Cover | $j$ |
|---:|---:|---:|---:|---:|
|4|4|92710823/134217728| | |
|4|5|199257281/268435456|4|3|
|4|6|311686901/402653184|1|1|
|4|10|3915967445/4831838208|1|1|
|8|5|4251511765/5637144576|1|1|
|8|4|664880707/939524096|256|181|
|16|4|485342223/671088640|8|6|
|32|4|3038318593/4160749568|5|4|
|64|4|690046531/939524096|4|3|

Both mixed sums still exceed $3/2$. For the exception count use
sixteen instead of fifteen in the single-edge uniqueness test.
With $L=16,d=12,c=42,e=72$ the lower bound
$(4dLa/n-L(L-1)-4c)/(2e)$ exceeds $3/4$. Thus each other ancestor
still contains at most three children of size at least four.
The outside counts in result 2 become **765, 21, 12, 9**. For
$m\ge32768$ the total message bound becomes $B(32N)+45$.

For §3 replace $(20,27,5)$ by $(22,30,5)$ for size eight. The caps
become $490N$ and $172N$, respectively. The size-four first-order parameters
and cap are unchanged, with $T=741686584$ replacing $741916352$. For §4 use $(530,375,715)$ at all dyadic
lengths from $16$ to $2^{20}$ inclusive. The source sums and rank are
$20357259904,8822304294984,2846264584577$. The formula for $B(N)$
with these parameters bounds the exceptional class at $m=1024$ by
**60336824210335289567824934135277021599**. All larger moduli have
smaller caps. These remain written bounds at the existing marking.
