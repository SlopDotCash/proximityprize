# An extra power fiber for mutual correlated agreement

## Which polynomial should pay for the common roots?

Suppose a smooth domain has size $n=mh$, with $m$ points above every value of $Y=X^m$, and the message dimension is $jm$. A polynomial of degree at most $j-1$ in $Y$ uses only $(j-1)m$ degrees upstairs. That leaves $m-1$ degrees. Putting common roots on a spare fiber uses them all. The question is how many full fibers can be won before we spend those degrees.

The [earlier construction](../../../ArkLib/Research/ProximityGap/Frontier/PuncturedSmoothMca.lean) starts with interpolation on $j+1$ points. Starting from a scalar list of dimension $j$ on the quotient and taking a divided difference *after* padding also gives only a small gain. The interpolation count can be much larger than the budget, so maximizing that count can obscure a better trade. I propose using a dimension **$j+1$** list on the quotient, spending one degree to get a different challenge for each surviving member, and *then* substituting $X^m$. One degree saved on the quotient is worth $m$ degrees on the original domain.

The ingredients have precedents. [Al Kindi](https://eprint.iacr.org/2026/2245) uses a product class and common roots. [Gao, Yang, Xu and Kan](https://arxiv.org/abs/2607.10572) count collisions of labels in a list-to-MCA transfer. The library already has [off-domain evaluation](../../../ArkLib/Research/ProximityGap/Frontier/DeepListMcaTransfer.lean) and [power projection](../../../ArkLib/Research/ProximityGap/Frontier/SmoothPowerMcaDescent.lean). The proposed contribution is the order of these operations, a quantitative choice of the omitted fiber, and its application to all four sponsor rates. The [November profile](surveys/2026-11-28-structured-profile.md#42-resulting-mca-failure-bounds-versus-budget-at-q--2256) compares a padded circuit with a transfer on the final domain. Neither comparison tests this parameter choice. I have no basis for claiming priority beyond the sources checked.

## A transfer with an exact cost

Let $V$ be the $h$ power values. Suppose a single center $u$ on $V$ has more than $A$ distinct polynomials of degree at most $j$ agreeing on at least $t$ sites each, where $1\le j<t<h$. Fix a budget $B$, and choose $L$ with

$$
 h L < (A+1)(h-t), \qquad
 j\binom{L+1}{2} < (q-h)(L+1-B).
$$

Choose $A+1$ members and mark exactly $t$ agreements on each. Counting unmarked incidences gives some $a\in V$ unmarked for at least $L+1$ members. Retain exactly that many. At any $z\notin V$, the number of labels lost on evaluating these polynomials at $z$ is at most the number of coinciding pairs. Each pair coincides at most $j$ times. The second inequality therefore gives a single $z$ with more than $B$ distinct evaluations.

Let $Z$ consist of any $m-1$ sites over $a$, and $H(X)=\prod_{x\in Z}(X-x)$. Use the same two received rows at every challenge,

$$
 U(x)=\frac{H(x)u(x^m)}{x^m-z},\qquad W(x)=\frac{H(x)}{x^m-z}.
$$

For $\gamma=-f(z)$, the polynomial $H(X)((f(Y)-f(z))/(Y-z))|_{Y=X^m}$ has degree at most $(m-1)+(j-1)m=jm-1$. It equals $U+\gamma W$ on all $tm$ marked sites and on $Z$. These sets are disjoint. If $W$ had a degree-$<jm$ representative $b$ there, then $b(X)(X^m-z)=H(X)$ at more than $(j+1)m-1$ sites. Both sides have degree at most that bound. They would coincide identically, impossible since $H$ is nonzero of degree $m-1$. This proves the required failure on the *same support*. The first failing count is at most $(h-t-1)m+1$.

## Where the argument might fail

A tempting stronger claim is that we can keep repeating the division. The first division uses the scalar to cancel $f(z)$. Division at a second point would generally prescribe another independent value. We need a common relation across the whole family before that can work. I will test this separately. The current transfer alone provides no matching safety theorem.

## The four finite bounds

Use $A=2^{131}$, $B=\lfloor q/2^{128}\rfloor$, $L=2B$, and $q<2^{256}$. The following are failure witnesses, so the first failure is at or below the displayed count. They apply also to cosets by using the actual power image.

| Rate | $h$ | $j$ | Marked $t$ | First failure at most | At $n=2^{30}$ | Previous Lean upper bound for the full range |
|---|---:|---:|---:|---:|---:|---:|
| 1/2 | 256 | 128 | 131 | $124m+1$ | 520,093,697 | 524,288,001 |
| 1/4 | 256 | 64 | 66 | $189m+1$ | 792,723,457 | 796,917,761 |
| 1/8 | 256 | 32 | 34 | $221m+1$ | 926,941,185 | 931,135,489 |
| 1/16 | 512 | 32 | 34 | $477m+1$ | 1,000,341,505 | 1,002,438,657 |

In the last three rows, group all $t$-subsets by the constant coefficient of their monic locator. At most $h$ values occur since the sites form one coset and the cardinality is fixed. Each binomial $\binom h t$ exceeds $h\cdot 2^{131}$. If $c$ is that common coefficient, then
$$
 f_T(Y)=(Y^t+c-L_T(Y))/Y
$$
has degree at most $t-2=j$ and agrees with $(Y^t+c)/Y$ on $T$. Distinct locators give distinct polynomials.

For the first row use the [reciprocal-tree argument](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListConstBaseObstructions.lean) with $d=6$, $b=129$, $v=7$ and fiber size one. Select 130 ordinary roots, omitting both anchors. One can count only masks with one oriented root at the top, 64 selected positions in one child and 65 in the other. Each child has uniform path sum six. The stored [depth-five lower counts](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListConstHalfBase256.lean) give
$$
 4 \cdot 734315535584429064192 \cdot 551975646990883995648
 =1621297171398690928859419464045561762545664 >256\cdot2^{131}.
$$
The four choices are the top orientation and which child has size 64. Uniform leaf counts give even exponent sum and a common squared locator value at the positive anchor within each product class. Split by product and then by sign, at most $128\cdot2$ classes. A winning class uses the same formula for $f_T$ with exponent 130, and at the positive anchor set the center to the common value of $f_T$ there. This gives 131 agreements at degree at most 128. Scaling the evaluation points only changes the polynomial variable.

In all rows $h\cdot2^{129} < (A+1)(h-t)$. If $B=0$ the collision cost vanishes and $q>h$ since the power image excludes zero. Otherwise $2j(2B+1)\le q-h$ follows from $B2^{128}\le q$, $j\le128$, $h\le512$. Thus
$$
 j\binom{2B+1}{2}\le(q-h) B < (q-h)(B+1).
$$
The argument works over every finite field in the indicated range on which the supplied smooth code exists. Repeating a scalar row gives the same failure for every positive width.

[SponsorPaddedDeepMca.production](../../../ArkLib/Research/ProximityGap/Frontier/SponsorPaddedDeepMca.lean) checks the four numerical failures directly against the interleaved prize predicate. Its proof uses [PaddedDeepMca.transfer](../../../ArkLib/Research/ProximityGap/Frontier/PaddedDeepMca.lean) and the quotient counts above. Both axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

### Bad-label density at the same four radii

At the four error counts in the table, in descending rate order,
[SponsorPaddedDeepMca.production_density](../../../ArkLib/Research/ProximityGap/Frontier/SponsorPaddedDeepMca.lean)
gives $\varepsilon_{\rm MCA}>2^{-r}$ for $r=125,58,124,89$, respectively.
The field and width assumptions are unchanged. This strengthens the density
estimate and leaves the first-failure upper bounds unchanged.

Let $N$ be the displayed depth-five product including its factor of four
at half rate, and $\binom ht$ otherwise. Set $A=\lfloor(N-1)/h\rfloor$,
$B=\lfloor q/2^r\rfloor$ and $L=B+\lfloor B/8\rfloor$. In each row
$hL<(A+1)(h-t)$ even with $B$ replaced by $2^{256-r}$. Thus we retain
$L+1$ candidates. For $B>0$, $8j(2B+1)\le q-h$ since $4096B\le q$,
$j\le128$ and $h\le512$. Therefore
$$
8j\binom{L+1}{2}\le 8j(2B+1)B\le(q-h)B<8(q-h)(L+1-B).
$$
For $B=0$ there are no collisions. The transfer gives at least $B+1$
bad labels, so their fraction exceeds $2^{-r}$.

## Control and obstruction to a second division

Run `python3 scripts/probes/probe_padded_deep_mca.py`. It replays the window recurrence, checks the four counts, and interpolates the folded row and direction independently on eight grids of size 32. At dimension eight each has five distinct bad labels at 13 errors. These controls check the implementation. The production argument is the count and root proof above.

For $p=97$, $h=8$ and $j=2$, take the order-eight subgroup and the complete bucket of four-site locators with constant 75. Three differences from the coefficient vector $(88,79,6)$, in increasing powers, have rows $(69,91,34)$, $(5,36,56)$ and $(47,42,1)$. Their determinant is 56 modulo 97. Therefore this family spans the full affine space of quadratics. At any two distinct points the evaluations have affine span two, since the constant and linear polynomials already map onto the two coordinates. One affine scalar cannot cancel both values throughout this family. The same argument applies to a value and first derivative at one point. It leaves open using a smaller, specially constrained family.

## Research context

[Upstream ArkLib](https://github.com/Verified-zkEVM/ArkLib/blob/167a487848640cfcf1870b6f9839be5b28a4c57c/ArkLib/Data/CodingTheory/ProximityGap/GrandChallenges.lean) specifies an adjacent crossing on the grid. The [better.codes repository](https://github.com/proximity-prize/proximity-prize/tree/4533893ea5c4fb012e057c68fb3f2381b0ceac26) tests a protocol-specific soundness score on two fixed profiles. Neither supplies this crossing at length $2^{30}$. For the opposite inequality the [capacity result](https://arxiv.org/abs/2609.05870) controls fixed slack and [Hertner](https://hexagonmath.org/pdf/2612.00949v1) studies concrete interpolation costs. The [shortened Taylor argument](sponsor-mca-interpolation-progress.md) addresses the latter here. An exact determination would still require safety through the predecessor of an actual failing count.

## A second anchor at half rate

The divided difference admits an improvement when the center can vary *within*
a fiber. At length $2^{30}$ the following counts use a written proof and a
[separate exact verifier](../../../scripts/probes/probe_half_padded_anchors.py).
The four-rate Lean construction above does not include this refinement.

| Field range | Difference patterns | Masks before fixing product and sign | Additional agreements | Failure at or before |
|---|---:|---:|---:|---:|
| $q<2^{256}$ | 285,334 | 87,112,310,521,212,340,405,584,373,399,683,915,964,760 | 7 | **520,093,690** |
| $q\le 2^{255}$ | 53,327 | 43,556,212,692,594,058,811,658,358,742,361,113,083,288 | 39 | **520,093,658** |
| BLS12-381 scalar field | 40,507 | 39,448,442,184,007,482,210,018,428,443,518,441,365,432 | 51 | **520,093,646** |

Normalize the power image to $\mu_{256}$ by scaling the original domain by
one of its elements. This preserves degrees, all agreements and simultaneous
row explanations. Write $\zeta$ for a generator. Choose sets $T$ of size
130 avoiding $1,-1,\zeta^{192}$. Reserve the last fiber for the $m-1$
common roots, where $m=2^{22}$. As in the one-anchor argument let $L_T$
be the monic locator. We want $L_T(0)$ and $L_T(1)$ fixed and a *small
set* of possible $L_T(-1)$ values.

Use the reciprocal tree whose nodes are the pairs $\{j,-j\}$ with
$1\le j\le127$. Its root is 64, the children of an even $j$ are $j/2$
and $128-j/2$, and each node has occupancy 0, 1 or 2. Prescribe the
sum along every root-to-leaf path to be seven. The root has occupancy
$c\in\{0,1\}$ with just one orientation allowed. At each branching node
record the **signed difference** of its children's occupancies. The
difference is zero immediately above the leaves. Keep only patterns
with sum of absolute differences $c,c+2,\ldots$ at most five.

Here is why these data suffice. Put $U_j=(1-\zeta^j)(1-\zeta^{-j})$.
The identity $U_{2j}=U_jU_{128-j}$ expands
$L_T(1)^2/L_T(0)$ into a product of leaf weights with the prescribed
path exponents. Also the sum of all path sums is even and each internal
occupancy contributes an even amount to it. Thus the number of odd
exponents in $T$ is even and $L_T(0)$ has at most 128 possibilities.
Fixing this product and the sign at 1 costs at most a factor 256.
Translating all exponents by 128 to evaluate at $-1$ preserves the root
occupancy and exchanges every pair of sibling occupancies. Along any
given path the correction to seven is a sum of the recorded differences
with signs determined by the path. Consequently each pattern gives at most
two values of $L_T(-1)$ once the product is fixed.

To count a pattern below a node, let $t$ be the required path sum
*excluding* that node. Use a polynomial in $Z$ marking the selected size,
equal to $[t=0]$ at a leaf. Orient the children so that the difference
$d$ is nonnegative. The recursion on their patterns $A,B$ is
$$
 C_{d,A,B}(t)=\sum_{x=0}^{2-d}\binom2{x+d}\binom2x Z^{2x+d}
                 C_A(t-x-d)C_B(t-x).
$$
Read coefficient $130-c$ at $t=7-c$. For $d>0$ take ordered child
classes and double the product of their multiplicities. For $d=0$
take unordered child classes and double only for unequal classes.
This counts actual signed placements. Their sets of masks are disjoint,
including across the two choices of $c$. The verifier checks each total
multiplicity against the corresponding coefficient of
$(1+2Z+2Z^2)^{31}$, tests the recursion by direct enumeration on
12 sites, and uses base $2^{256}$ to pack size counts since at most 252
sites remain below the root.

Use a budget cap $B_*$ of $2^{128}$ or $2^{127}$ for the first two
rows. For the last row take the exact BLS budget
$B_*=154095187621958656428822154526901524485$.
Take patterns in decreasing order of coefficient until the count reaches
$256(B_*+256)$. One product and sign therefore leave at least $B_*+256$
distinct $f_T$ of degree at most 128.
At the positive anchor use the common $f_T(1)$. For each of the $N$
chosen patterns assign $g=\lfloor m/(2N)\rfloor$ sites at the negative
anchor to *each* possible $f_T(-1)$, using disjoint groups. All assignments
are made before drawing a scalar. In the formula for $U(x)$ use these
site-specific values in place of $u(x^m)$. The proof of agreement and
nonexistence of a joint explanation is unchanged on the original sites.
Each member gains at least $g$ additional agreements.

Finally, with $B=\lfloor q/2^{128}\rfloor$ keep $2B+1$ members if $B<256$
and $B+256$ otherwise. The first case uses the earlier collision estimate.
In the second, $q-256\ge B^2$ since $256\le B<2^{128}$, and
$128\binom{B+256}{2}<256B^2$. Thus more than $B$ different labels survive
at a common evaluation point in both cases.
