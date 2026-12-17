# Large sixteenth-rate lists without periodic pairs

Let $n=2^{30}$, $h=2^{21}$, $k=32h$ and $t_*=34h=71303168$.
Use a sponsor prime $P_{\rm BLS}\le p<2^{256}$ with $n\mid p-1$.
Scale the evaluation coset to $\mu_n$. All constructions give scalar
messages of degree below $k$ for one received word per construction.
Repeating the row works at every positive interleaving width.
The first two rows below describe selected subfamilies. Other
messages can have many hits at the same centre.

For **actual** hit sets use the [coset distance](sixteenth-coset-moments.md)
$$
 d_h(S,T)=\min_{c\in\mathbb Z^{\mu_{512}}}
 \sum_{x\in\mu_n}|1_S(x)-1_T(x)-c_{x^h}|.
$$
The following examples limit what coset structure can be deduced from
a large list. They leave the unrestricted problem at $t_*$ open.

| Agreements | List size | Every distinct pair |
|---|---:|---|
| $t_*-24=71303144$ | $>2^{130}$ | Symmetric difference cannot be a union of nontrivial cosets |
| $k+3h/2-1=70254591$ | $>2^{128}$ | $d_h\ge2h$ |
| $k+r$ for some $r\ge1434000$ | $>2^{159}$ | $d_h>2^{26}$ and more than $2^{26}$ mixed antipodal pairs |

## A punctured fibre construction

Write $Y=X^h$ and choose $z$ of order 512. Set aside exponent zero
and the reserve
$$
 R=\{21,35,52,89,135,163,176,187,207,229,266,354,382,416,485\}.
$$
Every residue modulo 512 is the sum of ten distinct members of $R$.
The probe starts at the singleton sum zero for size zero, and on
reading $x$ adds the previous size-$i-1$ sums shifted by $x$ to
the size-$i$ sums, in descending size order. The final size-ten
set has cardinality 512.

For every 23-subset $A$ of the other 496 exponents, complete it
with ten reserve exponents to a 33-set $T_A$ summing to zero
modulo 512. Thus $L_A(Y)=\prod_{j\in T_A}(Y-z^j)$ has common
constant $C=-1$. In each ordinary fibre choose a point $x_j$.
Let $H$ be monic with simple roots at those 496 points and
$h-1-496$ other distinct points over exponent zero. Put
$$
 f_A(X)=H(X)\frac{Y^{33}+C-L_A(Y)}{Y},\qquad
 w(x)=H(x)\frac{(x^h)^{33}+C}{x^h}.
$$
The constant and leading terms cancel, so $\deg f_A\le31h+h-1$.
The exact hit set consists of the 33 fibres together with the roots
of $H$. There are precisely 23 overlaps. This gives $34h-24$ hits
for each of
$$
 \binom{496}{23}=2283658594967153663973450335583258674400
$$
distinct messages. Indeed on every fibre indexed by
$A\triangle A'$ the symmetric difference of hit sets is the full
fibre except $x_j$. It contains $-x_j$. Every nontrivial subgroup
of $\mu_n$ contains $-1$, ruling out a union of nontrivial cosets.

Allowing singletons, at least 42 cosets in total are required,
including at least two singletons. In a punctured fibre the chain
of subcosets containing the omitted point has one sibling at each
of 21 successive splits. These siblings partition the punctured
fibre. Any coset meeting it and avoiding the omitted point lies
inside one sibling, by nesting of intersecting dyadic cosets.
At least two ordinary fibres differ. On the other hand
$d_h=|A\triangle A'|\le46$ since each puncture costs just one
against the best constant. This example leaves room for approximate
structure.

### Optimal loss with a common set of extra hits

Allow **any** overlapping subfamilies whose exact hit sets are
unions of 33 fibres with a common fixed set $B$ of at most $h-1$
points. The reserve, exponent sum and completion rules may vary.
If all sets have at least $t_*-23$ hits, each selection overlaps $B$
in at most 22 points. Mark every fibre meeting $B$. At least eleven
unmarked fibres are needed in a selection, so at most 501 fibres
are marked. Two selections with the same trace on the marked
fibres differ by full fibres alone. Hence the required absence of
a periodic pair bounds the list by
$$
 \sum_{i=0}^{22}\binom{501}{i}
 =145485860425814927724303511464579577952
 <\lfloor P_{\rm BLS}/2^{128}\rfloor .
$$
Thus 24 is the minimum loss for an over-budget example in this
model. Even different representations of the displayed centre as
$H(X)(Y^{33}+C)/Y$ with $\deg H<h$ give the same $H$. After
multiplication by $Y$ the polynomials have degree below $n$ and
agree on the grid, and the terms of degree at least $33h$ recover
$H$. The trace bound does not cover arbitrary additional hits
depending on the message.

## Separation on the coarser quotient

Let $g=h/2$, take $z$ of order 1024 and temporarily put $Y=X^g$.
Index reciprocal pairs by $1\le j<512$, with members $j,1024-j$.
They form a nine-level tree rooted at 256 with children
$x,512-x$ at $j=2x$. Indeed each child has one less factor of
two and each nonroot index has a unique parent. Choose a cut
meeting each root-to-leaf path exactly once. Orient each selected
node by taking one of its two members. We seek sets $T$ of 66
resulting exponents with a common phase $\sum_{a\in T}a\bmod 2048$.
All phases are even since the root is even, expanding an even node
gives child labels summing to 512 and orientation preserves parity.

For $\omega$ of order 2048 with $\omega^2=z$, set $i=\omega^{512}$
and $W(v)=i(v^{-1}-v)$. Then
$W(v)W(i/v)=W(v^2)$ and $W(-1/v)=W(v)$.
Thus $\prod_{a\in T}W(\omega^a)$ is constant, by expansion from
the root. Since $1-z^a=\omega^a W(\omega^a)/i$, the locators
$L_T(Y)=\prod_{a\in T}(Y-z^a)$ of equal size and phase have
common values at both zero and one.

Fix a locator $L_R$ of that phase. Let $H$ have degree $g-1$
with $g-1$ distinct roots over $Y=1$. Take
$$
 f_T(X)=H(X)\frac{L_R(Y)-L_T(Y)}{Y(Y-1)}.
$$
The quotient is polynomial of degree at most 63 in $Y$, giving
degree below $64g=k$. Away from $Y=1$ use the received value
$H(X)L_R(Y)/(Y(Y-1))$. Over one use zero at the roots of $H$
and choose a value avoiding the retained messages at the single
remaining point. We retain only the certified number below, less
than $p$. The hit sets therefore consist of 66 fine fibres plus
the common $g-1$ points.

Put $v_T(a)=1_T(a)-1_T(a+512)$ for $0\le a<512$. A coarse fibre
contains these two fine fibres. The minimum sum of absolute
deviations of two numbers from an integer constant is their
absolute difference for integral inputs. Hence
$$
 d_h(S_T,S_U)=g\|v_T-v_U\|_1.
$$

### Counting signatures and nearby pairs

Consider a subtree whose root is expanded. Its children $x,512-x$
occupy the two projection coordinates $x,512-x$, disjoint from
all other such blocks. Reverse the sign of the second coordinate
in each block, an isometry. A selected left child gives one of
the two positive unit vectors, a selected right child one of the
two negative unit vectors.

* Selecting both gives $(1,-1),(-1,1)$ or zero. Zero admits two
  hidden orientations.
* Selecting only one gives four distinct vectors and the other
  child is expanded.
* Expanding both gives a zero block and two independent subtree
  signatures. Exclude the case where both signatures are zero,
  already represented by selecting both children.

These alternatives are disjoint and exhaustive for distinct
signatures. Recursively using the two-child selection for zero
gives a minimum-size representative. Its only ambiguity is at
the hidden orientations. Counting size by $Z$ and hidden selections
by $V$ gives
$$
 A_1=0,\qquad A_d=(2+V)Z^2+4ZA_{d-1}+A_{d-1}^2-
                 \mathbf1_{d\ge3}V^2Z^4 .
$$
Keep the signatures of canonical size 66. Join distinct signatures
at distance at most two. All distances are even by parity of size.

The probe counts ordered pairs, including the diagonal, by applying
these alternatives independently to each copy. Each transition
records the local vector, size, two child states and coefficient.
State F expands a node, O supplies an absent subtree of size zero,
and Z supplies the canonical zero signature of size two. In F
the last exclusion has coefficient $-1$ and child states Z,Z.
For a pair of transitions, add the distance between local vectors,
then convolve the two child counts in both sizes and distance,
multiplying by the two coefficients. All exponents are nonnegative,
so truncation at sizes 66 and distance two is exact. This gives
$$
 M=[Z^{66}]A_9(Z,1)=26467087152957301007418844171689501726343168,
 \qquad
 Q=\sum_v(1+\deg v)=18580295911914796072997310003303746620608217088.
$$

### Recovering enough phases

At a hidden selection the two possible sums differ by $1024-4x$.
After division by four the increments are distinct integers in
$[1,255]$ modulo 512. For $j\ge1$ hidden selections take the
empty subset, the $j$ singletons and the largest increment added
to each of the other $j-1$. These give $2j$ distinct sums without
wraparound. Thus each vertex has at least $w(v)=\max(1,2j)$ phases.

In a uniform random ordering keep each vertex preceding all of
its neighbors. This independent set has expected weight
$$
 \sum_v\frac{w(v)}{1+\deg v}\ \ge\
 \frac{(\sum_v\sqrt{w(v)})^2}{Q}
$$
by Cauchy–Schwarz. Some such set attains the bound. Average its
vertex-phase incidences over the 1024 even phases. Rounding each
square root down to four decimal places before squaring the sum
gives at least
$$
 476231735280795488197907519225571944926>2^{128}
$$
vertices in one phase. Choose one representative per retained
vertex in that phase. Distance at least four gives $d_h\ge4g=2h$.

## A random centre at smaller surplus

For each prime choose the largest $r$ with
$\mu=\binom n{k+r}p^{-r}\ge2^{160}$ and write $t=k+r$.
Then $r\ge1434000$, $t<n/8$ and $\mu<2^{416}$. Indeed the
binomial mode at density $1/16$ has mass at least $1/(n+1)$, giving
$$
 \log_2\binom nk\ge4k+15k\log_2(16/15)-31 .
$$
Use $\log_2(16/15)>95/1024$ and consecutive ratios at least
$14>2^{15/4}$ through the stated increments. For $t\ge n/8$
use $\binom nt\le2^n$ and $p>2^{254}$. Testing $r+1$ now gives
the bound on $\mu$ since the next binomial ratio exceeds one.

Draw the received word uniformly. For the number $Z$ of exact
$t$-hit messages, $\mathbb E Z=\mu(1-1/p)^{n-t}$ by summing over polynomials.
Two distinct exact supports with intersection at least $k$ cannot
coexist. At intersection size $j<k$ the probability of coexistence
is at most $p^{-2r}$, since there are $p^{2k-j}$ polynomial pairs
agreeing on the intersection by interpolation and each prescribes
$2t-j$ received values.

For two independent uniform $t$-subsets let $X$ count antipodal
pairs having exactly one point in the symmetric difference.
Before conditioning independent Bernoulli samples of density
$\rho=t/n$ on their sizes, the $n/2$ tests are independent and
each succeeds with probability $2u(1-u)\ge1/5$, where
$u=2\rho(1-\rho)$ and $1/16\le\rho<1/8$. Thus before conditioning
$$
 \Pr(X\le n/16)\le2^{n/16}\mathbb E2^{-X}
 \le2^{n/16}(9/10)^{n/2}\le2^{-n/128}.
$$
Conditioning costs at most $(n+1)^2$ by the binomial mode bound.
The expected number of distinct ordered exact pairs with
$X\le n/16$ is therefore at most $\mu^2(n+1)^2 2^{-n/128}<1$.
In fact this expectation is below $2^{-160}$. The same coexistence
bound without the mixed-pair restriction gives
$\mathbb E Z^2\le\mu+\mu^2$, so
$\operatorname{Var}Z\le\mu+2\mu^2 n/p$.
Since $\mathbb E Z\ge\mu(1-n/p)>3\mu/4$, the probability that
$Z\le2^{159}$ is at most $16(1/\mu+2n/p)<1/2$ by Chebyshev.
Hence some centre has more than $2^{159}$ exact messages and no
bad pair among them.
Each mixed antipodal pair costs at least one site against any
union of nontrivial cosets or any signed coarse-fibre constant.
This proves both final-row claims.

The [integer probe](../../../scripts/probes/fourth_order_lists/separated_cosets.py)
also enumerates all oriented cuts on quotient orders 8, 16 and 32
to check the signature, phase and distance calculations. The lifting,
sampling and independent-set arguments are written proofs.

~~~sh
python3 -B scripts/probes/fourth_order_lists/separated_cosets.py
~~~
