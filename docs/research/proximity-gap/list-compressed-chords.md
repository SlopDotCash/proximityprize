# Sample the compressed product before choosing its signs

## What does a second query actually tell us?

A locator $L_I(Y)=\prod_{x\in I}(Y-x)$ is observed at several
specified points, and the product of its roots is prescribed.
The [single-query proof](list-uniform-anchor.md) lifts one value
to a product of chords in a cyclotomic field. Doing this separately
for four values would give four bounds on **the same number**.
Taking their minimum would waste most of the information.

Instead use just one query for the lift. Chords forget the
orientation of a point around the circle. The other queries
act precisely on these forgotten choices. If two orientations
give the same answers, they agree at **reflected queries too**.
This turns the other observations into a distance bound in a
binary code. It still works if some of the new observations are
reflections of each other. Count each distinct site just once.

There is a second change. Sample only after collapsing a product
to a canonical representation. This creates unequal weights.
A representation with many expansions must be counted many times,
but two identical copies cannot enter a nonzero determinant.
The resolution is to split the multiplicities into layers. In
each layer we can apply the norm bound simultaneously to every
pair, then average over the layers with the original weights.

Two questions from [the December comparison](list-local-heights.md)
guided this choice. Can the same object use different estimates
[at different places](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L3412-L3428)?
How can a calculation at infinity exploit
[dependence among several observations](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L3023-L3040)?
Here one determinant works at the chosen split prime, at 2 and
in the complex embeddings. Its nonvanishing is the reason to
compress before sampling. No result from the preprints is assumed. The distinction from the earlier
[tree calculation](list-bls-chords.md) is that we sample the
multiplicities in the tree itself and recover the cost of all
their expansions afterwards. This is a comparison with the
previous calculations here. I have no basis for a priority claim.

## 1. The simultaneous locator bound

Let $p\ge p_{\rm BLS}$ be prime with $256\mid p-1$ and take distinct
queries $D\subseteq\mu_{256}$, $D\ne\varnothing$. Count $N$-sets
$I$ of labels with fixed product and fixed **nonzero** evaluations
$L_I(z)$ for every $z\in D$. Choose any $a\in D$ and put
$$
       s=|D\cup (a^2/D)|,\qquad a^2/D=\{a^2/z:z\in D\}.
$$
Write $U(N,s)$ for the bound calculated below. Here are integer
upper bounds rounded up to three significant digits.

| $N$ | Queries | $s$ using only the queries | Bound | Bound if $s=2\lvert D\rvert-1$ |
|---:|---:|---:|---:|---:|
| 33 | 1 | 1 | $7.22\cdot10^{25}$ | same |
| 32 | 1 | 1 | $1.05\cdot10^{25}$ | same |
| 29 | 2 | 2 | $3.16\cdot10^{22}$ | $4.20\cdot10^{21}$ |
| 28 | 3 | 3 | $6.29\cdot10^{20}$ | $6.95\cdot10^{19}$ |
| 27 | 4 | 4 | $5.11\cdot10^{19}$ | $2.20\cdot10^{18}$ |
| 26 | 5 | 5 | $1.72\cdot10^{18}$ | $6.19\cdot10^{17}$ |

The [exact computation](../../../scripts/probes/probe_list_compressed_chords.py)
works with unrounded integers. The [application](list-plurality.md)
uses the intermediate $s$ as well. Rotate labels and queries by
$a^{-1}$, multiplying the given product and values by $a^{-N}$.
From now on $1\in D$ and reflection means inversion.

## 2. The sign code

Choose a generator of the field roots. For each label of exponent
$i\ne0$ modulo 256, keep its folded index $\min(i,256-i)$.
Fix an **ordered** list of these unsigned indices. An index
other than 128 can occur at most twice, and two occurrences
use opposite orientations. Index 128 occurs at most once.
With $b$ doubles and $e$ copies of 128 there are $m=N-2b-e$
singletons. Consider the set of possible binary words on these
singletons.

For two different words let $A=I\setminus J$, $B=J\setminus I$.
Then $B=A^{-1}$, and $k=|A|$ is the Hamming distance. The
polynomials $L_A,L_B$ have the same constant term by the product
condition, and the same values on $D$ by cancellation. Since
$$
    L_A(z^{-1})=(-z^{-1})^k\left(\prod A\right)L_B(z)
$$
and the same identity holds with $A,B$ exchanged, they also
agree on $D^{-1}$. Their nonzero difference has degree at most
$k-1$ and at least $1+s$ distinct roots. Thus $k\ge s+2$.

For distance $\delta=s+2$ take the bound 1 if $m<\delta$.
Otherwise puncture one bit if $\delta$ is even, leaving
$m'=m-[2\mid\delta]$ bits. Puncturing is injective and the
balls of radius $\lfloor(\delta-1)/2\rfloor$ are disjoint.
Use
$$
       \left\lfloor\frac{2^{m'}}
       {\sum_{i=0}^{\lfloor(\delta-1)/2\rfloor}\binom{m'}i}\right\rfloor .
$$

There is another useful bound for $m\ge4$. Reversing a singleton of
index $i$ from positive to negative changes the first locator value
by the root of exponent $128-i$. Thus the signs solve a single
subset-sum equation modulo 256, with distinct weights $w_i\in[1,127]$.
For a uniform frequency $u$ modulo 256 put
$q=\sum_i\cos(2\pi u w_i/256)$. Orthogonality gives
$\mathbb E q=0$ and $\mathbb E q^2=m/2$, as no two weights are negatives.
Fourier inversion, the triangle inequality and AM–GM on the squared
cosines bound the fraction of valid signs by
$$
 \mathbb E\prod_i|\cos(\pi u w_i/256)|\le
 \mathbb E G(q),\qquad G(q)=\left(\frac{m+q}{2m}\right)^{m/2}.
$$
Taylor's formula with integral remainder bounds $G(q)$ on $[-m,m]$
by $G(0)+G'(0)q+q^2/m^2$. Indeed $G''$ is nondecreasing, so the
remainder divided by $q^2$ is greatest at $m$, where it is at
most $1/m^2$. This gives at most
$\lfloor 2^m/(2m)\rfloor+2^{\lceil m/2\rceil}$ words.

Use the smaller bound, multiply by $2^b$ to allow the two possible
orders within each repeated pair, then take the maximum over
$b,e$. Call this number $A(N,s)$. For example $A(27,4)=190650$.

## 3. A unique description of the absolute value

Lift the chosen generator to $\zeta=\exp(2\pi i/256)$ and set
$[i]=|1-\zeta^i|$. The rules are
$$
       [i][128-i]=[2i]\quad(1\le i<64),\qquad [64]^2=[128].
$$
Compress from the odd indices upwards, merging as many sibling
pairs as possible. At the end at most one sibling in each pair
has positive multiplicity, and the multiplicity of 64 is at most
one. The depth $d$ of a node is the exponent of 2 in its index.

This result depends only on the absolute value. The 64 odd
chords are multiplicatively independent, by the
[finite certificate modulo 15361](list-uniform-anchor.md#4-counting-the-exact-coincidences)
repeated in the computation. Expanding to odd indices therefore
gives unique leaf multiplicities. From these, the minimum of the
two sibling counts passes to their parent and the difference
stays at the larger sibling. Iteration and the last division
by two recover precisely the compressed description. This works
also when an ancestor and a descendant coexist.

Let $n_i$ be the compressed multiplicities and set $f_0=X$,
$f_{d+1}=X+f_d^2$. Starting from an occurrence at depth $d$,
keep it or expand both children, ordered by index, treating
the two copies of 64 as two slots. The resulting formal expansions
by number of terminals are counted by $f_d$. Put
$$
       W(n)=\prod_i f_{d(i)}^{n_i}/n_i!.
$$
The number of actual sets in this description is at most
$A(N,s)[X^N]W(n)$. Indeed for any actual set reverse one compression
history into trees with signed terminals. At each index the
$n_i!$ permutations of the root occurrences are distinguishable
because their nonempty sets of signed terminal labels are disjoint.
All permutations recover the same set. Different sets cannot share
an ordered signed expansion. The sign bound applies separately to
each ordered unsigned expansion, including ones which cannot occur.

## 4. The determinant on distinct descriptions

From each realized description choose one representative
$F_I=\prod_{x\in I}(1-\widetilde x)$, using root-of-unity lifts.
Fix the multiplicities at 64 and 128, and the total number $t$
of other occurrences. For each remaining node $i$ write
$$
 x_i(u)=\log|1-\zeta^{ui}|,\qquad
 \mu_i=\mathbb E_u x_i(u)=2^{d(i)}\log(2)/128,\qquad
 v_i=(x_i,\mu_i-0.0152).
$$
Here $u$ is uniform among odd residues modulo 256. Use the norm
$$
 \|(x,y)\|_*^2=\frac{\mathbb E_u x(u)^2}{0.956}+\frac{y^2}{0.044}.
$$
All six possible orders satisfy $\|v_i\|_*^2<3(0.518)^2$.
The rational computation uses the half-angle recursion for the
cosines and the logarithm enclosures of the
[uniform estimate](list-uniform-anchor.md). In order of decreasing
root order from 256 to 8 the upper bounds in millionths are
803603, 758672, 688518, 595640, 536887 and 802541.

Let $V_i$ now denote the **sum** of these vectors over nonfrozen
occurrences in description number $i$. For any $m\ge1$ distinct
descriptions in this class and any common vector $b$,
$$
      2.76(m-1)\le\log m+
                 \sqrt{\frac m3\sum_{i=1}^m\|V_i-b\|_*^2}.       \tag{1}
$$

Here is a proof. The determinant $\prod_{i<j}(F_i-F_j)$ is nonzero
by §3. The [split-prime norm argument](list-uniform-anchor.md#1-the-norm-forces-separation)
applies to every pair. The lifted product of the roots is fixed
since reduction is injective on the roots. Thus
$\overline{F_i}/F_i=(-1)^N/(\prod\widetilde x)$ is common.
Their residues agree at the chosen prime and its distinct
conjugate, contributing $\log(p)/64>2.76$ per pair to the log
norm divided by 128. At 2 a pair also contributes at least the
smaller of the two means of the log magnitudes. The merges
preserve the means and the entire log vector, since odd powering
preserves the chord identities.

In each embedding sort the log magnitudes as $X_1\le\cdots\le X_m$.
Divide column $j$ of the Vandermonde matrix, starting at $j=0$,
by $\exp(X_1+\cdots+X_j)$. In row $i$ the largest magnitude occurs
at $j=i-1$, as follows by taking successive ratios. The product
of those maxima is one. Hadamard's inequality, after restoring
the column scales, bounds the log determinant by
$$
               (m/2)\log m+\sum_i(i-1)X_i .
$$
Subtract the contribution at 2, namely $\sum_i(m-i)\mu_{(i)}$
with the means sorted separately in increasing order. The average
of the sum of $X_i$ equals the sum of the means, so both sorted
sums now have coefficients $i-(m+1)/2$. They sum to zero and
their squared norm is $m(m^2-1)/12$. This permits subtraction of
all common terms, including the frozen nodes, the shift in $v_i$
and the arbitrary center $b$. Apply weighted Cauchy–Schwarz to
the two sums with weights $0.956,0.044$, then multiply by $2/m$.
This gives (1).

## 5. Sampling and the weight of a layer

Sample $r<t$ of the $t$ nonfrozen occurrences uniformly without
replacement. This is sampling from distinguishable copies, even
when the recorded core $c$ has repeated nodes. Let $V_c$ be
the sum over the sample. For $0<r<t$ set
$$
 K=\frac{t-r}{r(t-1)},\qquad
 \beta=\frac1{1+\sqrt K},\qquad b_c=\beta\frac tr V_c,\qquad
 H(t,r)=\frac{t}{1+\sqrt{r(t-1)/(t-r)}} .
$$
For $r=0$ take $b_c=0,H=t$. Conditional on any description,
$$
 \mathbb E_c\|V-b_c\|_*^2 \le 3(0.518 H)^2.                     \tag{2}
$$
Indeed each occurrence has inclusion probability $r/t$, and
each distinct pair has joint probability $r(r-1)/(t(t-1))$.
Writing $v_\ell$ for the occurrence vectors, expansion gives
$$
 (1-\beta)^2\|V\|_*^2+
 \beta^2K\left(t\sum_\ell\|v_\ell\|_*^2-\|V\|_*^2\right).
$$
The coefficient of $\|V\|_*^2$ cancels exactly. For $r=0$ use
the triangle inequality.

Keep the frozen description $f$ fixed, writing $n$ for the rest.
Give each realized $n$ weight $w_n=[X^N]W(f)W(n)$, and incidence
with a core $c$ weight
$$
       q_{nc}=w_n\prod_i\binom{n_i}{c_i}
             =[X^N]W(f)W(c)W(n-c).                              \tag{3}
$$
Summing over $c$ gives $\binom tr w_n$. Now for each $c$ use
groups of distinct descriptions $\{n:q_{nc}\ge u\}$ at heights
$0<u\le\max_n q_{nc}$. Use the widths of the intervals between
successive distinct heights as group weights. Equivalently clear
all rational denominators and repeat groups. Each incidence
now has exactly its weight in (3), and every group qualifies
for (1).

Let $G$ be the sum of group weights and $T$ the weighted sum of
group sizes. For $G>0$ put $M=T/G$. The weighted sum of the
squared errors inside all groups is at most $3(0.518 H)^2T$
by (2), since the occurrence sampling law is preserved.
Sum (1) using these weights and apply concavity of the logarithm
and Cauchy–Schwarz. Division by $G$ gives
$$
        2.76(M-1)\le\log M+0.518 H M .
$$
The tangent to the logarithm at $2^j$ proves $M\le g(t,r)$ with
$$
 g(t,r)=\min_j\frac{1.76+0.693148j}{2.76-0.518 H(t,r)-2^{-j}}.       \tag{4}
$$
Use only positive denominators and $0\le j<20$. A sample size
with no such denominator can be skipped. When $r=t$ use $g=1$
by uniqueness, including $t=0$. Empty families cost zero.

## 6. A finite coefficient calculation

Let $C_r$ be the sum of $W(c)$ over admissible nonfrozen
cores of size $r$. Let $R_k$ bound coefficientwise every $W(n')$
for an admissible nonfrozen remainder of length $k$. There are
$32,16,8,4,2,1$ sibling pairs respectively at depths 0 through 5.
Each sibling pair can use at most one side. Thus
$$
 C_r=[Y^r]\prod_{d=0}^5(2\exp(Yf_d)-1)^{32/2^d}.
$$
For $R_k$ begin with $R_0=1$ and the others zero. For each sibling
pair update index $k$ with the coefficientwise maximum of
$R_{k-j} f_d^j/j!$ for $0\le j\le k$, using the previous table.
Nonnegative coefficients prove the bound inductively. No choice
of sibling side changes the expansion polynomial. Summing
over frozen nodes uses $E=(1+f_6)\exp(f_7)$.

Indeed $G=\sum_c\max_n q_{nc}$ is bounded by
$[X^N]W(f)C_r R_{t-r}$ by (3), and $T=\binom tr\sum_n w_n$.
Sum over $f$ and then over $t$. We have proved
$$
 U(N,s)=\left\lfloor A(N,s)\sum_{t=0}^N
    \min_r\frac{g(t,r)}{\binom tr}[X^N]E C_r R_{t-r}\right\rfloor
$$
is an upper bound when using (4) with $H$ rounded upwards as
in the verifier. Restricting to $r\le18$ and $t-r\le19$ leaves
a feasible choice for every $t\le33$. All series can be truncated
at degree 33 without affecting the output.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListCompressedChords.lean)
verifies the reciprocal product, reflected distance implication,
factorial splitting, shrinkage identity and Cauchy step on the
replicated groups. The determinant inequality, passage to the
tree, sampling law, Fourier bound and final count are written
arguments. This calculation needs prescribed predictions. It
does not count arbitrary agreement sets on an arbitrary word.
