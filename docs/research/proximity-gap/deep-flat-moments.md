# Two simultaneous replies from higher moments of sampled folds

At the BLS scalar prime $q$, **two field elements per input row**
suffice in one batch at all four [pinned list radii](pinned-list-floors.md).
The short version draws eight uniform base-field elements and 36 bits,
then the folding coefficients. With eleven field draws the overall
bound is at most $2^{-173}$.

The argument also reaches larger error counts in this **modified
sampled experiment**. The table gives sufficient closed radii on
every injective grid of $n=2^{30}$ sites, at every positive finite
width. Each row of the last two columns has final error at most
$2^{-131}$ outside a seed set of probability at most $2^{-129}$.
The larger radii cost longer challenges. These are written bounds
with exact arithmetic and a Lean proof of the affine-space estimate.

| Rate | Pinned list radius | One output, 63 field draws | Two outputs, 127 field draws |
|---|---:|---:|---:|
| $1/2$ | 347,262,783 | 341,354,485 | 362,694,021 |
| $1/4$ | 594,075,856 | 584,679,888 | 616,084,091 |
| $1/8$ | 756,446,318 | 746,577,055 | 778,846,645 |
| $1/16$ | 862,745,373 | 853,590,122 | 882,157,775 |

These counts require enforcing fresh linear checks on messages.
Removing the checks discards the probability estimate. Neither the
ordinary MCA threshold nor a prize list threshold changes.

## What replaces the triple count

[BEEP, Lemmas 3.7–3.10](https://opencryptology.org/2026/2930.pdf#page=15)
use noncollinear triples. The [earlier three-output result](deep-linear-checks.md)
used a bound on one nonzero difference. The minimax obstruction from
[Wang and Xiang, Proposition B.3](https://opencryptology.org/2026/2019.pdf#page=50)
still applies to that estimate. Here four affinely independent
witnesses produce **two independent differences**, and a larger
tuple can produce many more. It is possible to charge these jointly.

Use $k=nR$, $d=k-1$, $A=n-e\ge k$. Fix the received words before
sampling. Draw a linear map $\Phi$ from the $k$ coefficients into
$\mathbb F_q^b$, request the replies on all input rows, then draw the
folding challenge. Conditional on the seed the replies may be arbitrary.
In a scalar line with inputs $u,v$ and replies $u',v'$ a candidate
$(a,f)$ satisfies
$$
 f(x)=u(x)+a v(x)\ \ (x\in S),\qquad
 \Phi f=u'+a v',\qquad |S|\ge A,\quad \deg f<k .
$$
It is bad on $S$ if there are no $F,G$ of degree below $k$ with
$f=F+aG$, matching the two input words on $S$ and the two individual
replies. Select one bad witness per bad label, using its own support.
One can enlarge $S$ to all hits since this preserves badness.

### Counting inside a flat

Every affine subspace of dimension at most $j\ge1$ contains at most
$$
 D_j=n\left(\frac{n-d}{A-d}\right)^{j-1}
$$
selected points. Intersect the flat with the affine reply equations
first. For each site use the linear form $E_x(a,f)=f(x)-a v(x)$.
Every witness is isolated within the flat by its own hit equations.
Indeed a direction $(0,g)$ in their common kernel has $g=0$ by
the root bound. Any other direction can be normalized to $(1,G)$.
It preserves the replies, so $G$ and $F=f-aG$ explain the witness.

In dimension zero there is at most one point. On a line each point
needs at least one nonconstant site equation, and a site selects at
most one point. In dimension at least two, some nonzero direction
has label coordinate zero. Consequently at most $c\le d$ of the site
forms can be constant on that flat. Each point hits at least $A-c$
of the other $n-c$ equations, each of which cuts the dimension by one.
Incidence counting and $(n-c)/(A-c)\le(n-d)/(A-d)$ give the induction.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DeepFlat.lean)
checks the direction, inactivity and incidence arguments with abstract
linear forms. In `flat_bound` the index is the dimension bound minus one.

### The moment

Let $L$ bound every original scalar list at these parameters. Suppose
every fixed $j$-dimensional subspace of messages is killed by $\Phi$
with probability at most $p_j$. For an ordered tuple of $m=j+2$
affinely independent points with distinct labels, subtract the line
through the first two from the other $j$ messages at their labels.
The resulting $j$ vectors are linearly independent. Otherwise the
corresponding affine dependence, after reinserting the baseline line,
would contradict the choice of points. If all are consistent with
one pair of replies, the map kills their span.

Count every such tuple from the unfiltered lists with this kernel
property, before conditioning on any replies. Divide the count by
$q^m$ and denote it by $T$. Then $\mathbb E T\le L^m p_j$. If $B$
labels are bad for any replies, the number of affinely independent
ordered tuples among the selected witnesses is at least
$(B-D_j)_+^m$. At each step the preceding span has dimension at most
$j$ and excludes at most $D_j$ choices. Thus $B/q\le D_j/q+T^{1/m}$
**simultaneously for every reply**.

Use the [two projections](deep-batch-directions.md#what-has-to-survive-a-projection)
for any positive number of independent uniform input coefficients
with optional constant input, and any interleaving width. For each
line the unfiltered lists are fixed before the seed. Average $T$ over
lines and apply concavity of the $m$-th root. The projection loss is
$H=(q/(q-1))^2$. The overall error is at most
$$
 H\left(\frac{D_j}{q}+ L p_j^{1/m}\right).
$$
By Markov on the mean of $T$, outside seed probability $\eta$,
the error over the final coefficients, for **every** reply, is at most
$$
 H\left(\frac{D_j}{q}+L(p_j/\eta)^{1/m}\right).             \tag{1}
$$
The overall formula also follows by averaging directly. The projection
can choose a different failing support on each transcript.

## One explicit family of maps

Use $K=\mathbb F_q[T]/(P)$ with $\deg P=s$. Pick $z$ uniformly in a
fixed set of $M$ extension elements. Independently choose
$\ell(y)=y_0+\sum_{i=1}^{s-1}r_i y_i$ in power-basis coordinates with
uniform $r_i$. Return the first $b=1$ or $2$ entries of
$$
 \big(\ell(f(z)),\ell(Tf(z))\big).
$$
For a fixed independent family $f_1,\ldots,f_j$, let $r$ denote the
dimension of the span of $T^a f_i(z)$ for $0\le a<b$. Conditional on
$z$, the probability all tests vanish is at most $q^{-r}$. It is zero
if the span contains 1. Otherwise restricting a uniform form with
$\ell(1)=1$ imposes exactly $r$ independent equations.

There are $q^{bj-r}$ relations on the displayed $bj$ vectors.
For every nonzero choice of coefficients $c_{ia}\in\mathbb F_q$,
the polynomial $\sum_{i,a} c_{ia}T^a f_i(X)$ in $K[X]$ is nonzero.
Indeed $1,T$ are independent and the $f_i$ are independent over the
base field. Its degree is at most $k-1$. Summing the root counts for
all relations, including the zero one, gives
$$
 p_j\le\mathbb E_z q^{-r}
 \le q^{-bj}+(1-q^{-bj})(k-1)/M
 \le q^{-bj}+(k-1)/M.                                      \tag{2}
$$
This charges simultaneous rank losses without assuming independent
outputs. Ordinary point evaluations alone lack this property. For
example, $X$ and $X^2$ vanish together at zero with probability $1/q$
per uniform point.

For $s=5$ take $P=T^5-T-2$. The probe checks $T^{q^5}=T$ and
$T^q\ne T$ modulo $P$. The first condition forces distinct factors
of degree one or five. The second forces a factor of degree five.
For $s=6,12$ use $P=T^s-7$ and for $s=8,22,32,44,64,88$ use
$P=T^s-5$. The probe checks $s\mid q-1$ and that $c^{(q-1)/s}$ has
order $s$ for the indicated constant $c$. Frobenius multiplies a
root by this scalar, so the orbit length is exactly $s$.

### Shorter challenges at the pinned radii

Take $j=b=2$, $s=5$, draw four independent uniform field coordinates
of $z$ and restrict the fifth to the first $2^a$ integers. With four
more field draws for the form, $M=q^4 2^a$. The first numeric column
is the **least** $a$ meeting the overall $2^{-128}$ bound via (2).
The last two columns concern the number of possible uniform seeds
for this rank-two estimate, expressed as rounded-up bits.

| Rate | Extra bits $a$ | Necessary bits | Sufficient with a fixed table |
|---|---:|---:|---:|
| $1/2$ | 34 | 1,048 | 1,069 |
| $1/4$ | 34 | 1,047 | 1,070 |
| $1/8$ | 36 | 1,046 | 1,075 |
| $1/16$ | 33 | 1,045 | 1,069 |

Put $p_*=[(2^{-128}/H-D_2/q)/L]^4$ and $\sigma=q^4p_*-1$.
Any $\lfloor(k-2)/2\rfloor$ linear two-output maps have a common
kernel of dimension at least two. A smaller family misses that space
with certainty. Thus at least $\lfloor(k-2)/2\rfloor/p_*$ seeds are
necessary. For the existence bound take a table of
$\lceil3q^4(2k\cdot255+1)/\sigma^2\rceil$ independent uniform two-row
matrices. A fixed two-space is annihilated with probability $q^{-4}$.
The multiplicative Chernoff upper tail for $0<\sigma<1$ is at most
$\exp(-M'\sigma^2/(3q^4))$ for $M'$ table entries. A union bound over
at most $q^{2k}$ spaces is strictly below one. This proves existence
only. The table is impractical and is not required by the explicit
maps.

With full $z$, the $(s,j)=(6,3)$ family uses eleven draws and gives
at least 173 overall bits or 147 final bits at $\eta=2^{-129}$.
The $(8,4)$ family uses fifteen draws and gives at least 208 overall
bits or 178 final bits at $\eta=2^{-179}$. These numbers exclude the
folding randomness. Exact uniform field sampling can need rejection.

**One-output limitation at these same list caps.** Any single-output
linear test kills some $j$-space with probability at least
$\prod_{i=0}^{j-1}(q^{k-1}-q^i)/(q^k-q^i)\ge1/(2q^j)$ for $j<k-1$.
Average over independent ordered frames. After extracting $q^{-j}$,
the numerator factors lose at most $\sum_i q^{i+1-k}<1/2$ at BLS.
For every $j$ with $D_j/q<2^{-128}$ the probe checks $j<k-1$ and
$(2^{128}L)^{j+2}>2q^j$. Thus this one-output bound cannot certify
the pinned radii. The one-output column above uses smaller list caps.

## Powers of one challenge

Use $t+1$ inputs with weights $1,a,\ldots,a^t$, $1\le t<q$.
Embed a witness as $(a,\ldots,a^t,f)$. The same flat argument works
with $tD_j$ in dimension $t+j-1$. Indeed, in dimension above $t$
there is a nonzero pure message direction. In dimension at most $t$,
a proper projection to the $t$ scalar coordinates contains at most
$t$ labels by the polynomial root bound. If the projection is full,
the flat is the graph $f=\sum_{i=0}^t a^i F_i$ restricted to these
labels. Because the flat obeys the reply equations, each $F_i$ has
the correct reply. A bad point must hit some site outside the common
agreement of the $F_i$ with the corresponding inputs. Each such site
can serve at most $t$ labels. This gives the base bound $tn$.

Take $m=j+t+1$ and interpolate through the first $t+1$ distinct labels
using the Vandermonde matrix. Subtracting this graph gives $j$ independent
message vectors killed by the map. Use (1) with $tD_j$ and this $m$.
For interleaving only the row projection is needed, so the same $H$
is conservative. The following two-output profiles all pass at the
pinned radii with $\eta=2^{-129}$ and final error at most $2^{-129}$.
For the very same $s,j$, adding one more input fails this estimate.

| Inputs | Moment rank $j$ | Extension degree $s$ | Uniform field draws |
|---:|---:|---:|---:|
| 4 | 5 | 12 | 23 |
| 8 | 9 | 22 | 43 |
| 16 | 17 | 44 | 87 |
| 32 | 33 | 88 | 175 |

This addresses the power-coefficient issue of the earlier
[ReedWeave comparison](deep-batch-directions.md#what-other-protocols-can-use)
for a modified single fold. The proof preserves the entire response
polynomial and the selected codeword, as required for the consistency
step in [ListFold, Definition 9](https://opencryptology.org/2026/3188.pdf#page=12).
Applying the result in a protocol would require enforcing precisely
these linear checks. Point openings alone do not implement them.
Changing lengths, batching other claims, extraction and zero knowledge
remain separate questions.

For many rounds, one may add the overall bounds if each current input
is fixed before an independent current seed and the conditional proof
applies after every prior transcript. For example $2^{45}$ rounds at
$2^{-173}$ each have combined error at most $2^{-128}$ for these
consistency events. A shared seed also permits a union bound for a
fixed collection of instances chosen before it. Adaptive reuse loses
the fixed-polynomial premise, as in the [reuse counterexample](deep-batch-directions.md#why-new-samples-must-be-fresh).

## Larger radii and the source of their list caps

The two right-hand columns of the first table use $j=32$, full $z$,
and $s=32b$. This permits much larger list caps for $b=2$ than the
ordinary list budget. Here are the interpolation parameters and strict
power-of-two upper bounds on the caps. The last columns give whole
bits for the overall bound and for the final coefficients on good
seeds at $\eta=2^{-129}$.

| Outputs | Rate | Order $r$ | Multiplicity $m_0$ | Weight $W$ | Jet cap $v$ | $L<2^c$, $c$ | Overall | Final |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1/2 | 2 | 1,000 | 442 | 1,362 | 103 | 136 | 132 |
| 1 | 1/4 | 2 | 1,000 | 629 | 1,821 | 104 | 135 | 132 |
| 1 | 1/8 | 2 | 1,000 | 767 | 2,437 | 104 | 135 | 131 |
| 1 | 1/16 | 2 | 1,000 | 901 | 3,280 | 105 | 134 | 131 |
| 2 | 1/2 | 8 | 480 | 601 | 624 | 343 | 136 | 132 |
| 2 | 1/4 | 8 | 480 | 779 | 815 | 343 | 136 | 133 |
| 2 | 1/8 | 8 | 480 | 929 | 1,054 | 342 | 137 | 133 |
| 2 | 1/16 | 8 | 480 | 1,068 | 1,370 | 341 | 131 | 131 |

Use the [Taylor block bound](third-order-list-bounds.md#the-origin-rank)
at order $r$. Let $C(t,l)$ count $r$-tuples of nonnegative exponents
with sum at most $t$ and weight $\sum_i i b_i<l$ for indices $1$ to $r$.
Use all monomials $X^x Y_0^{b_0}\cdots Y_r^{b_r}$ of total jet degree
$t\le v$, derivative weight at most $W$, and $x+dt<m_0 A$.
The explicit cap is imposed even if higher degrees fit. Translation
in $X,Y_0$ preserves these restrictions. There are
$\sum_{t=0}^v C(t,W+1)(m_0 A-dt)$ columns. All widths are positive.

For completeness at a translated received point use the Taylor
identity $Y_0=\sum_{i=1}^r(-1)^{i+1}X^iY_i+X E$ for the Hasse jets.
On a hit the remainder $E$ has order at least $r$, by expanding the
polynomial back to zero. Kill terms of order $\tau+r\epsilon<m_0$
where $\tau,\epsilon$ are exponents of $X,E$. Group by $t$ and
$y=\sum_i i b_i-x$. An output with derivative exponents $c_i$
has $\epsilon+\sum_i c_i=t$ and
$\tau+r\epsilon=t-y+\sum_i(i-1)c_i+r\epsilon$.
For each block, count the input columns via $b_1,\ldots,b_r$ and the
output rows via $c_2,\ldots,c_r,\epsilon$. The local rank is at most
$$
 \sum_{t=0}^v\sum_{y=t-m_0+1}^W
 \min\{ C(t,W+1)-C(t,y),\ C(t,y+m_0-t)-C(t,y-t)\}.
$$
The row interval requires $\tau+r\epsilon\ge0$ and may include
additional impossible rows with $\tau<0$. This only increases the upper
bound. The probe checks the column surplus over $n$ times this bound and
its failure at one fewer hit for these fixed profiles. A nonzero
interpolant thus vanishes on each candidate by counting $m_0 A$ zeros
with multiplicity against degree below $m_0 A$.

The [actual separant-stage bound](../../../ArkLib/Data/CodingTheory/ReedSolomon/ListDecodability/DirectJetList.lean)
for this equation and its common-order estimate give the integer cap
$$
 L=\left\lceil\left(\prod_{i=1}^r\frac{n-k+i}{A-k+i}\right)
 \sum_{l=1}^v l(1+2k(l-1))^r\right\rceil .
$$
The [incidence product](../../../ArkLib/ToMathlib/Combinatorics/Enumerative/IncidenceProduct.lean)
uses $r<k\le A\le n$ and the characteristic exceeds $\max(k,r,v)$.
The order-eight cap can exceed $q$. It is only an input to the
sampled estimate. There is no list-budget claim at those radii.

## Replay

Run the [Python verifier](../../../scripts/probes/probe_deep_flat_moments.py)
and the [Lean geometry](../../../ArkLib/Research/ProximityGap/Frontier/DeepFlat.lean)
and [finite moment](../../../ArkLib/Research/ProximityGap/Frontier/DeepFlatMoment.lean)
proofs from the repository root.

~~~sh
python3 -B scripts/probes/probe_deep_flat_moments.py --recount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepFlat.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepFlatMoment.lean
~~~

The verifier imports the pinned integers. The recount rebuilds the
eight larger profile sums using only integer recurrences. Without that
flag it uses their stored totals. It also checks the extension moduli,
linearity on short BLS messages and all 31 two-dimensional subspaces
of the three-coefficient message space over $\mathbb F_5$ against a
small quartic hash family. The reference does not process a billion
coefficients or benchmark a prover. Lean checks the flat estimate for linear labels,
the tuple count from a lower bound on prefix extensions and an upper
bound per fixed tuple, and the tail inequality. It also checks the
finite double count in (2) under the linear mask incidence and root
bounds. The field construction, interpolation, powers and application
of the hypotheses to the full protocol remain written.
