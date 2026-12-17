# When every small experiment has a witness

## What did the sample forget?

A tempting test for an explanation of a dispersed agreement
pattern is to look at a few messages and ask whether there is a
word and a list realizing all their hits and misses. There is
considerable information in this test. It uses every physical
site and checks the actual polynomial equations. A dual test
uses every message but removes some sites. One might hope that
requiring *all* the tests would force the pattern to come from
one global word, or at least to be nearly realizable.

Here is a quantitative obstruction to both hopes. The pattern
can even look dispersed in every possible partition at once.
The freedom to choose fresh witnesses on different samples is
enough to lose the obstruction. This is why the
[reconstruction approach](list-coupled-directions.md) keeps
all possible words for a fixed collection of selectors in a
single vector space.

## Theorem

Let $n=256h=2^{30}$, $k=32h$, $t=34h$ and
$B=154095187621958656428822154526901524485$. An exact pattern
on rows and sites records a one at a hit and a zero at a miss.
Realizing it requires a common word with distinct polynomials
of degree below $k$, one per row. There exists a binary pattern
on $B$ rows and $n$ sites with $t$ ones per row having all the
following properties.

1. Every restriction to at most **20 rows** is realizable on the
   entire domain.
2. Every restriction to at most **78 percent of the sites** is
   realizable on all $B$ rows.
3. For every partition into 256 blocks of size $h$, fewer than
   160 rows have even $17h$ ones in their best 35 blocks.
4. Every restriction to **113 rows** on the full domain differs
   in more than **400000 entries** from every realizable pattern.

For the first two assertions even scalar polynomials suffice over
any eligible field on any distinct sites. The fourth holds for
all eligible primes at once and all positive widths, on the
normalized smooth domains. Use one ordering of the $n$ roots for
each prime, fixed in advance. Scaling a domain and transporting
its order preserves the code. Arbitrarily permuting the sites
*after* seeing the pattern is allowed in claim 3. Claim 4 is for
the fixed evaluation order. The pattern is a counterexample to
an inference from local tests. It does not give a received word
that breaks a list bound.

## 1. Private hits

Choose the rows independently as uniform $t$-subsets. For an
estimate on $m$ specified rows one can instead use independent
bits of mean $a=t/n=17/128$ and then condition each row on its
sum. Conditioning increases a probability by at most
$(n+1)^m<2^{31m}$, since $t$ is a mode. Write $q=1-a$.

In 20 fixed rows the number of sites belonging only to a specified
one has independent-bit mean $un$ with $u=aq^{19}$. The probability
that the number is at most $2h=n/128$ is bounded by
$$
 \exp\left(-n(u-1/128)^2/(2u)\right)<\exp(-66000)
$$
by the binomial lower-tail inequality. Even after conditioning and
taking a union bound over $20B^{20}$ choices this costs less than
$2^{-8}$. Consequently we can require that on any at most 20 rows,
each contains more than $2h$ private hits. The assertion for
smaller families follows by extending to 20.

To realize such a pattern, process rows successively. The current
row meets the union of its predecessors' hits in fewer than
$t-2h=k$ sites. Interpolate the polynomial through the word values
already fixed at those common hits. At every other site its value
remains variable, by adding a multiple of the vanisher of the
prescribed sites. Avoid unintended hits at sites already assigned,
and avoid every earlier polynomial's value at newly assigned hits.
Also require the polynomial to differ from all its predecessors.
Each forbidden equality is contained in a proper affine hyperplane
in the remaining polynomial space, and their number is at most
$(B+1)n<p$. Thus there is a choice over the prime field. Assign
the new word values. At the end fill unassigned sites avoiding
all the listed values there. This realizes the exact pattern.

## 2. Keeping all the rows

For 21 specified rows let $d_x$ count their memberships at site
$x$. In the independent-bit model
$$
 b=\mathbb E\min(d_x,2)=2-2q^{21}-21a q^{20}.
$$
The variables lie in $[0,2]$. By the bounded-variable tail
inequality the probability of
$$
 \sum_x\min(d_x,2)\le n(1.56+21/128)
$$
is at most $\exp(-n(b-1.56-21/128)^2/2)<\exp(-109000)$.
Condition and take the union bound over at most $B^{21}$ choices,
again costing less than $2^{-8}$.

On any $S$ of size at most $0.78n$, if 21 rows retained at least
$k$ hits each, every one of them would lose at most $2h$ outside
$S$. Thus their truncated sum is at most $2|S|+21\cdot2h$,
contradicting the strict inequality just obtained. We only have to
realize at most 20 rows first. Keep their word on $S$ fixed and
add every remaining row by interpolation on its fewer than $k$
hits. The same hyperplane avoidance ensures all misses and
distinctness. This works even if the samples of sites overlap in
arbitrary ways.

## 3. Even an adaptively chosen partition

For fixed blocks the chance of $17h$ hits in some union of 35
blocks is at most
$$
 \binom{256}{35}\binom{34h}{17h}(35/256)^{17h}
 \le 2^{256}(35/64)^{17h}.
$$
Indeed any specified $17h$ places in a uniform sample without
replacement land in the union with probability at most
$(35/256)^{17h}$. Since $(35/64)^7<2^{-6}$, taking 160
independent rows still leaves probability less than $2^{-10^9}$
after a union bound over $B^{160}$ choices and at most $256^n$
ordered partitions.

## 4. The same witnesses have to work everywhere

Fix 113 rows and one prime. Form the linear functions
$F_i(x)-W(x)$ in their coefficient and word variables. Subtract
the first polynomial from the word and all the polynomials. The
number of variables is now only
$$
 D=112k+n=113t-2h .
$$
There are $N=113n$ tests. An exact pattern is determined by a
basis among the tests that vanish. Their span consists of
vanishing forms, and a test vanishes exactly when its form is in
that span. This argument works also for vector messages, since
the tests now vanish simultaneously on several assignments and
their linear span still vanishes on all of them. In particular
the count does not depend on width.

There are at most $\sum_{j=0}^D\binom Nj$ possible patterns.
Up to $113t$ the ratio of a binomial coefficient to the next
one is at most $a/q<1/2$. Consequently this sum is at most
$2^{1-2h}\binom N{113t}$. The number of arrays with the prescribed
row sizes is at least $\binom N{113t}/(n+1)^{113}$ by the
independent-bit conditioning estimate. Indeed each array with
exactly $113t$ total ones has the same probability and the
probability of the individual row sums being correct is at least
$(n+1)^{-113}$.

Even allowing $e=400000$ changed entries increases the pattern
count by a factor of at most
$$
 \sum_{j=0}^e\binom Nj\le2(3N/e)^e<2^{1+20e}.
$$
Now take a union bound over fewer than $2^{256}$ primes and at
most $B^{113}$ row choices. The probability of any failure in the
fourth assertion is less than
$$
 2^{2+20e-2h+256+(31+128)113}<2^{-8}.
$$
All four failure probabilities sum to less than one, proving the
theorem.

## Scope and verification

The witnesses in the first two assertions can change with the
sample. A proof that retains the same word, the same messages,
or additional relations among their coefficients across samples
can see information that these tests lose. The fourth assertion
bounds symmetric differences of exact patterns. Allowing
unboundedly many extra hits would be another problem.

Run `python3 scripts/probes/probe_list_local_witnesses.py` for the
[integer and rational estimates](../../../scripts/probes/probe_list_local_witnesses.py).
The random construction, interpolation and span count are written
proofs. There is no Lean verification of this theorem.
