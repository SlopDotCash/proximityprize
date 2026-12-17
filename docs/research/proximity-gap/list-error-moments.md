# How little of a local decoding determines the global list?

## The issue with extra agreements

A large list is an assertion about a single word. If we restrict
that word to enough small sets, we can decode each restriction
uniquely and try to join the answers. One difficulty is already
visible with a single polynomial. An extra hit creates a great
many further samples in which the same answer occurs. Counting
local answers as different messages can therefore be very costly.

What happens if we deliberately throw away the names of the local
messages, the symbols they predict and even the sets on which we
decoded? Keep just a tally of their *error sets*, still using the
original names of the error sites. With the right weights, an
extra hit changes one positive coefficient in a sum of point masses.
The number of messages is the size of its support. This makes it
possible to test the budget without dividing by an unknown number
of ways to choose hits.

At all four proposed thresholds, **128 extra sites per sample
suffice to distinguish every safe word from every unsafe word**.
Even the multiplicities in the tally can be dropped if we use
larger samples. Neither statement requires whole fibres, special
poles, scalar messages or regularity of the pattern of hits.
Both use all samples of the indicated size. The number of samples
is enormous. These are exact reductions for individual words.
The [unrestricted endpoints](grand-list-experiments.md) require
a bound uniform in the word.

## 1. The observation

Take $n$ distinct evaluation sites $G$, an arbitrary received word
$w$, and polynomials of degree below $k$ at any positive width.
A hit requires equality in every coordinate. Put
$$
   d=t-k>0,\qquad e=n-t,\qquad 1\le r\le\min(d,e).
$$
The list consists of all messages with at least $t$ hits.
On each $(t+r)$-set $J$ record a blank if no polynomial message
has at least $t$ hits there. Otherwise record its error set
$R\subset J$. This is unambiguous. Two qualifying messages would
share at least $t-r\ge k$ hits and thus be identical.

There is a linear way to obtain this observation from the word.
Find a nonzero common $Q$ of smallest degree $j\le r$ with
$$
       Q(x)w(x)=A(x)\quad(x\in J),\qquad \deg A<k+j
$$
coordinatewise. In the absence of a solution return a blank.
If a qualifying message $f$ exists, its monic error locator
$L_R(X)=\prod_{x\in R}(X-x)$ is a solution. Every minimal
solution satisfies $Q f=A$, by at least $t\ge k+j$ roots.
Consequently $L_R$ divides $Q$, giving equality up to scale.
Conversely a solution with $Q$ split into $j$ distinct factors
from $J$ gives the required message by division, since $A$
vanishes on the same sites. The constant polynomial is allowed.
Other minimal solutions give a blank.

Write $H(R)$ for the number of occurrences, **including** $H(\varnothing)$
for perfect local decodings. The blank symbol is separate.
At this point the window $J$ has been forgotten.

## 2. Converting the tally into moments

Write $E_f$ for the full error set and $h_f=n-|E_f|$.
Distinct list members have distinct error sets by interpolation.
For every $U\subseteq G$ with $|U|\le r$ one has
$$
 \boxed{
 \frac{\displaystyle\sum_{R\supseteq U}
   H(R)\binom{t+r-|R|}{t}}
      {\displaystyle\binom{n-t-|U|}{r-|U|}}
     = \sum_{f:E_f\supseteq U}\binom{h_f}{t} =: M(U).}       \tag{1}
$$

Indeed mark any $t$ hits of the locally decoded message, and
require every site in $U$ to be a local error. This counts the
numerator. In the other order, choose $f$ missing $U$ and mark
any $t$ of its hits. Include these marks and $U$ in the window.
All choices of the remaining $r-|U|$ sites are valid, even if
some are additional hits. Each such window must decode to $f$.
This proves (1), including the case $U=\varnothing$.

The moments are integers computed in characteristic zero. Reducing
the counts modulo the alphabet characteristic would discard the
positivity needed below.

## 3. A budget theorem with no bound on the competing list

Suppose $B<2^r$. The list has at most $B$ elements if and only
if there is a nonnegative integer function $z$ supported on at
most $B$ subsets of $G$ with
$$
                \sum_{E\supseteq U}z(E)=M(U)
                  \qquad (|U|\le r).
$$
The support of any such $z$ gives precisely the actual error sets,
even though the proposed sets do not have to be realizable by
polynomials. Each message then follows by interpolation outside
its error set if the original word is available.

Here is a useful signed form of the proof. If a nonzero function
$F$ on subsets has zero moments through order $r$, at least $2^r$
of its entries are positive and at least $2^r$ are negative.
For $r=0$ use the zero total. Otherwise choose two entries of
opposite sign and a site distinguishing their sets. Restrict to
sets containing that site. The resulting moments through $r-1$
are zero by inserting the site into each test. Restricting to sets
omitting the site gives the same conclusion by subtraction.
Both restrictions are nonzero, so induction adds the two lower
bounds. Apply this to the proposed weights minus the true weights
from (1). Its positive entries must belong to the proposed support.

On abstract subsets this support threshold for uniqueness is sharp. On $r+1$
labels give weight one to every even set, or instead to every odd
set. Each test of size at most $r$ leaves a free bit, so the two
answers coincide. This example makes no claim of realizability by
Reed–Solomon lists.

### A constructive form

One need not search over arbitrary functions $z$. For disjoint
$P,Q$ on at most $r$ labels in total, the mass of sets containing
$P$ and avoiding $Q$ is
$$
              \sum_{V\subseteq Q}(-1)^{|V|} M(P\cup V).
$$
Test every condition of size at most $r-1$ with positive mass.
If every one-site refinement has mass zero or the entire mass,
the condition selects exactly one atom. The refinements identify
all its sites. Subtract its weight from the moments of its subsets
and repeat. Stop with overflow upon finding more than $B$ atoms,
or if mass remains but no atom can be isolated.

The latter rule is valid because any family of fewer than $2^r$
distinct sets has a member isolatable by $r-1$ tests. While more
than one remains choose a distinguishing site and retain the
smaller nonempty side **by cardinality**. The cardinality halves
each time. We need only existence of this sequence, since the
procedure tests every short condition. Choosing the lighter side
by mass does not by itself prove the halving assertion.

### Reading at most $1+nB$ moments

There is a more economical reconstruction if the entries of (1)
are available on demand. It needs at most $1+nB$ adaptive queries,
uses no search over families, and needs no division in the step that
splits a mass. Computing **one** such entry from all windows can
still be prohibitively expensive.

First suppose a collection $\mathcal C$ of $b>0$ different Boolean
patterns is already known, but its integer weights are unknown.
One can choose exactly $b$ inclusion tests of sizes at most
$\lfloor\log_2 b\rfloor$ whose evaluation matrix on the collection
is invertible over the integers, with determinant $\pm1$.
For a singleton use the empty test. Otherwise split on a varying
bit $x$, dropping that bit in the two parts $\mathcal C_0$ and
$\mathcal C_1$. Recurse on their union and their intersection,
using no tests for an empty intersection. Both have fewer bits,
and the intersection has at most $b/2$ members. The two sizes
add to $b$. Use the union tests unchanged and insert $x$ in
every intersection test. The former recover the combined weights
after dropping $x$. This already identifies every nonsplit weight.
Subtract the known contributions to the latter tests from those
patterns occurring only on side one. They now recover the side-one
weights on the intersection. Subtraction gives side zero. This is
an integer inverse and proves the degree bound.

Now reveal sites in any order. Start with the total $M(\varnothing)$
and the empty prefix, stopping at once if the total is zero.
Maintain the distinct restrictions of all error sets to sites
already revealed, and their total weights. Stop with overflow
as soon as their number exceeds $B$, since restriction cannot
increase the number of atoms. Otherwise choose the tests just
proved on the current prefixes. For the next site $x$, query
each test with $x$ added. These are precisely the measurements
of the unknown side-one mass of each current prefix. Each uses
at most $1+\lfloor\log_2 B\rfloor\le r$ sites for $B\ge1$.
Recover the side-zero mass by subtraction from the known totals
and keep just positive children. This determines the new prefixes
exactly, without any upper bound on the number of full patterns.
At the end the remaining prefixes are the actual error sets.
For $B=0$ the total alone suffices.

The inverse on known supports can also be built incrementally.
At every split the sum of the sizes of the two recursive inputs
equals the original size, even when the two projected supports
overlap. Thus one need not enumerate all monomials through order
127 to find the tests.

### A rank version

With $2s\le r$ form the rational matrix $C_{UV}=M(U\cup V)$
for $|U|,|V|\le s$. It factors as $Z D Z^{\mathsf T}$ with
$Z_{U,f}=\mathbf1_{U\subseteq E_f}$ and $D$ positive diagonal.
Hence its rank is the rank of $Z$. Any fewer than $2^{s+1}$
columns are independent by the signed argument. If $B+1<2^{s+1}$,
the list exceeds $B$ exactly when $C$ has rank exceeding $B$.
In particular $r=256$, $s=128$ suffice throughout the sponsor
range. The one-sided test in §3 needs only $r=128$.

### What the distance between messages adds

There is a small improvement for the rank test. At the four
thresholds below, **$s=127$ and $r=254$ suffice**, even if $B+1$
equals $2^{128}$. Here is the equality argument, which works for
the evaluation columns over every field of characteristic other
than two. The positive matrix factorization above still uses
rational numbers.

A nonzero dependence of order $s$ on distinct Boolean columns
requires at least $2^{s+1}$ terms over any field. Split on any
varying bit and apply induction to the two restrictions, starting
with the two terms needed for a zero total. Suppose equality
holds. Put $q=s+1$. Some monomial of degree $q$ must have nonzero
sum against the dependence, since otherwise the next support
bound would apply. Project to its $q$ bits. Every point indicator
there expands into a signed copy of that monomial and lower
degrees. Hence each of the $2^q$ points occurs exactly once, and
its coefficient is a common scalar times alternating parity.

Write the bits as signs $z_i$. Any further sign coordinate $b(z)$
is a function on this full cube. Summing $b(z)$ times the dependence
and any product of at most $q-2$ signs gives zero. Thus in the
expansion of $b$ in products of signs every term of degree at
least two vanishes. The expansion is unique by orthogonality since
two is invertible. Squaring the resulting affine expression and
using $b^2=1$ shows that at most one coefficient, including the
constant, is nonzero. Thus each original coordinate is constant,
one of the bits or its complement.

Now flip a single bit. Each of the two error sets differs from
the other by at least $d+1$ sites in its own direction, by the
common-hit bound. The blocks affected by different bits are
disjoint. At $q=128$ this requires $n\ge256(d+1)$, which fails
in every row below. This proves the improvement. The one-sided
sparse explanation test permits arbitrary competing patterns and
does not follow from this equality case.

## 4. Even the multiplicities can be erased

Let $m$ satisfy
$$
       m+1\le\min(d,e),\qquad
       B\left(1-\frac{d+1}{e}\right)^m<1,\qquad e\ge d+1.
$$
Now use $r=m+1$ and keep only the collection of distinct error
sets returned by local decoding. Declare $U$ present if some
recorded set contains it. For $|U|\le r$ this is equivalent
to $U\subseteq E_f$ for some global member, by (1).

For each present $U$ of size at most $m$ put
$$
            A(U)=\{x\in G: U\cup\{x\}\text{ is present}\}.
$$
It is the union of all actual error sets containing $U$.
Two different messages share at most $k-1$ hits, so
$$
             |E_f\cup E_g|\ge n-k+1=e+d+1 .
$$
It follows that $|A(U)|\le e$ certifies a unique message and gives
its precise error set. Collect the distinct sets certified in this
way into $\mathcal A$.

**Exact test.** The list is safe if and only if $|\mathcal A|\le B$
and every present set of size at most $m$ is contained in some
member of $\mathcal A$. In that case $\mathcal A$ is the full list
of error sets.

To see this, fix any message $f$ and at most $B$ other messages.
If there are no others the empty condition suffices. Otherwise
each other message $g$ omits from its error set at least $d+1$
members of $E_f$ by the union inequality. Sample $m$ sites
independently from $E_f$ with replacement. With positive probability
the set of sampled sites lies in none of the other error sets, by
the union bound. For a safe list this certifies every member.
Conversely, if the test accepts but a message is missing, apply
the same argument to it against the at most $B$ certified messages.
This produces a present set not covered, a contradiction.

The following parameters use the upper limit $2^{128}$ in the
probability comparison. The $t$ values are one above the hits of
the corresponding known over-budget constructions at length $2^{30}$.

| Rate | $t$ | $d$ | $m$ | Extra sites for the test in §4 |
|---|---:|---:|---:|---:|
| $1/2$ | 549453858 | 12582946 | 3653 | 3654 |
| $1/4$ | 278921216 | 10485760 | 6681 | 6682 |
| $1/8$ | 142606336 | 8388608 | 9804 | 9805 |
| $1/16$ | 71303168 | 4194304 | 21161 | 21162 |

## 5. Uniform sampling loses almost everything

The number of windows in (1) cannot simply be replaced by a
small uniform sample of the same observations. At either the
displayed $t$ or $t-1$ in **each** row of the table, and $r=128$,
every scalar word with a nonempty list has a companion with exactly
one list member. The two local decoders disagree on a fraction at most
$$
                    \binom{t+r}r 2^{-(t-k)}                    \tag{2}
$$
of windows, using $t$ here for the threshold being tested.
Even the name of the decoded polynomial can be included in the
observation. At eighth rate this fraction is less than
$2^{-8385855}$ at both thresholds.

Keep the complete hit set of a message $f_0$ with the largest
number of hits. Change all remaining symbols independently and
uniformly in the field of size $p$. The probability of any new
hit of $f_0$ is at most $n/p$. For a prescribed $t$-set with
$q<k$ retained sites, at most $p^{k-q}$ polynomials match the
retained sites, each with probability $p^{-(t-q)}$ of matching
the rest. With $q\ge k$ there is no other candidate. Thus we
can keep exactly the original hits of $f_0$ and eliminate all
other list members provided
$$
                 n/p+\binom nt p^{-(t-k)}<1 .
$$
For the first three rates use $\binom nt\le2^n$ and $p>2^{254}$.
At sixteenth rate use $\binom nt\le(3n/t)^t<2^{6t}$.

Every other original member has $h_f\le(n+k-1)/2$ since it
shares at most $k-1$ hits with $f_0$. Its probability of appearing
on a uniform window is at most
$$
 \binom{t+r}{r}\frac{\binom{h_f}{t}}{\binom nt}
 \le\binom{t+r}{r}2^{-(t-k)}\frac{\binom{h_f}k}{\binom nk}.
$$
The last $t-k$ successive factors $(h_f-i)/(n-i)$, $i\ge k$,
are at most $1/2$. The agreeing $k$-sets are disjoint across
messages, so summation proves (2).

The bound can be sharpened by splitting the other members at
$h_f=\sqrt{nk}$. Below this cutoff the last $t-k$ factors above
are at most $\sqrt{k}/(\sqrt n+\sqrt k)$. For the $L$ members
at or above the cutoff, let $a_x$ be the hit counts at each site.
By Cauchy–Schwarz and the common-hit bound,
$$
 L^2 k\le(\sum_x a_x)^2/n\le\sum_x a_x^2\le Ln+L(L-1)(k-1).
$$
Hence $L\le n-k+1$. Bounding their appearance probabilities
individually gives the improved disagreement bound
$$
 \binom{t+r}r\left[
 \left(\frac{\sqrt k}{\sqrt n+\sqrt k}\right)^{t-k}
 +(n-k+1)\left(\frac{n+k-1}{2n}\right)^t\right].
$$
At eighth rate this is below $2^{-16214000}$ for both thresholds.
Indeed $(1+\sqrt8)^{15}>56^5>2^{29}$,
$\binom{t+128}{128}<2^{3584}$ and $(9/16)^2<1/2$.
The construction works at width $w$ by resampling whole symbols
uniformly, replacing $p$ by $p^w$ in the existence bound.

At the known failing thresholds this gives actual opposite answers
to the budget test. To distinguish the pair with success probability
at least $2/3$ on each input, a procedure seeing only independently
uniform windows and their local answers needs at least the reciprocal
of three times (2) in samples. Couple the sampled windows and the
internal randomness on both inputs. Until a disagreement the two
outputs coincide, while the required acceptance probabilities differ
by at least $1/3$. This argument leaves open targeted samples and
methods using the raw word.

## 6. What is still missing?

A possible route to the full upper bound is to construct a sparse
nonnegative explanation of (1) directly from relations among the
window checks. Its atoms need no supplied messages, and one need
only prove the moment identities through order 128. The signed
argument would force the explanation to be exact. I do not know
how to construct such weights in general. Estimating just the
total mass would charge a single perfect message $\binom nt$ times.
The fixed-prime issue discussed in the [December reading](list-local-heights.md)
also survives. Moments over other fields do not certify (1) for
the word at the given prime.

The elementary Boolean separation argument has many familiar
forms. The part I wanted to test here is how one can keep it after
discarding the names of local samples, including when there are
arbitrary additional hits. I make no claim of historical priority.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListErrorMoments.lean)
proves the signed bound, uniqueness, the finite double count and
the budget equivalence directly for local decoder outputs on a
finite codebook under the common-hit bound. It also verifies the
private subset theorem and the four integer cuts. The polynomial
implementation of §1, the constructive algorithm, rank version and
assembly of the multiplicity-free test are written proofs. The [replay](../../../scripts/probes/probe_list_error_moments.py)
checks the table by integer powers and compares independent local
interpolation with enumeration of all lines. It checks all $7^5$
words modulo a line on seven sites in $\mathbb F_7$, plus 500
deterministic samples on ten sites in $\mathbb F_{17}$.
