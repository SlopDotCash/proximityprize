# MCA bounds across a window of field sizes

## Direct failure at all four rates

At length $n=2^{30}$, the line MCA error exceeds $2^{-128}$ at the
following numbers of errors. The result holds for every finite field of
size $q$ in the indicated range, every smooth evaluation domain of length
$n$ in that field and every positive interleaving width. The counts are
upper bounds on the first failure at the **exact** dimensions $n/2$,
$n/4$, $n/8$ and $n/16$. No estimate about primes is needed.

| Rate | Quotient length $h$ | Parameter $j$ | Earlier count | Padded count | New field range |
|---|---:|---:|---:|---:|---:|
| 1/2 | 64 | 32 | 503,316,480 | 486,539,265 | $q\le 2^{181}$ |
| 1/4 | 128 | 32 | 788,529,152 | 780,140,545 | $q\le 2^{223}$ |
| 1/8 | 128 | 16 | 922,746,880 | 914,358,273 | $q\le 2^{192}$ |
| 1/16 | 256 | 16 | 998,244,352 | 994,050,049 | $q\le 2^{210}$ |

Three alternative quotient sizes trade the field range against the number of
agreements. At half rate the longer quotient extends coverage up to $2^{244}$.
At quarter and sixteenth rates shorter quotients improve the counts on smaller fields.

| Rate | Quotient length $h$ | Parameter $j$ | Padded count | Field range |
|---|---:|---:|---:|---:|
| 1/2 | 128 | 64 | 511,705,089 | $q\le 2^{244}$ |
| 1/4 | 64 | 16 | 754,974,721 | $q\le 2^{173}$ |
| 1/16 | 128 | 8 | 981,467,137 | $q\le 2^{168}$ |

The [earlier radii](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenCurveIntervals.lean)
use $q<2^{181}$. The [new bounds](../../../ArkLib/Research/ProximityGap/Frontier/WindowPaddedMca.lean)
use the same power map with fibers of size $m=n/h$. Put $t=j+2$ and
$B=\lfloor q/2^{128}\rfloor$. The common-product construction gives a
quotient list longer than $A=\lfloor(\binom ht-1)/h\rfloor$.
Averaging gives a coordinate absent from at least $B+1$ chosen supports
because $hB<(A+1)(h-t)$. Each row uses the largest power of two for
which this last budget test succeeds with the given $h,j$.

The $B+1$ retained polynomials have distinct values at some off-domain
point, since $j\binom{B+1}2<q-h$. For $B>0$ this follows from
$B2^{128}\le q$, $B\le 2^{116}$ and $j\le64$. For $B=0$ smoothness
gives $q>h$. At the exact dimension $jm$ the [padded divided difference](padded-deep-mca.md)
has $tm+m-1$ agreements, gaining $m-1$ over the earlier count.

The [dimension interval](../../../ArkLib/Research/ProximityGap/Frontier/PaddedDeepMca.lean)
also covers larger codes. Let $s$ be 0 or 1 and take $jm+s\le k<tm$.
Choose $m-1+s$ sites $Z$ in the reserved fiber and use their nodal polynomial
$N_Z$ as padding. The resulting witness has degree below $jm+s$.
If a polynomial $b$ of degree below $k$ represented the direction on the
support, clearing the denominator would force $b(X)(X^m-z)=N_Z(X)$
on at least $k+m$ points, hence identically. The denominator has no
zeros at the sites in $Z$, so $b$ must vanish on all of $Z$. Yet $b$ is
nonzero with degree strictly below $|Z|$, a contradiction. This works
even for a whole reserved fiber and uses no monotonicity of MCA in $k$.

At **inclusive** degree $2^{27}$ the dimension is $2^{27}+1$.
Taking $s=1$ gives 914,358,272 errors, one fewer than at the exact
eighth-rate dimension. The [power-domain corollary](../../../ArkLib/Research/ProximityGap/Frontier/WindowEvalCode.lean)
gives an upper bound of $109/128$ for every prime $p\le 2^{192}$ and
every element of order $2^{30}$. This improves $55/64$ throughout
the splitting-prime window below, including primes exceptional for
the signed construction. The two named
primes $2^{30}(2^{128}+192)+1$ and $2^{30}(2^{129}+13)+1$ are both
below $2^{160}$. They fall within the direct theorem's range, outside the
signed window. Their [specialized MCA bounds](full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields)
at the exact sponsor dimensions are already stronger. The BLS scalar field
and the larger sponsor fields exceed this range. The signed calculation below still
controls its specific resultants, and the analytic transfer also works
with growing moduli.

## Simultaneous list and line obstructions at interior rates

The result here uses an arbitrary finite field of order $q$, an arbitrary
smooth domain of length $n$, and any positive width. Choose $d$ so that
both $k$ and $n-k$ are at least $n/d$. For a positive integer $s$ put
$$
  T=d(2s+2),\quad m=\lfloor n/T\rfloor,\quad e=n-k-m .
$$
Suppose $n\ge T$. At **the same error count** $e$, the
[simultaneous bounds](../../../ArkLib/Research/ProximityGap/Frontier/InverseBudget.lean)
give the following worst-case outcomes.

| Hypothesis | Line MCA error | Maximum list size |
|---|---:|---:|
| $q < \binom{2s}{s}$ | $>1/2$ | $>q^m$ |
| $q^2 < \binom{2s}{s}$ | $1$ | $>q^{3m}$ |

The received words witnessing these two columns may differ. Error one means
that on some line **every** scalar challenge fails. Neither result asserts
that this is the first failing integer count. These estimates apply also
above half rate and when the dimension is between multiples of a fiber size.

For $q\le 2^{256}$, take $s=131$ for the first row or $s=259$ for
the second. The theorem `both_256` verifies both binomial cutoffs and
the resulting pair of conclusions when $520d\le n$. Here are the resulting
error counts at $n=2^{30}$.
The smaller sponsor-specific counts above and in the [padded construction](padded-deep-mca.md)
address a much smaller error tolerance.

| Rate $1/d$ | MCA error $>1/2$ | List exponent $m$ | MCA error $1$ | List exponent $3m$ |
|---|---:|---:|---:|---:|
| 1/2 | 534,837,311 | 2,033,601 | 535,838,468 | 3,097,332 |
| 1/4 | 804,289,568 | 1,016,800 | 804,790,146 | 1,548,666 |
| 1/8 | 939,015,696 | 508,400 | 939,265,985 | 774,333 |
| 1/16 | 1,006,378,760 | 254,200 | 1,006,503,905 | 387,165 |

### Why both bounds hold

For the [line proof](../../../ArkLib/Research/ProximityGap/Frontier/CircuitInterior.lean),
round $d(s+1)$ up to a power of two $h$. Smoothness gives a quotient of
length $h$ with fiber size $b=n/h\ge m$. Round the dimension up to
$j=\lceil k/b\rceil$. Both $j+1$ and $h-j-1$ are at least $s$, so there are
$N=\binom h{j+1}\ge\binom{2s}s$ minimal detecting supports on the quotient.
The existing second-moment argument supplies a pair with $M$ bad labels
satisfying $Nq\le M(q+N-1)$. Thus $N\ge q$ forces $M>q/2$, and
$N>(q-1)^2$ forces $M=q$. The full-fiber lift works throughout
$(j-1)b<k\le jb$. It wins at least $(j+1)b\ge k+m$ agreements.

For the list proof, choose $k+m$ marked sites. Both that number and
the size of its complement are at least $2sm$. There are at least
$\binom{2s}s^{2m}$ choices, by selecting $s$ sites independently in each
of $2m$ disjoint blocks of size $2s$ and fixing the remaining marked sites.
Fixing the product of the selected points and the top $m-1$ additional
locator coefficients costs at most $nq^{m-1}\le q^m$. The prescribed-product
list construction and the diagonal embedding then give the claimed bounds.

The separate padded proof in the same module gives error $>1/(2h)$
at $(h-j-3)b+1-u$ errors when $4\le j\le h/2$, $u\in\{0,1\}$,
$jb+u\le k<(j+2)b$, and $\binom h{j+2}>4q$. Here $h$ is any
power-of-two divisor of $n$ with $h\ge8$. Retaining twice the budget
$\lfloor q/(2h)\rfloor$ when positive permits collisions among the
labels. When $q<2h$, the budget is zero. The same proof supplies at least
one bad label and $1/q>1/(2h)$. This gains agreements in exchange for a weaker density bound.

### Exact quotients through 256 bits

We can improve the radii for the four exact dimensions by using the
actual quotient count instead of a common lower bound. Put $Q=2^{256}$,
$n=2^{30}$, $k=n/d$. At these dimensions the first qualifying power of two
$h$ gives $b=n/h$ and $k=jb$ exactly. Put $C=\binom h{j+1}$ and
$y=\lfloor\log_2 C\rfloor$. The
[integer checker](../../../scripts/probes/probe_prime_window_transfer.py)
searches in ascending order for $C\ge Q$ or $C>(Q-1)^2$. In all eight
cases $2^y<C$. The full-error rows also satisfy $C>Q^2$.

| Rate | Line error | $h$ | $j$ | $y$ | Errors $n-k-b$ | List exponent $L$ |
|---|---|---:|---:|---:|---:|---:|
| 1/2 | $>1/2$ | 512 | 256 | 507 | 534,773,760 | 2,056,192 |
| 1/2 | $1$ | 1024 | 512 | 1018 | 535,822,336 | 3,121,152 |
| 1/4 | $>1/2$ | 512 | 128 | 412 | 803,209,216 | 1,277,952 |
| 1/4 | $1$ | 1024 | 256 | 827 | 804,257,792 | 2,338,816 |
| 1/8 | $>1/2$ | 512 | 64 | 276 | 937,426,944 | 163,840 |
| 1/8 | $1$ | 1024 | 128 | 554 | 938,475,520 | 1,220,608 |
| 1/16 | $>1/2$ | 1024 | 64 | 344 | 1,005,584,384 | 360,448 |
| 1/16 | $1$ | 2048 | 128 | 689 | 1,006,108,672 | 886,784 |

For the line, the second moment gives
$$
q-M \le \frac{q(q-1)}{C+q-1}\le\frac{Q^2}C.
$$
In [InverseBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/InverseBudget.lean),
`quotient_density` and `quotient_list` prove the general transfer tests.
The formal miss estimate uses the weaker bound $q^2/C$.
The Lean theorem `half_256` verifies the first row including the list
exponent and a sharper error bound. The remaining rows use the numerical
tests in the script. **At most 28 challenges escape** on the first half-rate
line, since $29\binom{512}{257}>2^{512}$. The pivot construction below reaches one at this same radius. For the list, independently choose $j+1$
marked sites in each of $b$ disjoint blocks of size $h$. This gives
$C^b>2^{yb}\ge q^{b+L}$ supports for $L=\lfloor yb/256\rfloor-b$.
After fixing the product and $b-1$ further coefficients the list
exceeds $q^L$. Taking the earliest radius in this search can reduce the
list exponent, as at rate $1/8$. These are sufficient tests for large
error and long lists. They do not locate either first failure.

### Covering every challenge at the earlier radii

The [pivot construction](../../../ArkLib/Research/ProximityGap/Frontier/PivotCover.lean)
settles the full-error question at all four earlier strict-majority
radii. At $n=2^{30}$, for every field of size $q\le 2^{256}$ admitting
a smooth evaluation domain of length $n$, every such domain and every
positive interleaving width, **there is a single affine line on which
every scalar challenge fails**. The detecting support can depend on the
challenge. These are upper bounds on the first full-error count.

| Dimension | Quotient length $h$ | Quotient dimension $j$ | Errors at full coverage | Improvement over the earlier full-error count |
|---|---:|---:|---:|---:|
| $2^{29}$ | 512 | 256 | 534,773,760 | 1,048,576 |
| $2^{28}$ | 512 | 128 | 803,209,216 | 1,048,576 |
| $2^{27}$ | 512 | 64 | 937,426,944 | 1,048,576 |
| $2^{26}$ | 1024 | 64 | 1,005,584,384 | 524,288 |

**On the quotient**, pick $r>0$ pivot sites. Each pivot $i$ gives
$N=\binom{h-r}j$ linear forms in a common word $f$. Each form interpolates
$f$ on a different $j$-subset of the other sites and evaluates at $i$.
They are pairwise distinct at each fixed pivot because every Lagrange
coefficient there is nonzero.

Write $A_i$ for the set of predictions, $M_i=q-|A_i|$ and $C_i$ for
the number of ordered pairs giving equal predictions, including the
diagonal. For a uniform word, $\mathbb E C_i\le N+N^2/q$ since each
nonzero difference of linear forms vanishes with probability $1/q$.
If $a_z$ counts predictions of $z$, summing $(q a_z-N)^2\ge0$ over
$z\in A_i$ gives $(q+M_i)N^2\le q^2C_i$. Thus a **common** word
satisfies $N\sum_i M_i\le r q^2$. This step needs no independence
between pivots.

Choose the intercept $b_i$ at each pivot independently and uniformly.
The number of challenges $\gamma$ for which $b_i+\gamma\notin A_i$
at every pivot has expectation
$$
 q\prod_i(M_i/q)\le q(q/N)^r.
$$
If $q^{r+1}<N^r$, some choice misses zero challenges. Use the word
$f$ off the pivots, $b_i$ at the pivots, and the pivot indicator as
the direction. For each challenge, some interpolant agrees on its
$j$ sites and the predicting pivot. No polynomial of degree below $j$
can realize the direction there, since it would vanish at the $j$
sites and take value one at the pivot. This proves the required
failure on that very support.

**On the full domain**, put $m=n/h$ and $j=\lceil k/m\rceil$.
The smooth lift gives $(j+1)m$ agreements. With $r=18$, $h\ge512$
and $64\le j\le h-82$, we have
$$
 N\ge\binom{494}{64},\qquad
 (2^{256})^{19}<\binom{494}{64}^{18}.
$$
The [integer checks](../../../scripts/probes/probe_prime_window_transfer.py)
also verify that no smaller positive $r$ passes this same sufficient test
for the eighth-rate row. Other constructions could need fewer sites.

For arbitrary dimensions with $n\le ak$ and $n\le b(n-k)$, take $h$
to be the least power of two at least $\max(512,64a,82b)$. If that
maximum is at most $n$, then $h$ divides $n$ and the same proof gives
error one at $n-k-n/h$. The four exact rates take $a=2,4,8,16$ and
$b=2$. The theorem concerns failure on a line. It supplies neither a
lower bound on the first failure nor an improved companion score.

### Refinements for a range of dimensions

The following are written consequences for $q\le Q=2^{256}$, with the
arithmetic checked by the same script. Suppose $k,n-k\ge n/d$ for $d\ge2$. For $m=\lfloor
n/(cd)\rfloor\ge1$, let $h$ be the least power of two at least
$\max(H,ad)$. Then $h\le\max(H,2ad)\le cd\le n$ in the rows below.
Smoothness implies $h\mid n$, so $b=n/h\ge m$. With $j=\lceil k/b\rceil$,
both $j+1$ and $h-j-1$ are at least $a-1$. Symmetry and monotonicity to
the center give $C\ge\binom{H}{a-1}$. Thus at $e=n-k-m$ we obtain

| $d$ | $c$ | $H$ | $a$ | Line error | List size |
|---|---:|---:|---:|---|---|
| $\ge 2$ | 259 | 512 | 128 | $>1/2$ | $>q^m$ |
| $\ge 2$ | 515 | 1024 | 256 | $1$ | $>q^{3m}$ |
| $\ge 4$ | 256 | 1024 | 128 | $1$ | $>q^{2m}$ |
| $\ge 8$ | 256 | 1024 | 128 | $1$ | $>q^{3m}$ |

For each row with minimum denominator $d_0$ and claimed exponent $pm$,
$n\ge d_0cm$, and both $k+m$ and $n-k-m$ are at least $(c-1)m$.
Hence $\binom{n}{k+m}\ge\binom{d_0c}{c-1}^m>Q^{(p+1)m}$ by monotonicity
and the block argument. The cost of fixing coefficients is at most $q^m$.
For $d\ge4$ the full-error line persists at the original, slightly later
majority radius $n-k-\lfloor n/(264d)\rfloor$. This implication runs
toward larger error counts only.

## How many primes support the signed construction?

Fix $n=2^{30}$, degree **at most** $2^{27}$ and tolerance $2^{-128}$.
Let $W$ consist of the primes $p$ between $2^{180}$ and $2^{181}$ inclusive
with $p\equiv1\bmod n$. At every such prime an element of order $n$
exists by cyclicity. For each generator $g$ of order $n$ use the evaluation
points $1,g,\ldots,g^{n-1}$.

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PrimeWindowTransfer.lean)
in `PrimeWindowTransfer` establishes two different statements.

- `exception_budget` gives a set of **fewer than $2^{144}/10$ exceptions**.
  For every $p\in W$ outside it and **every** such $g$, the MCA threshold
  $\delta^*$ is at most $55/64$. This part uses no prime distribution input.
- `degree_eighth_window` proves this bound for **more than 90% of $W$**
  given $|W|\ge 2^{144}$. Either of the two explicit analytic inputs below
  suffices for this count. No density assertion identifies a specific prime.

Here $1/8$ is the degree cap divided by $n$. The code has dimension
$2^{27}+1$. Neither of the named prize primes is selected by this theorem.
The result gives a family of upper bounds, leaving the exact crossing and
the universal proximity-gap question open.

## Counting all possible exceptions

Use the [KKH26 signed data](../../../ArkLib/Data/CodingTheory/ProximityGap/KKH26PolyFieldCeiling.lean)
with $\mu=7$, $r=18$ and $m=2^{23}$. There are
$L=2^{18}\binom{64}{18}=944161106432643563520$ choices. The nonzero
resultant of any two distinct choices has absolute value at most
$128^{64}=2^{448}$. The union of their prime factors above the cutoff
has cardinality at most
$$
  L^2\,\frac{448}{180} < \frac{2^{144}}{10}.
$$
The lemma `collision_budget` gives the corresponding estimate at a symbolic
cutoff and arbitrary legal $\mu,r$. It uses the upstream prime-factor bound
before the step that picks just one good prime. For a surviving prime,
$2^{-128}<L/p$ even at the upper endpoint. The upstream
[witness spread theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/KKH26WitnessSpread.lean)
then gives $1-r/2^\mu=55/64$ at degree $(r-2)m=2^{27}$.

## Counting splitting primes

The proportion of good primes is conditional on the stated supply.
The analytic derivations below require external estimates. Only the
exception count and the direct finite-field construction are unconditional.

Write $\theta(x;q,1)$ for the sum of $\log p$ over primes $p\le x$ in
the class $1\bmod q$. Write $\psi(x;q,1)$ for the corresponding sum of
the von Mangoldt function over **integers** in that class. The exponent
of a prime power can change its residue class. The lemma `remove_powers`
bounds the entire nonprime contribution by the unrestricted Mathlib
estimate $2\sqrt x\log x$, independently of $q$.

Put $X=2^{180}$ and $q=2^{30}$. The one-sided errors we need are an upper
error at $X$ and a lower error at $2X$. If both are at most $2^{116}$,
$$
  126 |W|\ \ge\ \theta(2X;q,1)-\theta(X;q,1)
     \ \ge\ 2^{151}-2^{117}\ \ge\ 126\cdot2^{144}.
$$
The subtraction omits a possible prime at the left endpoint, which only
helps the lower bound on the closed interval.

There are two routes to this hypothesis.

1. **A finite pair of estimates.** `production_supply` uses `BandEstimate`
   at $X$ and $2X$. These are the bounds of
   [Lee, Corollary 1.1 (3) and Table 1](https://arxiv.org/pdf/2301.13457#page=2)
   with $\log x_0=30$, $a_4=5.66833$ and the negative term $a_5$ dropped.
   Here $q<e^{30}<X$. Lean bounds each error by $2^{102}$. This fixed
   choice of $x_0$ would eventually fail the modulus condition for growing $q$.
2. **One uniform estimate.** `PsiEstimate` asks for
   $|\psi(x;q,1)-x/\varphi(q)|\le512\sqrt x\log^2 x$ whenever
   $x\ge q\ge 2^{30}$. Lean derives the corresponding theta bound
   with constant 514, then `supply_of_psi` at the two finite endpoints.
   Here $\log x\le126$ and $\sqrt x\le 2^{91}$.

The [arithmetic probe](../../../scripts/probes/probe_prime_window_transfer.py)
checks the rational margins without enumerating primes. Run
`python3 scripts/probes/probe_prime_window_transfer.py`.

## What the December release supplies on paper

The [December 12 catalogue](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md)
includes the Dedekind zeta preprint. The associated
[Dirichlet theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179)
is stated for primitive characters. Imprimitive characters add Euler factors
whose zeros lie on $\Re s=0$, so these do not affect the open critical strip.

On this external input, [Ernvall-Hytönen and Palojärvi, Theorem 3](https://arxiv.org/pdf/2003.01925#page=3)
yields `PsiEstimate`. To check uniformity, divide their bound by
$\sqrt x\log^2 x$, set $L=\log x\ge20$ and use $\log q\le L$.
The first five terms together are bounded by
$$
  1/24+1/18+0.184+8.250/20
  +5.314/20+124.318/400
  +5.048/20+109.573/400+725.316/8000
  +2.015+0.5/20.
$$
Only the two larger modulus ranges for $R_1(q)$ occur. Use
$\log\log q\le\sqrt x$ in the final range. The normalized remainder
is at most $1.858+3.679/20+104.626/400$. The total is less than 7.
The constant 512 leaves ample room. The same Dirichlet input is also the
hypothesis for Lee's finite bound.

This deduction from the external results is a written calculation.
The OpenAI [catalogue of declarations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/formalization.yaml)
and source use Lean 4.34.1. We reviewed the statements without rebuilding
that library. The local Lean 4.36 proof imports neither external project
nor an analytic axiom. Its hypotheses name the missing estimates.

## A second use for growing moduli

`UniformTheta` allows any fixed positive constant and all sufficiently
large $q$. Put $x=q^\beta$. For any fixed $\beta>2$, the ratio of the
two endpoint errors to the main term is bounded by a constant times
$q^{1-\beta/2}\log^2 q$, which tends to zero. Lean proves
$$
  |W(q,\beta)|\log(2q^\beta)\ge q^\beta/(2\varphi(q))
$$
eventually for **all** integer moduli, where $W(q,\beta)$ now denotes the
splitting primes in the corresponding doubled window. The proof uses
$\varphi(q)\le q$ and the little-o estimate for powers of the logarithm.

`nearCapacity (uniform_of_psi h)` uses this with $q=2^K$ in the
[upstream theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/CapacityBounds/NearCapacity.lean).
For every $c\ge0$ and $0<\rho<1/2$, it produces arbitrarily long smooth
prime-field codes, with rate within $O(1/\log n)$ of $\rho$ and polynomial
field size, having correlated agreement error at least $n^c/|F|$ at
radius $1-\rho-\Theta(1/\log n)$. This is a lower bound on error. It
does not certify a scoring threshold in either companion benchmark.

## Other transfer checks

The [abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
offers a second, independent idea. Section 6 builds redundancy across
jet packets and permits arbitrary corruption on some channels. The
[syndrome argument](syndrome-depth.md#exact-width-and-robustness-over-any-finite-field)
uses a finite-field version with unequal packet lengths and suffix damage.
The bound on integer triples in Theorem A cannot be applied directly to
three residues. Integer representatives obey $a+b=c+kp$, and the size and
prime divisors of lifted expressions also need to be controlled.

The moving-factor argument, the Vojta manuscript and the arithmetic tensor
work motivate the [square-fiber](paley-square-fibers.md),
[odd-valuation](paley-odd-boundary.md) and [joint norm](dyadic-joint-norm.md)
analyses. Their number-field hypotheses and exceptional sets matter.
We also screened the release's mixed Shimura, Hodge comparison, monodromy,
Schanuel (ordinary and p-adic), Mumford–Tate, odd zeta and Leopoldt /
Gross–Kuz’min results. We found no deduction from these statements that
controls intersections of the required finite-field syndrome spaces
or forces cancellation for the specified quadratic character.

## The December 14 additions and a uniform rank check

The [four additions](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/history.md#december-14-2026)
suggest a different check for the arithmetic in this repository. The
opening integer-matrix example in
[Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)
tracks how a fixed matrix loses rank at different primes through its
Smith factors. For the [branch moment matrix](log-derivative-hankel.md#two-determinant-identities)
we can determine those factors exactly, using just elementary integer
row and column operations.

Multiply row and column $i$ of the central-binomial moment matrix by
$4^i$. Its new entries are $\binom{2(i+j)}{i+j}$. The Laurent
factorization is now $U\,\mathrm{diag}(1,2,\ldots,2)U^T$ with
$U_{ij}=\binom{2i}{i-j}$ for $j\le i$. The triangular integer matrix $U$
has unit diagonal, so both factors $U$ and $U^T$ are unimodular. These
are the Smith factors. Thus no odd prime causes rank loss, and the
rank modulo two is exactly one for positive size. In the rank-one
update the extra integer $2m-1$ comes from the sum of the weights.
This accounts for every possible odd-prime loss in the linear coefficient,
without extrapolating the elimination tests to larger fields. It still
takes a transverse branch and a sufficiently low denominator degree to
turn the calculation into a list bound.

Sections 10 and 14 of the tensor paper treat windows and multiplication
with specified input laws. Choosing supports for many decoders of one
word does not supply independent, uniformly distributed inputs of that
kind. The other additions on spectral heights, Beal's equation and
powerful progressions concern algebraic points or integer factorizations.
Their valuation and height hypotheses have no automatic counterpart for
residues modulo a single prime. We used none of these as assumptions for
a Lean endpoint.
