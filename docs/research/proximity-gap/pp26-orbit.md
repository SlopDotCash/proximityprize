# Cyclic occupancy and the cost of progression cuts

A finite occupancy estimate improves the number of detecting cyclic punctures,
and hence the list budget obtainable from any valid local list bound. Unequal
weights on the punctures cannot improve the worst-case guarantee at a fixed
length. A separate exact calculation rules out a proposed way of applying
Yuan–Zhu to a full subgroup. Even arbitrarily many progression cuts
respecting the subgroup period, with arbitrary nonnegative weights, miss explicit over-budget lists on
**every fixed subgroup of order $2^{30}$** at all four prize rates for fields of size below $2^{256}$.

These are an occupancy theorem and an obstruction to a specified proof method.
They do not determine a first failure, prove MCA safety, or solve the prize.

**Proof status.** Rotation averaging, its simultaneous version for several chart
types, and the incidence-to-list inequality are kernel-checked in
[`PrizeOrbit.lean`](../../../ArkLib/Research/ProximityGap/Frontier/PrizeOrbit.lean).
Their printed axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.
The cyclic ramp, orbit rounding, coset optimization, and field-uniform list
construction below have written proofs. The standalone
[exact verifier](../../../scripts/probes/probe_pp26_orbit.py) checks their finite
specializations using integers, rational numbers, and modular arithmetic. All production comparisons use explicit integers.

## 1. The external condition, checked in the paper

The source is Yuan–Zhu, *Explicit Reed-Solomon Codes over Fields of Linear Size:
List Decoding and Optimal Mutual Correlated Agreement*,
[arXiv:2612.20746v2](https://arxiv.org/html/2612.20746v2), dated 15 December 2026.
The relevant hypotheses in that version occur in the following places.

* Theorem 1.1(i) uses a **primitive element** $\gamma$ of $\mathbb F_p$, evaluation set
  $1,\gamma,\ldots,\gamma^{m-1}$, fixed rate and positive slack, sufficiently
  large $m$, and $p-1>(L+1)m/2$. There is no assertion for an arbitrary element
  whose order is only $m$.
* Theorem 1.1(ii) uses
  $p-1>m\binom{(j+1)(L+1)}{j+1}/(j+2)$ for degree-$j$ MCA. For lines the
  constant is $(L+1)(2L+1)/3$. Its error budget is $L(e+1)/p$, not the list
  budget $L$.
* Lemma 5.5 requires degrees distinct modulo **$p-1$**. The highest coefficient
  of its determinant is the Vandermonde on $\gamma$ raised to those degrees.
* Section 5 uses $U=X^{p-1}-1$. Section 6 evaluates on all
  $G=\mathbb F_p^\times$, and Lemma 6.1 compares root fractions on a primitive
  prefix and on $G$. The denominator in this comparison is $p-1$.
* Theorem 1.3(b) still uses the first $\lceil\log_2 m\rceil$ powers of a primitive
  element. Remark 1.5 permits consecutive **external cosets** of a subgroup;
  it does not assert the result for the single full subgroup.

Here and below $n=|H|$ denotes the full subgroup size and $m$ a puncture size.
Replacing the primitive element by a generator of $H$ changes both the
Vandermonde period and the ambient root fraction to $n$. Keeping $p-1$ in
one of those places is invalid. Even a valid adaptation to an internal period
would be an additional theorem, not a quoted result of this paper.

A simple diagnostic is $f=X^{n/s}-1$, for $s\mid n$. It has $n/s$ simple
roots on $H$, exactly the same number on $\mathbb F_p^\times$, and satisfies
$J_1 f=(n/s)(f+1)$, where $J_1 f=Xf'$. Thus it satisfies a differential
polynomial equation of order one and degree one. Nevertheless the difference
between the two root fractions is exactly

\[
             \frac1s-\frac{n}{s(p-1)}.                         \tag{1}
\]

Consequently a root-density extension from primitive prefixes to full
subgroups cannot follow just from that differential equation hypothesis.
Equation (1) is an identity over every eligible prime, not an inference from
small-characteristic data. The substantive new issue studied below is whether
punctures or weights avoid this obstruction.

## 2. A stronger finite occupancy bound with wraparound

Let $A\subseteq\mathbb Z/n\mathbb Z$, $|A|=t$, and let
$I_j=\{j,j+1,\ldots,j+m-1\}$ modulo $n$, with $1\le m\le n$.
Write $x_j=|A\cap I_j|$. For an integer threshold $1\le a\le m+1$, put
$g=|\{j:x_j\ge a\}|$. All starts, including those whose intervals wrap, are
included. Set

\[
 b=\max(0,m+t-n),\quad u=\min(m,t),\quad d=\gcd(n,m).
\]

If $a\le b$, then $g=n$. If $a>u$, then $g=0$. In the remaining case
put $M=u-a+1>0$ and $D=mt-n(a-1)$. Define

\[
 F_M(h)=\sum_{i=1}^h\min(M,i,h+1-i)
 =\begin{cases}
 \lfloor(h+1)^2/4\rfloor,&h<2M-1,\\
 hM-M(M-1),&h\ge2M-1.
 \end{cases}                                                \tag{2}
\]

**Cyclic ramp and orbit theorem.** For $g<n$,

\[
                  D\le F_M(g).                              \tag{3}
\]

In all cases in this remaining range,

\[
 g\ \ge\ d\max\left(0,\left\lceil\frac{D}{dM}\right\rceil\right).
                                                               \tag{4}
\]

Thus a computable lower bound $H(n,t,m,a)$ is the larger of (4) and the
smallest $h\in\{0,\ldots,n\}$ such that either $h=n$ or $D\le F_M(h)$.
The separate cases $a\le b$ and $a>u$ are evaluated first.

**Proof of (3).** Double counting gives $\sum_j x_j=mt$, and deleting the first
site and adding the last gives $\lvert x_{j+1}-x_j\rvert\le1$. If $0<g<n$,
the good starts split into circular runs, each bounded on both sides by a
start with $x_j\le a-1$. In a run of length $h$, at position $i$, the
positive excess above $a-1$ is at most $\min(M,i,h+1-i)$. Outside the runs the
excess is nonpositive. Merging two runs can only increase this upper bound because
each old position is at least as far from the new outer endpoints. Therefore
the sum of the run bounds is at most $F_M(g)$. This proves (3), including
$g=0$. Counting the two ramps and the possible plateau proves (2). The
exception $g=n$ is essential: there is no low endpoint in that case.

**Proof of (4).** Addition by $m$ splits the starts into $d$ orbits of
length $q=n/d$. On *each* orbit the corresponding windows cover every site
exactly $m/d$ times. Their occupancy sum is $(m/d)t$. If that orbit has
$v$ good starts, its sum is at most $q(a-1)+vM$. Hence
$v\ge\max(0,\lceil D/(dM)\rceil)$. Sum over the $d$ orbits.

This is stronger than the mean-only bound
$g\ge\max(0,\lceil D/M\rceil)$. For example, exhaustive enumeration of all
subsets gives the following sharp cases.

| $n,t,m,a$ | Mean-only bound | Equations (3)–(4) | Exact minimum $g$ |
|---|---:|---:|---:|
| 12, 7, 6, 4 | 2 | 6 | 6 |
| 12, 8, 5, 4 | 2 | 3 | 3 |
| 12, 8, 7, 5 | 3 | 5 | 5 |

**Actual list consequence on an arbitrary fixed subgroup.** Let $H\le F^*$
have order $n$, choose any generator, fix $1\le k\le m$, and consider
scalar RS messages of degree below $k$ and any received word on $H$.
Suppose every one of these $m$-site cyclic restrictions has at most $L$
messages with at least $a$ hits. If $H(n,t,m,a)>0$, the original list with
at least $t$ hits has size at most

\[
                \left\lfloor\frac{nL}{H(n,t,m,a)}\right\rfloor. \tag{5}
\]

To prove this, mark exactly $t$ hits of each list member, apply (3)–(4), and
count pairs of a message and a detecting chart. The local budget bounds this
count above by $nL$. Restriction is injective since $m\ge k$.
For a target list budget $B$, $nL<(B+1)H(n,t,m,a)$ suffices.
The statement applies to a coset after scaling and to positive interleaving
widths if the supplied local caps already count distinct polynomial tuples.
It is not an assertion that Yuan–Zhu supplies those caps on these charts.

The prior paper and the repository's
[puncture transfer](puncture-transfer.md) do not give (3)–(4): the latter
compares lists and MCA after deletion and has a different budget. The precise
positive gain here is the finite occupancy correction in (2)–(4), usable
without any field-size or characteristic restriction.

## 3. Unequal weights and multiple chart lengths

For one length and threshold let $G(A)$ be its set of detecting starts and
$g_*=\min_{|A|=t}|G(A)|$. Given nonnegative weights $w_j$ of total $W$,

\[
 \min_{|A|=t}\sum_{j\in G(A)}w_j\ \le\ \frac{Wg_*}{n}.          \tag{6}
\]

Choose a minimizing support $A_*$ and average all its rotations. Each
start is good in exactly $g_*$ of them. Some rotation has weighted load
at most their average, $Wg_*/n$. Constant weights attain this worst-case
value. This proves optimality of equal weights for this precise minimax
problem.

For multiple chart types $c$, with profiles $f_c(j)$ and weights
$w_c(j)$, the same **single** rotation gives

\[
 \min_r\sum_{c,j}w_c(j)f_c(j+r)
 \le \frac1n\sum_c\left(\sum_jw_c(j)\right)\left(\sum_j f_c(j)\right).
                                                               \tag{7}
\]

The Lean theorem `exists_rotation_le` proves (7), without assuming that the
profiles are independent or even nonnegative. `sum_detection` proves the
exact averaging identity. `constant_detection` and `uniform_lower_bound`
prove attainment and the universal upper bound for rotation orbits.
Symmetrizing weights within each chart type never reduces its worst-support
guarantee on a rotation-invariant support family. This does not assert that
mixing different lengths can never help. Equation (7) retains their simultaneous law.

A single explicit support is useful against *all* lengths:

\[
 b_i=\left\lfloor\frac{(i+1)t}{n}\right\rfloor
       -\left\lfloor\frac{it}{n}\right\rfloor,
 \qquad A_t=\{i:b_i=1\}.                                    \tag{8}
\]

Extend $b_i$ periodically. A window sum telescopes, so its value is either
$\lfloor mt/n\rfloor$ or $\lceil mt/n\rceil$. If $mt=nv+r$,
$0\le r<n$, the exact number of good starts is

\[
 g_{\rm bal}(m,a)=
 \begin{cases} n,&a\le v,\\r,&a=v+1,\\0,&a\ge v+2.\end{cases} \tag{9}
\]

Substitute these simultaneous profiles in (7) for an exact obstruction to
any proposed combination of chart lengths and unequal weights. This is an
upper witness on coverage, not a claim that (3)–(4) always attain $g_*$.

## 4. The internal-period cut barrier

For clarity, define the class of cuts being tested. A
**period-respecting progression chart** has integer parameters

\[
  L\ge1,\qquad k<m,\qquad (L+1)m<2n,
\]

and detects a message only when its hits in the chart are at least

\[
                    \tau_{m,L}=\frac{Lk+m}{L+1}.              \tag{10}
\]

This is an optimistic class for the proposed internal-period adaptation:
Yuan–Zhu's period condition becomes the displayed inequality if its proof is
adapted to period $n$. For a local rate $k/m$, the infimum over slacks
with list parameter $L$ of its permitted agreement threshold is exactly
(10). The improvement $\eta$ in Remark 1.2 still leaves a strictly larger
threshold when the local rate is exactly $k/m$. Allowing a rate whose floor
is $k$ can lower that real threshold by less than $1/(L+1)$. Integrality
then still requires $(L+1)\cdot\text{hits}\ge Lk+m$. We deliberately allow
equality in (10) to include this rounding advantage.
No local decoding theorem is assumed here; the obstruction is
about the detection rule itself, even if its local caps were available.

The balanced support (8) fails every such chart whenever
$\lceil mt/n\rceil<\tau_{m,L}$ for every admissible pair. In the limit
$k/n\to R>0$, a necessary density for this style of uniform coverage is

\[
 \frac tn\ \ge\ \beta(R):=
       \min_{L\ge1}\left\{\frac1{L+1}+\frac{LR}{2}\right\}.    \tag{11}
\]

Indeed $\tau_{m,L}/m=1/(L+1)+Lk/((L+1)m)$, and the period restriction makes
this larger than the expression in braces. The rounding in (9) costs at
most $1/m$. For a fixed positive gap below (11) and $m>k\sim Rn$, this
cost eventually vanishes uniformly; only finitely many $L<2/R$ can occur.
This proves the asymptotic no-coverage statement.

Every term in (11) is at least $\sqrt R$, because

\[
 \frac1{L+1}+\frac{LR}{2}-\sqrt R
 =\frac L2\left(\sqrt R-\frac1L\right)^2
       +\frac{L-1}{2L(L+1)}\ \ge0.                           \tag{12}
\]

The following table gives the exact minima at the four rates.

| Rate $R$ | $\beta(R)$ | Minimizing $L$ |
|---|---:|---:|
| 1/2 | 3/4 | 1 |
| 1/4 | 7/12 | 2 |
| 1/8 | 7/16 | 3 |
| 1/16 | 31/96 | 5 |

The consecutive difference is $R/2-1/((L+1)(L+2))$, so it changes sign
at the displayed minimizing integer. This also proves the minima over
all positive integers.

All four are strictly **above** the Johnson agreement density. Thus the
stronger finite occupancy bound does improve some local-to-global budgets,
but cannot make this cut method reach the open beyond-Johnson list range.
Unequal weights or combining all these lengths do not avoid the simultaneous
zero-detection witness. This result does not address shortening the message
space, affine or projective charts, or constraints using several list members
jointly.

## 5. Exact cost of external charts, including repeated cosets

A second possible repair keeps the primitive element $\gamma$ and
shifts the whole subgroup externally. Write $N=p-1=dn$, let
$J\subset\mathbb Z$ be a finite shift set, and let $c$ be the number of
residues of $J$ modulo $d$. Then

\[
 \left|\bigcup_{j\in J}\gamma^jH\right|=cn.                  \tag{13}
\]

For a consecutive set of $h$ shifts this is $n\min(h,d)$, with full
wraparound at $d$, not an upper estimate that might be improved by weighting.

Here is the exact unequal-weight version. Fix $1\le t\le n$, nonnegative
real demands $r_j$, and nonnegative site weights $w$ on the union (13).
Require

\[
 \sum_{x\in A} w(\gamma^j x)\ge r_j
       \quad\hbox{for every }j\in J
       \hbox{ and every }A\subseteq H,\ |A|=t.              \tag{14}
\]

The minimum possible total weight is exactly

\[
       \frac nt\sum_{r\in J\bmod d}\max_{j\equiv r\bmod d}r_j. \tag{15}
\]

For a fixed coset average (14) over all $t$-subsets. Each site is used in
fraction $t/n$, so that coset's total weight is at least $n/t$ times
its largest demand. The cosets are disjoint. Equality is attained by giving
every site in coset $r$ weight $\max_{j\equiv r}r_j/t$.
This proves optimality, including unequal demands and arbitrary wraparound.
It is a robust occupancy statement over all supports. Exploiting additional
algebraic restrictions on actual supports would require a new argument.

There is a matching rank obstruction to saving cosets while retaining the
paper's universal diagonal-nonvanishing step. For $1\le h\le d$, consider

\[
             e_i(X)=X^{in},\qquad 0\le i<h.
\]

Their degrees are distinct modulo $N$. For any shifts $\beta_j$, the matrix
$e_i(\beta_jX)$ has rank exactly

\[
                  \min(h,\#\{\beta_jH\}).                   \tag{16}
\]

Remove the invertible column factors $X^{in}$. The remaining rows are
$(1,\beta_j^n,\ldots,(\beta_j^n)^{h-1})$. They are equal within a coset
and form a Vandermonde on the distinct cosets. Thus any shift set guaranteed
to separate *all* degree-distinct $h$-tuples needs at least $h$ external
cosets. With equal demands (15) pays for all $hn$ sites. Consecutive
primitive shifts attain that count for $h\le d$.

Equation (16) concerns the universal degree-only lemma. It does not assert
that every such monomial tuple occurs in the special spaces built by
Yuan–Zhu. A stronger theorem about those spaces could escape this obstruction.
Changing the period without such a theorem cannot.

## 6. Testing against actual full-fibre lists

The balanced supports above are purely combinatorial. The following stronger
control uses genuine polynomial messages on **any fixed** subgroup, and
works independently of field size or characteristic.

Let $n=sh$, $k=dh$, $1\le d\le s-2$, $h\ge2$, and let $H\le F^*$
have order $n$, with generator $\theta$. Reserve the fibre of $X^h=1$.
Let $U(X)$ be the monic locator of any $h-1$ sites of that fibre. For
each $d$-subset $T\subseteq\mu_s\setminus\{1\}$, set

\[
 Q(X)=U(X)X^{dh},\qquad
 f_T(X)=U(X)\left(X^{dh}-\prod_{z\in T}(X^h-z)\right).         \tag{17}
\]

Then $\deg f_T\le(h-1)+(d-1)h=k-1$. These $\binom{s-1}{d}$ messages are
distinct and agree with the received word $Q\vert_H$ on exactly

\[
                    t=k+h-1                                \tag{18}
\]

sites consisting of the selected full fibres and the $h-1$ anchor sites. This is the
standard reserved-fibre construction, already present in
[grand-challenge-theory.md, section 4](grand-challenge-theory.md#4-the-attack-side-is-universal-dyadic-and-binding).
No novelty is claimed for its list lower bound.

The new comparison is with **every** progression chart. In generator
coordinates the full support is contained in $d+1$ residue classes modulo
$s$, with one site missing from the reserved class. Consequently every
cyclic interval of length $m=qs+r$, $0\le r<s$, has at most

\[
                   E(m)=q(d+1)+\min(d+1,r)                  \tag{19}
\]

hits. This bound is valid for every selection $T$, every anchor omission,
every interval start, and wraparound. It is also valid for every choice of
generator of $H$, since the fibres still form residue classes modulo $s$.
For a coset use its scaled generator coordinates.

**Uniform-length exclusion.** In fact take any $n\ge16,384$ divisible by
512, any field containing a subgroup of that order, and any of the four
prize rates. Set $s=512$, $h=n/s$, $d=sR$. Every message (17) has zero
detecting charts in section 4, for every subgroup generator.

Here is a proof independent of the large finite table. Put
$\rho'=R+1/s$ and $C=s\rho'(1-\rho')\le s/4=128$. Equation (19) gives
$E(m)\le\rho'm+C$: the largest excess in one incomplete period occurs
at remainder $r=d+1$. The detection excess is therefore at most
\[
 \big((L+1)\rho'-1\big)m-LRn+(L+1)C.
\]
If its coefficient of $m$ is nonpositive, use $m\ge k=Rn$ to bound it by
\[
 (L+1)(1-\rho')(s\rho'-Rn)<0,
\]
since $n>s+1/R$. If the coefficient is positive, use
$m<2n/(L+1)$ and (11) to obtain the strict upper bound
\[
 -2n\big(\beta(R)-\rho'\big)+(L+1)C
 \le -n/4+4096\le0.
\]
The four exact values of $\beta$ give $\beta(R)-R-1/512>1/8$, and every
admissible chart has $L+1<2/R\le32$. This proves the exclusion, including
the endpoint $n=16,384$. Neither asymptotic error terms nor characteristic
transfer enter it.

For $n=2^{30}$, this gives $h=2^{21}$ and $d=sR$ at each prize
rate. All $\binom{511}{d}$ messages evade **all** charts from section 4. The
following is an exact bound for the integer numerator of their detection
excess, maximized over all admissible $m,L$:

\[
     (L+1)|A\cap I_j|-Lk-m
       \ \le\ \max_{m,L}\big((L+1)E(m)-Lk-m\big)<0.          \tag{20}
\]

| Rate | Exact hits (18) | Errors | $\lfloor\log_2\binom{511}{d}\rfloor$ | Maximum in (20) |
|---|---:|---:|---:|---:|
| 1/2 | 538,968,063 | 534,773,761 | 506 | -532,676,353 |
| 1/4 | 270,532,607 | 803,209,217 | 410 | -401,604,479 |
| 1/8 | 136,314,879 | 937,426,945 | 273 | -234,356,671 |
| 1/16 | 69,206,015 | 1,004,535,809 | 168 | -125,566,943 |

The table uses no loop of length $2^{30}$. For each $L$ with a nonempty
range $k+1\le m\le\lfloor(2n-1)/(L+1)\rfloor$, write $m=qs+r$ and check
$0\le r<s$. Expression (20) is affine in $q$ for fixed $r,L$, so its
maximum occurs at one of the two integer endpoints. The endpoint checks exhaust all admissible ranges. There are 2,048, 6,144, 14,336, and 30,720
endpoint checks in the four rows. The verifier also compares this optimizer
against brute force in 24 smaller parameter cases.

In every finite field with $H$ and $q<2^{256}$, these lists exceed the
prize budget $B=\lfloor q/2^{128}\rfloor<2^{128}$, at every positive width
by repeating the scalar row. Their invisibility to (10) is independent of
that budget. The current
[review](full-prize-review.md) already has stronger failure constructions. The precise new
gain is a field-uniform, finite demonstration that this entire family of
weighted cuts cannot even detect these already known types of failure.

As a modular control, at $n=64,s=16,h=4,k=32$ the verifier constructs all
6,435 distinct messages from (17), checks their degree and exact 35-site
supports by direct polynomial evaluation, and checks every admissible chart.
The largest actual chart excess is $-18$. It repeats the complete list
verification at primes 257, 65,537, 2,013,265,921, and
18,446,744,069,414,584,321. Primality and primitive elements are verified by
recursive full-factor Lucas certificates. The
large-field conclusion comes from (17)–(20).

## 7. Reproduction, scope, and remaining gap

Run both checks from the repository root.

```sh
python3 -B scripts/probes/probe_pp26_orbit.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeOrbit.lean
```

The exact probe reports 638,972 occupancy comparisons over every support of
length 2 through 12; 3,403 weighted and mixed-length comparisons; 560 weighted
coset optima including wraparound; 124 finite-field shift-rank comparisons;
24 optimizer comparisons; the four complete 6,435-word checks; and the
production certificates above. The finite probe is a regression check on the
written arguments.

The proof methods tried here are distinct. Internal cuts lose because their
period and unchanged message dimension force (10)–(12). External cuts lose
because independent shifts occupy distinct cosets and pay the exact cost
(15)–(16). The corrected finite occupancy theorem is useful when valid local
caps are already available, but neither method supplies a stronger bound on
the unrestricted list or MCA profile of a fixed subgroup.

The open mathematical step is a local or global estimate that uses more
than the degree-only diagonal lemma and individual agreement occupancy.
Possibilities not ruled out here include controlling the special residue
spectrum of the interpolation spaces, reducing message dimension through
shared agreements, or using genuine joint constraints among candidates.
No claim about their feasibility or a conjectured prize endpoint is made.
