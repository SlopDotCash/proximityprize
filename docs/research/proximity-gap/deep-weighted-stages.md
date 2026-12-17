# Sampled folds using the December list bounds

At the BLS scalar prime, the [two-reply test](deep-flat-moments.md)
with eleven uniform field draws gives at least **173 bits overall**
at all four written list radii below. Weighting each separant stage
also gives larger radii for this modified experiment. With fifteen draws
and two replies, or eleven draws and three replies, the resulting
bounds pass $2^{-128}$ at every rate.

These are written results for the same experiment. Fix the inputs
before the common seed, accept arbitrary simultaneous replies, then use
independent uniform folding coefficients, with an optional constant row.
Require the chosen polynomial, replies and full chosen support to lift
together. The bounds allow every finite positive interleaving width on
every injective grid. The linear checks must be enforced. These
calculations leave ordinary MCA and ordinary list thresholds unchanged.

## Which list sizes transfer

Here $q$ is the BLS scalar prime, $n=2^{30}$ and $k$ is the dimension.
Every entry is a closed number of safe errors. The first column of
numbers identifies the [earlier benchmark](pinned-list-floors.md)
used by the original projections. The other two columns refer to the
[December 17 snapshot](https://github.com/SlopDotCash/proximityprize/tree/4685d58e1f5e59bad1c1fc4b6477c784fc884d6f).
The written results are linked individually.

| Rate | Original pinned | Lean at snapshot | Written |
|---|---:|---:|---:|
| $1/2$ | 347,262,783 | 347,782,881 | [351,459,876](https://github.com/SlopDotCash/proximityprize/blob/4685d58e1f5e59bad1c1fc4b6477c784fc884d6f/docs/research/proximity-gap/switching-contact.md) |
| $1/4$ | 594,075,856 | 594,662,865 | [599,662,224](pp26-sharp.md) |
| $1/8$ | 756,446,318 | 757,021,938 | [763,069,705](pp26-signedeighth.md) |
| $1/16$ | 862,745,373 | 863,267,038 | [869,444,371](tilted-sixteenth.md) |

The snapshot's [tapered profiles](https://github.com/SlopDotCash/proximityprize/blob/4685d58e1f5e59bad1c1fc4b6477c784fc884d6f/docs/research/proximity-gap/graded-list-layers.md)
supply the two higher-rate Lean results and arithmetic replays through
757,026,030 and 863,270,442 errors at the two lower rates. The latter
Lean entries use the [constant ceilings](weighted-list-profiles.md).
The half-rate written result is 1,052 errors beyond the earlier
joint-boundary comparison still shown in the snapshot's README.

For the written profiles the following list caps $L$ suffice.
At half rate the published bound is $\lfloor q/2^{128}\rfloor$.
The smaller charge on a residual factor of an overflowing list does
not bound the full list by itself. For the other three profiles the
cited proofs give an explicit total charge. The last columns give
sufficient seed sizes using those caps.

| Rate | $L$ | Three replies | Two replies |
|---|---:|---|---|
| $1/2$ | 154095187621958656428822154526901524485 | 4 draws + 89 bits | 10 draws + 29 bits |
| $1/4$ | 154023412224411058775681354230021077995 | 4 draws | 6 draws + 95 bits |
| $1/8$ | 151277744018538936361238255086287667439 | 4 draws | 6 draws + 86 bits |
| $1/16$ | 152564672333019070050966642745929552394 | 4 draws | 6 draws + 84 bits |

Draws are independent uniform field samples before the folding
challenge. Exact sampling may use rejection. The lower three rows
use the [quartic](deep-quartic-projection.md) and
[paired](deep-paired-projection.md) estimates directly.
At half rate neither original estimate has enough slack. To see
the issue, set $A=n-e$, $D_j=n((n-k+1)/(A-k+1))^{j-1}$ and
$R=(q-1)^2/(2^{128}q)$. Even the nominal joint probability $q^{-4}$
in the paired estimate would need $1\le ((R-D_2)/L)^4$. This
inequality fails with the whole budget.

Two alternatives work uniformly, also using only the whole budget
for the Lean and tapered profiles.

* With **three replies**, retain all three coordinates of the
  intermediate map $\Psi$ from the [two-cover proof](deep-paired-projection.md#two-zero-triples),
  omitting the two random mask entries. For a fixed message plane,
  $q^4p_2\le k((3k/2)^2+1)/2^a$. Taking the independent scalar
  from $a=89,86,83,80$ bits respectively makes this at most
  $((R-D_2)/L)^4$. Thus the four-witness estimate gives the result.
* With **two replies**, take the [normalized sextic test](deep-flat-moments.md#one-explicit-family-of-maps)
  at moment rank three. Draw five full coordinates for the point
  and use $a=29,28,27,26$ bits respectively for the last coordinate.
  The form uses five further field draws. The joint probability is
  at most $q^{-6}+(k-1)/(q^5 2^a)$. The five-witness estimate gives
  the result. With all eleven draws uniform, it gives at least 173
  bits overall or 147 bits over the folding coefficients for every
  reply outside seed probability $2^{-129}$.

## Larger radii from weighted stages

The following counts use a separate list proof with a larger budget
inside the sampled bound. The first two columns of numbers give at
least 128 bits overall. The third gives at least 130 bits overall
and at least 128 bits over the folding coefficients for every reply
outside seed probability $2^{-129}$.

| Rate | 15 draws, 2 replies | 11 draws, 3 replies | 127 draws, 2 replies |
|---|---:|---:|---:|
| $1/2$ | 355,073,562 | 358,034,799 | 363,809,575 |
| $1/4$ | 605,467,933 | 609,614,607 | 617,298,668 |
| $1/8$ | 768,067,154 | 772,265,704 | 779,951,703 |
| $1/16$ | 872,540,353 | 876,266,778 | 883,356,610 |

Use the [Taylor blocks](deep-flat-moments.md#larger-radii-and-the-source-of-their-list-caps)
of order $r$, multiplicity $m$, derivative-index ceiling $W$ and
total jet degree ceiling $V$. The positive surplus gives a nonzero
differential polynomial vanishing on every candidate. The calculation uses the
[weighted regular price](weighted-pinned-taylor.md#the-regular-price-over-arbitrary-fields)
at **every** stage of the [separant chain](../../../ArkLib/Data/Polynomial/Differential/SeparantChain.lean).
This allows a singular solution at one stage to be counted at its
own first regular stage. No regularity assumption on the initial
solutions is needed.

For clarity, successively take the partial derivative in the highest
active jet. In characteristic greater than $V$ each such derivative
is nonzero and the total jet degree drops by at least one. The
terminal polynomial involves no jet and is nonzero, so a message
solving the initial equation stops solving at some step. At the
preceding step it is a regular solution. Group candidates by that
step. The active jet index can only decrease or stay constant.

Write $B=kn/A$. For the stage after $a$ differentiations still at
order $r$ the ceilings are $V-a,W-ra$. Indeed a surviving term
has lost one copy of the last jet per differentiation.
Consequently $0\le a<\min(V,\lfloor W/r\rfloor)$.
For a slope $b\in\{1,\ldots,7\}$ put
$$
 J_a=V-a+b(W-ra),\quad C_a=b+2(J_a-1-br),
 \qquad M_b=\prod_{i=0}^{r}(1+bi).
$$
The [regular count](../../../ArkLib/Research/ProximityGap/Frontier/WeightedPinnedCount.lean)
with intercept one charges at most $J_a(BC_a)^r/M_b$ whenever
$M_b\le BC_a$. We have $J_a\ge1+br$, so the loss is nonnegative
and the cost and weight guards hold. All jet weights and binomial
indices are less than $q$. The replay chooses the least admissible
price separately for each $a$.

An order $i<r$ stage retains the original ceilings. Set $J=V+W$
and use slope one. Its cost parameter is at most $2J$, and the
lift multiplicity $(i+1)!$ is at most $r!\le B$. Thus its price
is bounded by $J(2BJ)^{r-1}/r!$, since
$(2BJ)^i/(i+1)!$ increases up to $r-1$. There are at most $V$
such stages. A valid scalar list cap is therefore
$$
 L=\left\lceil
 \frac{VJ(2BJ)^{r-1}}{r!}
 +\sum_{a=0}^{\min(V,\lfloor W/r\rfloor)-1}
 \min_{\substack{1\le b\le7\\ M_b\le BC_a}}
 \frac{J_a(BC_a)^r}{M_b}\right\rceil .
$$

Use the [flat moment](deep-flat-moments.md#the-moment) at ranks
$j=4,2,32$ respectively for the three columns of the table. With
$b'$ outputs the extension degree is $s=b'j$, the point uses $s$
uniform coordinates and the normalized form uses $s-1$ more.
For three outputs apply that form to $f(z),Tf(z),T^2 f(z)$.
The same joint estimate $p_j\le q^{-s}+(k-1)/q^s$ holds since
$1,T,T^2$ are independent in the sextic extension. Indeed each
nonzero base-field relation on those shifts of a fixed independent
message family gives a nonzero polynomial over the extension of
degree below $k$. The original double count of relations applies.
Interleaving only requires the scalar list caps before projection.

Here are the actual parameters. The final column bounds $L$ strictly
by $2^c$. The first four rows refer to the first column of results,
the next four to the second, and the last four to the third.

| Rate | $r$ | $m$ | $W$ | $V$ | $c$ |
|---|---:|---:|---:|---:|---:|
| 1/2 | 5 | 480 | 412 | 634 | 206 |
| 1/4 | 5 | 480 | 545 | 836 | 207 |
| 1/8 | 5 | 480 | 651 | 1,093 | 207 |
| 1/16 | 5 | 480 | 747 | 1,439 | 207 |
| 1/2 | 6 | 480 | 476 | 630 | 244 |
| 1/4 | 6 | 480 | 623 | 828 | 245 |
| 1/8 | 6 | 480 | 744 | 1,078 | 245 |
| 1/16 | 6 | 480 | 853 | 1,412 | 245 |
| 1/2 | 8 | 1,600 | 2,033 | 2,076 | 338 |
| 1/4 | 8 | 1,600 | 2,622 | 2,712 | 339 |
| 1/8 | 9 | 240 | 505 | 525 | 347 |
| 1/16 | 9 | 240 | 583 | 680 | 347 |

## Replay and limits

~~~sh
python3 -B scripts/probes/probe_deep_weighted_stages.py --recount
~~~

The [verifier](../../../scripts/probes/probe_deep_weighted_stages.py)
accepts the original list caps as inputs. The flag recomputes all
twelve new Taylor rank counts and both monomial sums per profile.
Without it the replay uses the stored counts. It tests the width,
surplus, failure of this surplus at one fewer hit, regular-price
guards, joint probabilities, mask arithmetic and short examples.
The new stage summation and protocol application are written. This
is a reference test of linear measurements, with no production
prover timings or point-opening implementation.
