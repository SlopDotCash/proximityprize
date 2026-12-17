# Six operational list floors from coupled degree exchanges

For length $n=2^{30}$ and tolerance $2^{-128}$, the six explicit
profiles below improve the Lean staircase list bounds. The statement
concerns the actual `RankReview.listAnswer` on each supplied smooth
prime-field domain, for every positive interleaving width. It does not
identify the exact first failure.

| Rate | First failure at least, $P_{\rm BLS}\le p<2^{255}$ | Gain | First failure at least, $2^{255}\le p<2^{256}$ | Gain |
|---|---:|---:|---:|---:|
| $1/4$ | 591,291,769 | 467 | 591,367,086 | 320 |
| $1/8$ | 753,993,260 | 304 | 754,062,350 | 123 |
| $1/16$ | 860,761,411 | 62 | 860,825,294 | 181 |

A first-failure floor $f$ means that every closed list ball through
$f-1$ errors has at most $\lfloor p/2^{128}\rfloor$ codewords.
The BLS rows actually hold for every prime $p\ge P_{\rm BLS}$. The
second group supplies the stronger bound once $p\ge2^{255}$.
The scalar and interleaved safety statements require only an injected
domain. Smoothness and $p<2^{256}$ enter the operational bracket through
the existing failure witnesses.

The written fourth-order results at [quarter rate](grade-refund-quarter.md),
[eighth rate](hermite-eighth.md), and [sixteenth rate](tilted-sixteenth.md)
already give larger written floors. The named primes P1 and P2 are below
the field floors here. Their list budgets and the
[symmetric-contact bounds](split-contact-weights.md) are unchanged.
Half rate and MCA are outside this result.

## The exchange and its proof

Use the proved [staircase construction](staircase-lists.md). Set
$D=k-1$ and write a jet monomial as $Y_0^bY_1^iY_2^jY_3^a$,
with $x=i+j+a$ and $t=b+x$. Keep

$$
i+2j+3a\le W,\qquad t\le H(a),
$$

where $H$ is nonincreasing, $H(0)=v$, and $c=\lfloor W/3\rfloor$.
The coefficient width is $mA-Dt>0$. For each fixed $a$ let

$$
q_a=\#\{(i,j):i+2j\le W-3a\},\quad
s_a=\sum_{i,j}(i+j+a),\quad
u_a=\sum_{i,j}\binom{i+j+a}{2}.
$$

Then the source dimension is exactly

$$
S=mA\sum_a[q_a(H(a)+1)-s_a]
 -D\sum_a\left[q_a\binom{H(a)+1}{2}-u_a\right].
$$

Increasing one height from $h$ to $h+1$ adds exactly
$q_a[mA-D(h+1)]$ columns, provided the height remains at least $W$.
Its third-order charge changes by
$P_3[G_3(h+1-a)-G_3(h-a)]$, where

$$
P_r=\prod_{j=1}^r\frac{n-k+j}{A-k+j},\qquad
G_r(t)=t(1+2k(t-1)_+)^r.
$$

Exchange several height levels between slices, restoring the
nonincreasing condition. This trades coefficient columns against
separant cost more finely than moving a common cap. The last slice
has no separate third-order stage, but its height is still bounded
by all preceding ceilings. It is set equal to $H(c-1)$.
The complete charge remains the proved expression

$$
P_3\sum_{a=0}^{c-1}G_3(H(a)-a)+P_2\sum_{t=0}^vG_2(t).
$$

For example, the BLS quarter-rate profile changes just the tail
$H(23),\ldots,H(26)$ from $(169,163,151,151)$ to
$(167,164,154,154)$. The contact order, derivative weight, maximum
degree and rectangular local rank remain $(100,79,179,40700214)$.
The coupled move gains 467 safe errors. A single-level exchange was
insufficient to improve the BLS sixteenth-rate row; coupled moves
produce the 62-error gain.

No subtraction of two rank upper bounds is used. Every local matrix
is still bounded by the containing rectangular matrix, and the
kernel constructs the interpolation certificate from $S>nR$.
`StaircaseLists.certificate` checks the inverse staircase and its
actual columns. `close_list_le_cost` applies the separant-chain
count to the actual close-polynomial set, including the lower-order
and terminal contributions. `OutputSound.all_width` then proves
safety at every width by the rational-function scalar reduction.
Thus the new statements assume no unproved local geometry, mark
allocation, separant regularity, or bound on exceptional components.
The only new inputs are explicit natural numbers and functions,
all discharged in Lean.

## Exact checks and stopping points

Rows are ordered by the three BLS profiles, then the three upper-range
profiles. All dimensions and surpluses below are integers.

| Row | $A$ | $(m,W,v)$ | Rank bound $R$ | Source count $S$ | $S-nR$ |
|---|---:|---|---:|---:|---:|
| BLS quarter | 482450056 | (100,79,179) | 40700214 | 43701522217108215 | 199557879 |
| BLS eighth | 319748565 | (97,95,230) | 58989066 | 63339027634717880 | 311821496 |
| BLS sixteenth | 212980414 | (93,110,294) | 76655870 | 82308613872672762 | 198565882 |
| Upper quarter | 482374739 | (102,81,182) | 45362072 | 48707153939958591 | 10259263 |
| Upper eighth | 319679475 | (99,97,235) | 65212266 | 70021137757610295 | 315597111 |
| Upper sixteenth | 212916531 | (96,113,302) | 88398180 | 94916823708392892 | 676912572 |

The budget is exactly
$154095187621958656428822154526901524485$ in the BLS rows and
$170141183460469231731687303715884105728$ in the upper rows.
The verifier compares exact fractions and independently clears the
positive denominators. It counts source monomials directly and by
slice moments, and recomputes the rectangular rank by individual
zero-slot exponents. It also checks every inverse-staircase entry.

At $A-1$ the source deficits relative to $nR$ are respectively
23,577,321; 168,218,506; 720,133,595; 238,321,061; 214,473,639;
and 374,566,788. `predecessor_source` checks these fixed-support
failures in Lean. They do not assert that any true list overflows,
or that the chosen supports are optimal among other profiles.

## Reproduction

[Lean source](../../../ArkLib/Research/ProximityGap/Frontier/LowerRateExchange.lean)
and [independent integer replay](../../../scripts/probes/lower_rate_exchange.py)

```sh
python3 -B scripts/probes/lower_rate_exchange.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LowerRateExchange.lean
```

If the existing import is absent, build it first with
`./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket`.
Do not rerun the cache or warm-up scripts. The optional
`--search N` argument performs up to $N$ rounds of exact local
height exchanges per row. Search has no claim of global optimality.

`LowerRateExchange.bracket` bounds the operational answer.
`production` proves safety on every injective domain. The six axiom
audits also cover the source counts and the fixed-profile stopping points.
The search with `--search 1` found no further move in that neighborhood.
