# Two batches of samples at the pinned list radii

At the BLS scalar prime, **one sample followed by two fresh samples**
gives an error bound of at most $2^{-136}$ for a single scalar fold at all four
[pinned list radii](pinned-list-floors.md). The first replies must arrive
before the second batch is drawn. Sending all three samples together loses
the pair-counting gain. The single-batch estimate below then misses
$2^{-128}$ at every rate.

The result concerns a modified check with two fixed received words. It
bounds the **overall probability** over both batches and the final
challenge. It gives no per-round guarantee, no full protocol error bound
and no improvement to either prize threshold. The calculation combines
published counting arguments with the repository's list bounds. The
derivation is written and the arithmetic is reproducible in Python.

The [multi-input result](deep-batch-directions.md) generalizes the
argument and separates fresh sampling from adaptive reuse. For a different
linear map, [three simultaneous outputs](deep-linear-checks.md) suffice.

## Inputs and results

Use a scalar Reed–Solomon code on any injective grid of length $n=2^{30}$
over the field of size $q=P_{\rm BLS}$. At $e$ errors, take the list cap
$L$ from the rate-specific `sound` and `guard_bls` results via
[OutputSound.scalar](../../../ArkLib/Research/ProximityGap/Frontier/PinnedCappedList.lean).
The probe imports the corresponding integers from the
[pinned replay](../../../scripts/probes/replay_pinned_list_floors.py).

Each number in the last four columns is the largest whole $b$ for which
the indicated bound is at most $2^{-b}$. It measures the strength of the
bound. A smaller value does not prove a failure of the protocol.

| Rate | Errors $e$ | Univariate, 3 together | Univariate, 1+2 | Multilinear, 3 together | Multilinear, 1+2 |
|---|---:|---:|---:|---:|---:|
| 1/2 | 347,262,783 | 99 | 136 | 123 | 164 |
| 1/4 | 594,075,856 | 100 | 137 | 123 | 164 |
| 1/8 | 756,446,318 | 101 | 138 | 123 | 164 |
| 1/16 | 862,745,373 | 102 | 140 | 123 | 164 |

An evaluation is a linear map of the $k$ message coordinates. For a
nonzero message, let $x$ bound its probability of evaluating to zero.
Use $x=(k-1)/q$ for a univariate polynomial at a uniform field element
or $x=(\log_2 k)/q$ for the multilinear extension of the message at a
uniform point of $\mathbb F_q^{\log_2 k}$. Each $k$ is a power of two.
Samples are independent, with replacement, over the entire specified
space. A multilinear sample uses more random field elements.
See [BEEP, Lemmas 2.5 and 2.8](https://opencryptology.org/2026/2930.pdf#page=11)
and [DEEP Revisited, equation (1)](https://opencryptology.org/2026/3053.pdf#page=5).

## Event and sampling order

Fix words $u,v$ before any samples. After each batch the prover gives a
pair of field elements per sample. Draw $a$ uniformly from the field
only after all replies. Count a bad event if some codeword $h$ satisfies
all three conditions.

1. It agrees with $u+av$ on a set $S$ of at least $n-e$ sites.
2. The words $u,v$ have no pair of codewords agreeing with them on that
   same $S$.
3. For each sample, the evaluation of $h$ equals the first reply plus
   $a$ times the second.

This is the event of [BEEP, Definitions 3.1–3.3](https://opencryptology.org/2026/2930.pdf#page=13)
with weights $(1,a)$. Ordinary MCA omits condition 3. All bounds here
allow replies to depend on samples already revealed.

## A direct use of BEEP

For $m$ samples together and an integer $e+2\le t\le q$,
[BEEP, Theorem 3.4](https://opencryptology.org/2026/2930.pdf#page=14)
bounds the probability of at least $t$ bad challenges, even maximizing
over replies. On the remaining seeds at most $t-1$ challenges are bad.
The resulting overall bound is

$$
\frac{t-1}{q}+\frac{(qL)^3x^m}{t(t-1)(t-e-1)}.
$$

For univariate samples the smallest $m$ passing $2^{-128}$ in this
expression is six at $t=e+2$, and four at $t=\lfloor q/2^{129}\rfloor$,
for each row. The latter choice spends about half the allowed error on
the final challenge. The probe checks the preceding $m$ at both fixed
thresholds. These are sufficient counts under a particular estimate.

## Combining the two counts

Use the first-batch collision argument of
[DEEP Revisited, equation (5)](https://opencryptology.org/2026/3053.pdf#page=6)
and the triple count of
[BEEP, Lemmas 3.7–3.10](https://opencryptology.org/2026/2930.pdf#page=15).
The following derivation works directly with the event above. This
matters because [DEEP Revisited, Section 2](https://opencryptology.org/2026/3053.pdf#page=5)
requires $A-\eta n>(1-\delta)n$. Setting $A=n-e$, $\eta=0$ and
$\delta=e/n$ would miss that strict condition.

For each $a$, start with the list at $u+av$. After one sample and its
replies, let $S_a$ be the sublist consistent with the replies. Let $X_a$
count ordered pairs of distinct members of the original list that collide
on this sample. Then

$$
|S_a|(|S_a|-1)\le X_a,\qquad \mathbb E X_a\le L^2 x.
$$

This holds for any first replies since all survivors share an evaluation.
Writing $M=q^{-1}\sum_a|S_a|$, concavity of the square root yields
$\mathbb E M\le 1+L\sqrt{x}$.

Fix this first transcript. For the two fresh samples, let $B$ count the
bad challenges after the second replies. Select one witness for each
bad challenge. At most $e+1$ selected points $(a,h)$ can lie on a line
$h=F+aG$. Indeed, fix one on the line. Every other point needs a site in
its witness set where $(F,G)$ fails to match $(u,v)$. Each such site can
satisfy the combined equality for only one challenge, so the sites are
distinct and all lie outside the fixed witness set.

Consequently at least $(B-e-1)_+^3$ ordered triples of selected points
are noncollinear. For $B>e+1$, choose an ordered pair in $B(B-1)$ ways
and then one of at least $B-e-1$ points off its line. Each such triple
has a nonzero codeword

$$
(a_3-a_1)(h_2-h_1)-(a_2-a_1)(h_3-h_1)
$$

that evaluates to zero on both fresh samples by linearity. Among all
$(qM)^3$ candidate triples fixed before the second batch, each with
nonzero difference passes these two tests with probability at most $x^2$.
Counting all passing triples accommodates the choice of replies after
the samples. Thus the conditional expectation of $(B-e-1)_+^3$ is at
most $(qM)^3x^2$. Apply concavity of the cube root, then average over
the first batch. Compare [DEEP Revisited, Lemma 3.3](https://opencryptology.org/2026/3053.pdf#page=7).

$$
\Pr[\text{bad}]=\mathbb E[B/q]
\le \frac{e+1}{q}+(1+L\sqrt{x})x^{2/3}.
$$

With all three samples together, start with $M\le L$ and replace $x^2$
by $x^3$ in the triple count. This gives $(e+1)/q+Lx$ for the comparison
in the table.

## Reproduce

Run the [probe](../../../scripts/probes/probe_deep_list_budget.py) from the repository root.

```sh
python3 -B scripts/probes/probe_deep_list_budget.py
```

The probe uses exact rationals. For a positive residual target $r$ after
subtracting $(e+1)/q$, it cubes the split comparison and sets $y=L^2x$.
Both $D=r^3/x^2-1-3y\ge 0$ and $D^2\ge y(3+y)^2$ must hold. This keeps
the sign check when squaring and avoids rounding near a bit boundary.
