# Scalar list budgets on every smooth length

Write $Q=2^{128}$ and $B=\lfloor q/Q\rfloor$ for a finite field of size $q$.
At each of the four prize dimensions, on any smooth domain, the list
budget passes at width $m>0$ if and only if it passes for the scalar code,
at the same real radius, provided

$$
                 q\le 2^{340\cdot 2^{120}}=2^{(85/64)Q}.
$$

The field may be an extension field. This increases the exponent in the
[earlier smooth bound](scalar-projection-list.md#3-a-stronger-field-bound-on-smooth-domains)
by $32.8125\%$. It leaves the value of the scalar threshold open.
In particular the [existing small-field projection](interleaved-list-projection.md)
already handled the named primes. The gain here is in the range of the
general statement.

The [all-rate proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothWidthAllRates.lean)
includes equality of the operational first-failure answers for any two
positive widths. The assertion compares crossing the budget. It does
not require equality of list sizes.

## How the two radius ranges meet

Let $n=sh$, $k=js$, $h$ a power of two, $s,j>0$ and $j+2\le h$.
The [quotient test](../../../ArkLib/Research/ProximityGap/Frontier/SmoothWidthBudget.lean)
works at every radius if

$$
 h-j-2\le 4Q,\qquad hB<\binom{h-1}{j+1}.
$$

Set $E=(h-j-2)s$. The minimum distance $D$ is $E+2s+1$.
Because the domain is injective, $E\le n\le q$. Hence
$$
 (B+1)E \le 4qs+q < q\cdot 2(D-E).
$$
This is the [erased-error test](scalar-projection-list.md#1-counting-erased-errors)
for the radius range $n\delta<E+1$. At $E+1$ errors the
[reserved-fiber product construction](../../../ArkLib/Research/ProximityGap/Frontier/SmoothReservedProductList.lean)
already gives more than $B$ words in a scalar ball. Repeating the
scalar row preserves every agreement. These two ranges cover the
closed-ball boundary, including the equality case.

## One finite calculation covers the four rates

If $n<2^{130}$, use the existing length or redundancy criterion.
Otherwise smoothness gives $2^{130}\mid n$. Take $h=2^{130}$ and
$j=h/a$ for $a\in\{2,4,8,16\}$. Put $b=2^{120}-1$. A block of
1,024 sites offers at least $2^{341}$ ways to choose 64 sites.
Independent choices on $b$ disjoint blocks, followed by monotonicity
toward the middle of Pascal's triangle, give
$$
 \binom{h-1}{j+1}\ \ge\ \binom{1024b}{64b}
 \ \ge\ \binom{1024}{64}^b \ \ge\ 2^{341b}>4q\ge hB.
$$
Here $64b\le j+1$ and $64b+j+1\le h-1$, which also covers the
half-rate index just beyond the middle. The
[Lean binomial proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothWidthBlocks.lean)
uses Vandermonde's identity and kernel evaluation of the one block.
It only compares exponents at the final scale.

For fields outside this bound the exact binomial test can still apply.
At $k+1$ agreements there is also a [written argument for all field sizes](scalar-projection-list.md#4-every-field-at-one-extra-agreement).
At larger agreement counts, [short annihilators](short-apolar-lists.md)
exclude a further class of potential witnesses under their own field
and budget hypotheses.
