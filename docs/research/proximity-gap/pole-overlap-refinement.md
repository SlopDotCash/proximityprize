# Removing a counted overlap improves both eighth-rate ceilings

At length $n=2^{30}$, dimension $k=2^{27}$ and tolerance $2^{-128}$,
the following written constructions work on every smooth coset over each named
field, at every positive interleaving width:

| Field | Errors | Distinct messages, at least | Budget | Excess |
|---|---:|---:|---:|---:|
| P1 | **918,552,540** | **1,075,633,622** | 1,073,741,824 | 1,891,798 |
| P2 | **918,552,565** | **2,153,832,253** | 2,147,483,648 | 6,348,605 |

Both ceilings improve the [third-fibre construction](quarter-fibre-reserve.md)
by **one error**. The primes are
$365375409332725729550921208179070755120141565953$ and
$730750818665451459101842416358141509841924915201$.
These are upper bounds on the first failing list error count. No matching safety
bound, exact threshold, MCA result, or BLS-to-256-bit result follows.

The construction and production census are written and executable, **not an
end-to-end Lean existence theorem**. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PoleOverlapRefinement.lean)
checks the overlap inequality and endpoint arithmetic. The earlier
`QuarterFibreReserve.third_fibre_list` supplies the semantic lift given its
explicit finite quotient-family hypotheses. The external counts are not imported
as axioms or evaluated by the kernel.

## One change to the selection

Use exactly the quotient locators, received-word formula and third reserved fibre
of the preceding construction. Put $h=2^{22}$. The two serving fibres each have
$h$ available positions, while $h-1$ common zeros occupy the fourth-root fibre.
Every selected message has the same baseline $37h-1$ agreements.

Keep the earlier notation: $C=\sum|\Delta_i|$ is the opposite-label cost and
$c=\sum|a_i-b_i|$ is the pole-pattern cost. These are different statistics.
Let $A$ consist of the selected opposite classes with $C\le6$, after excluding
exponent 64. Previously the pole selection required $C\ge7$, so the two families
were disjoint. Here let $B$ consist of selected **complete** pole classes with
$c\le16$, with no restriction on $C$. Let $E$ be every support with $c\le16$.
Then $B\subseteq E$, and

$$|A\cup B|\ge |A|-|A\cap E|+|B|.$$

We subtract all of $A\cap E$, including supports absent from the selected pole
classes. Thus the calculation uses an upper bound on the actual selected overlap;
it does not assume that every low-cost pole class was chosen. The two populations
$A\setminus E$ and $B$ are disjoint and give the stated list lower bound.

All selected pole supports avoid both oriented roots because $c<36$, by the
root-avoidance argument in the earlier note. They therefore avoid the common-zero
fibre as required. No equality or inequality between distinct evaluated field
labels is presumed. Equal values may receive separate allocations.

Use full normalized phase $e=0$ for P1 and $e=1$ for P2. An opposite class's
coarse population $w$ counts its four compatible full phases. As before, select
whole coarse classes and then retain the specified full phase. A pole population
$v$ counts a complete symbolic pattern at the specified full phase.

| Field | Gain $g$ | Opposite cutoff | Classes $K$ | $\lvert A\rvert$ | $\lvert A\cap E\rvert$ | Pole cutoff | Patterns $J$ | $\lvert B\rvert$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| P1 | 37 | $w>17,952$ | 113,316 | 848,495,110 | 2,660,278 | $v>1,070$ | 111,137 | 229,798,790 |
| P2 | 12 | $w>12,646$ | 349,504 | 1,735,237,635 | 4,225,686 | $v>632$ | 347,852 | 422,820,304 |

In each row $Kg\le h$ and $Jg\le h$. The received word allocates $g$ positions
per class in its serving fibre. Distinct supports still give distinct locators,
quotients and evaluated messages. Their errors are at most
$n-(37h-1+g)$. Rescaling the input and repeating the scalar coordinate handle
all smooth cosets and all positive widths.

## Counting the intersection

The opposite-class recurrence is the same grouped recurrence as in
`quarter_fibre_reserve.py`. Its grouping key remains the entire coarse state
table and the opposite cost. For each table row, retain an additional polynomial

$$P(X,Z)=\sum_T X^{c(T)}Z^{q(T)}\pmod{X^{17},Z^4-1},$$

where $q$ is the fine phase above the residue modulo 32. Coefficients are summed
across every symbolic label in the group. They are not assumed equal within a
group. Unique decomposition into the local bits and two ordered child supports
makes the updates bilinear, so multiplying the aggregated marks is exact.

At a join, multiply the child polynomials, add $|a-b|$ to the cost, and transform
the fine phase by $q\mapsto b-q\pmod4$, where $b$ is the integer carry in the
coarse phase formula. The local cost is nonnegative, so truncating above sixteen
cannot discard a support that later returns to the counted range. A separate
four-phase mark retains the full population, without truncating the cost.
At the root, sum the cost-zero-through-sixteen coefficients at fine phase zero.

The implementation packs coefficients into 64-bit integer digits, with eight
phase slots per cost before folding modulo four. Every intermediate unbounded
coarse count times its group multiplicity is checked to be below $2^{64}$.
The root products are checked as well. Since all coefficients are nonnegative
and bounded by those independent coarse populations, no digit carry can cross
a coefficient boundary. No floating-point transform is used.

Two independent production checks accompany the calculation. The complete
opposite histogram matches every bin through its recorded hash from the earlier
recurrence. Independently grouping by pole patterns, the difference between the
unrestricted census and its $C\ge7$ part gives total low-cost masses
**35,098,438** and **37,011,288**. These exactly equal the totals from the new
opposite-label marks, before selection.

## Replay and scope

Run the following commands from the repository root.
```sh
python3 -B scripts/probes/pole_overlap_refinement.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PoleOverlapRefinement.lean
```

The verifier reads no stored census files. It uses a 12 GiB address-space cap.
Its controls compare 84 packed convolutions with explicit coefficient arithmetic,
324 small joint censuses with direct support enumeration, and eight physical
words of length 8,192 in the two literal named fields. `--controls` runs these
checks without the production census. Every public Lean theorem has an axiom
print, using only `propext`, `Classical.choice` and `Quot.sound`.

The earlier exact-phase, disjoint-prefix refinement remains insufficient at
P1 gain 37 by 1,377,966 messages. The present construction succeeds by changing
which pole supports are counted and explicitly paying for their overlap. It
makes no optimality claim about allocations, field-value mergers, other centres,
or the unrestricted list threshold.


[Product corrections](pole-product-correction.md) identify more symbolic
labels locally. The [two-chart obstructions](two-chart-integer-rigidity.md)
explain the limits of two possible refinements. Neither changes the counts
above.
