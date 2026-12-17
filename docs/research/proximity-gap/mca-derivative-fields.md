# Two field-specific MCA ceilings from existing derivative exclusions

At length $2^{30}$, dimension $2^{29}$ and tolerance $2^{-128}$ the following first-failure upper bounds hold on every smooth coset and at every positive width. They combine a derivative separation calculation originally used on the list side with the two-pole MCA count. These primes need no exceptional-prime proviso.

| Prime | Shifts per pole | Gain | Failure by |
|---|---:|---:|---:|
| $65497\cdot2^{240}+1$ | 3773 | 1111 | **520,092,586** |
| $118897\cdot2^{238}+1$ | 1713 | 2448 | **520,091,249** |

## The input that transfers

In [the two-pole proof](mca-pole-derivative.md), all occupancy counts, sign changes, phase reindexing, formal derivative equalities and the charge tail are independent of the prime. The needed separation at a given generator is that no nonzero member of $H_0=\sum_{j=1}^{127}\mathbb Z v_j$ with squared Euclidean norm at most 128 maps to zero under $v_j\mapsto(1+z^j)/(1-z^j)$. Here odd $v_j$ are unit coordinate vectors and $2v_j=v_{j/2}-v_{128-j/2}$ at even indices. Two formal vectors in the charge cutoff have half-difference in $H_0$ of squared norm at most 128 since the equal siblings and singleton root place them in one coset modulo $2H_0$.

For each prime above take $z=3^{(p-1)/256}$. This is **exactly** the exclusion in the verification section of [the quotient calculation](quotient-escape.md). In the [verifier](../../../scripts/probes/fourth_order_lists/quotient_escape.py), the function `derivative` takes the row Hermite span of $64v_j$ and checks the projection to the 64 odd cotangents. It then excludes nonzero evaluation-kernel vectors for scale $64^2$ and radius squared 128. The recorded enumerations visit 27,976,441 and 43,559,808 nodes respectively. No assumption on the root used to describe a particular coset is needed, since the quotient subgroup can always be indexed by this $z$.

Consequently the same two-pole construction provides a common phase with combined tagged evaluation cardinality at least
$$
 M=\left\lceil(3N_7-E_7-2T_0)/512\right\rceil
 =90140802657788561460829600967711568.
$$
The census inputs $N_7,E_7$ and charge loss $T_0$ are those of the cited two-pole proof. The affine slopes at both poles are nonzero since the locators avoid those poles.

## Exact arithmetic

Use exactly $M$ tagged evaluations, put $m=2^{22}$ and $B=\lfloor p/2^{128}\rfloor$. Take $r=\lfloor B/M\rfloor+1$ translates per pole and $g=\lfloor m/r\rfloor$ sites per translate. They fit disjointly since $rg\le m$ and $(2r-1)M^2<p$. Thus one received pair supplies $rM>B$ bad scalars on $132m-1+g$ sites, as claimed. Run `python3 -B scripts/probes/probe_mca_derivative_fields.py` for the primality and integer checks. The two original derivative-lattice and census verifiers are inputs to this written deduction. Those large enumerations were not repeated here.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaShiftPacking.lean)
checks the shifts from the two sets of values with total size $M$.
To add a translate of $A$ to an occupied set $U$, avoid the differences
$U-A$. There are at most $|U||A|$ forbidden shifts. Even when adding
the last translate this is at most $rM^2$, since the two sets at each
step have combined size $M$. Lean checks this sharper space requirement,
the census arithmetic and the two field budgets. The lattice exclusion,
the census itself and the conversion to the folded receiver are written
or computational inputs. Neither row replaces the uniform bound.
