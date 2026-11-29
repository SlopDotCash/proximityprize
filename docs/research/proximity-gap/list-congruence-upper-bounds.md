# Quotient-congruence upper bounds on the first failing list-decoding error count

This note records upper bounds on the first failing error count of the list-decoding benchmark on smooth order-$2^{30}$ domains. Each bound exhibits one closed Hamming ball that contains more Reed–Solomon codewords than the budget $\lfloor p/2^{128}\rfloor$, so the largest safe error count is strictly below the stated value. The bounds hold at every positive interleaving width $m \ge 1$. They say nothing about the safe side of the intervals: the current lower endpoints in [`full-prize-review.md`](full-prize-review.md) (`707,327,427` and `709,206,475` at rate $1/8$, `540,145,825` and `549,755,814` at rate $1/4$) are untouched.

## Verification tiers

The three parts of this note have different standing. Read the tier before quoting a number.

| Part | Content | Standing |
| --- | --- | --- |
| §1 | Rate $1/8$: `920,649,729` and `921,814,814` errors | **Kernel-checked (2026-11-29).** The bounds are stated as Lean theorems about `Lambda` of the interleaved code of `ReedSolomon.code` in `ListCongruenceEighthR16.lean`. Its dependency `ListCongruenceEighthDP.lean` compiles, with axioms limited to `propext`, `Classical.choice`, `Quot.sound`. `ListCongruenceEighthR16.lean` compiles as well (35 s, peak about 5.4 GB) after a statement-preserving restructuring of `total_ordered_overlap_le`, whose original proof made the kernel re-evaluate the dynamic program and the slot intersections; every headline theorem depends only on the three standard axioms |
| §2 | Rate $1/4$: `771,728,668` and `771,741,388` errors | **Census tier, superseded.** A C++ enumeration in the authoring branch, not kernel-checked, with Lean checks of supporting identities and receipt arithmetic only. The same two error counts are already in [`rotated-locator-union.md`](rotated-locator-union.md), and [`quarter-locator-reweighting.md`](quarter-locator-reweighting.md) has lower ceilings, `771,728,657` and `771,741,384` |
| §3 | Structural remarks and a small-$n$ search | **Unverified.** No Lean and no reproducer in the repository |

## Summary (designated primes $p_1$ and $p_2$, $n = 2^{30}$, all $m \ge 1$)

The budgets are $B_1 = \lfloor p_1/2^{128}\rfloor = 2^{30}$ and $B_2 = \lfloor p_2/2^{128}\rfloor = 2^{31}$. The middle columns give the repository's ceilings when this note was reviewed: the best value stated as a Lean theorem ([`NamedProductionLists.lean`](../../../ArkLib/Research/ProximityGap/Frontier/NamedProductionLists.lean)) and the best value overall, which rests on a written construction with an executable certificate ([`staggered-locator-anchors.md`](staggered-locator-anchors.md) at rate $1/8$, [`quarter-locator-reweighting.md`](quarter-locator-reweighting.md) at rate $1/4$).

| Rate | Prime and budget | Best Lean ceiling | Best ceiling overall | Value in this note | Standing of this value | Comparison with the best ceiling overall |
| --- | --- | --- | --- | --- | --- | --- |
| $1/8$ | $p_1$, $B_1 = 2^{30}$ | `922,746,881` | `920,811,049` | **`920,649,729`** | Kernel-checked | `161,320` lower |
| $1/8$ | $p_2$, $B_2 = 2^{31}$ | `922,746,881` | `921,826,181` | **`921,814,814`** | Kernel-checked | `11,367` lower |
| $1/4$ | $p_1$, $B_1 = 2^{30}$ | `771,751,937` | `771,728,657` | `771,728,668` | Census tier | `11` higher, superseded |
| $1/4$ | $p_2$, $B_2 = 2^{31}$ | `771,751,937` | `771,741,384` | `771,741,388` | Census tier | `4` higher, superseded |

With `ListCongruenceEighthR16.lean` kernel-checked (2026-11-29), the two rate-$1/8$ values are the best ceilings in the repository, and the first kernel-checked ones below `922,746,881`.

For scale, at rate $1/8$ the Johnson radius is about `694,116,762` errors and capacity is `939,524,096`. Each listed word agrees with the center on $17$ full quotient fibers, $h-1$ common roots and $g$ assigned sites, where $h = n/128$. The error count is therefore capacity minus $2h-1+g$, about $2.2n/128$ below capacity for these values of $g$. The construction does not approach the Johnson radius.

## 1. Rate $1/8$ in Lean (`M = 128`, `17`-subsets, `R = 16` anchors)

Formalized in:
- [`ListCongruenceEighthDP.lean`](../../../ArkLib/Research/ProximityGap/Frontier/ListCongruenceEighthDP.lean) (compiles: exact singleton counts and the overlap dynamic program)
- [`ListCongruenceEighthR16.lean`](../../../ArkLib/Research/ProximityGap/Frontier/ListCongruenceEighthR16.lean) (the statements below; kernel-checked, axioms `propext`, `Classical.choice`, `Quot.sound`)

### Statements

The statements use the repository's definitions directly: `Code.Lambda`, `interleavedCodeSet`, `ReedSolomon.code` (polynomials of degree below $2^{27}$) and the `ReedSolomon.Smooth` class. Every hypothesis of the main theorem `cyclic_eighth_list_lower` (slot weights, per-anchor capacity, total capacity, population) is discharged inside the file by `decide +kernel` checks and by the counts of `ListCongruenceEighthDP.lean`; none is left to the reader.

- `smooth_eighth_p1`: for every finite field $F$, every smooth domain $D$ of size $2^{30}$ in $F$, every width $m \ge 1$ and every $B < 1{,}111{,}144{,}352$, the interleaved code of $\mathrm{RS}[D, 2^{27}]$ has $\Lambda > B$ at relative radius $920{,}649{,}729/2^{30}$.
- `smooth_eighth_p2`: the same with $B < 2{,}153{,}561{,}952$ at relative radius $921{,}814{,}814/2^{30}$.
- `universal_cyclic_eighth_p1`, `universal_cyclic_eighth_p2`: the same on the cyclic domain generated by any unit of order $2^{30}$ in any field.
- `First.over_budget`, `Second.over_budget`: the specializations to $\mathbb{F}_{p_1}$ and $\mathbb{F}_{p_2}$ with $B = \lfloor p/2^{128}\rfloor$.

Here $\Lambda$ is `Lambda`, the supremum over centers of the number of codewords in the closed relative Hamming ball.

### Construction
1. **Sixteen anchors.** Reserve the subgroup $\mu_{16} = \{8a : a \in \mathrm{Fin}\,16\} \subset \mu_{128}$, sixteen fibers of size $h = 2^{23} = 8{,}388{,}608$. The `112` ordinary quotient exponents (`8 ∤ j`) partition into 8 disjoint depth-2 reciprocal-pair trees with `14` elements and `4` odd leaves each, indexed by the odd base $u = 2t + 1 \in \{1,3,\dots,15\}$.
2. **Reciprocal-norm identity (`locator_sq_eq_at_anchor`).** Assume only $z \ne 0$ and $z^{64} = -1$. Two subsets of $\mu_{128} \setminus \mu_{16}$ of equal size, with equal exponent sum modulo $128$ and equal 32-leaf signature after rotation to the anchor $z^{8a}$, have equal squared locator values at $z^{8a}$. Each signature therefore occupies at most two field values $\pm\mathrm{rep}$. No assumption on the characteristic is used beyond the existence of such a $z$.
3. **Three weight families (`card_slotSet`).** All total leaf weights are even, which gives 64 product buckets.
   - $W_{32}$, `8 × (1,1,1,1)`: exactly `2,967,470,080` subsets of size 17.
   - $W_{30}$, `7 × (1,1,1,1)` plus one `(0,0,1,1)` or `(1,1,0,0)`: exactly `1,794,637,824`.
   - $W_{34}$, `7 × (1,1,1,1)` plus one `(1,1,2,2)` or `(2,2,1,1)`: exactly `1,761,255,424`.
4. **Disjointness inside each $\mu_4$-coset of anchors.** Shift `64` preserves the four 2-tree blocks $B_0=\{0,7\}, B_1=\{1,6\}, B_2=\{2,5\}, B_3=\{3,4\}$ (`blockWeight_shift8`), and shifts `32, 96` preserve the two 4-tree halves (`halfWeight_shift4`, `halfWeight_shift12`). With $W_{30}$ on the 8 even anchors, $W_{34}$ on the 8 odd anchors, and each anchor perturbing only its own 2-tree block, the $W_{30}$ slots at two distinct anchors of one coset are disjoint, and likewise for $W_{34}$.
5. **Overlap upper bounds by a kernel-evaluated dynamic program (`mitmOverlapBound`, `card_le_mitmOverlapBound`).** The program relaxes each intersection to a count with a few tracked leaves and is proved sound for that relaxation.
   - All 120 unordered $W_{32}$ anchor pairs, 8 tracked leaves: at most `318,821,152`.
   - All 16 cross-coset $W_{30}$ anchor pairs, 6 tracked leaves: at most `479,432,768`.
   - All 16 cross-coset $W_{34}$ anchor pairs, 6 tracked leaves: at most `492,664,000`.
   - Total over unordered pairs: at most `1,290,917,920` (`total_ordered_overlap_le` states twice this for ordered pairs).
6. **Bonferroni and pigeonhole over 128 sign-and-bucket classes (`cyclic_eighth_list_lower`).**
   - **$p_1$ (`weightsP1`).** 60 slots: 16 of $W_{32}$, 8 of $W_{30}$ and 6 of $W_{34}$, each with both signs, at most 4 per anchor. Then $g = h/4 = 2{,}097{,}152$, at least `1,111,144,352` codewords, and `920,649,729` errors.
   - **$p_2$ (`weightsP2`).** 135 slots, at most 9 per anchor. Then $g = \lfloor h/9 \rfloor = 932{,}067$, at least `2,153,561,952` codewords, and `921,814,814` errors.
   - In both cases $g$ equals the per-anchor cap $\lfloor h/\max_a k_a \rfloor$.

The lift from the retained family of subsets to codewords in one ball is `locator_list_lower_many`, and the passage from the cyclic domain to an arbitrary smooth coset is `list_le_of_scale`.

## 2. Rate $1/4$ (superseded)

The authoring run also counted, by a C++ enumeration, the exact union of selected signed modes over the four anchors `{0, 16, 32, 48}` of the order-64 quotient (17-subsets, $1/\mathrm{hits}$ deduplication), and checked the receipt arithmetic and some supporting identities in Lean. No Lean theorem stated a list bound. It reported:

- **$p_1$** (`r0 = 0`, `ks = [541, 541, 541, 540]`): `incidences = 1,090,470,948`, union `1,073,879,608` $> 2^{30}$, `g = 23,269`, `771,728,668` errors.
- **$p_2$** (`r0 = 1`, `ks = [1193, 1193, 1193, 1192]`): `incidences = 2,167,292,585`, union `2,147,722,785` $> 2^{31}$, `g = 10,549`, `771,741,388` errors.

The same two error counts were already recorded in [`rotated-locator-union.md`](rotated-locator-union.md), with smaller certified populations (`1,073,757,956` and `2,147,645,137`), and [`quarter-locator-reweighting.md`](quarter-locator-reweighting.md) has since lowered them to `771,728,657` and `771,741,384`. The Lean identities of that run duplicate [`SignedReciprocalLists.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SignedReciprocalLists.lean) (signed locator, doubling and reflection of the pair weights), and its allocation lemma restates `DistributedAnchorListCensus.gain_iff` with one palette size per anchor. The integration review therefore marked the census program, its checker and that Lean module as superseded.

## 3. Unverified structural remarks and a small-$n$ search

Nothing in this section is kernel-checked, and the repository contains no script that reproduces it. The statements are leads reported by the authoring run, to be confirmed before use.

1. **Characteristic-0 $Y^2$/$Y^4$-rigidity for higher-degree quotient divisors $D(Y)$ (reported computation).**
   - Rational linear algebra on $\mu_M \setminus \mu_4$ for $M = 16, 32, 64, 128, 256$ is reported to give the 4-anchor $(1,-1,i,-i)$ reciprocal-norm matrix nullity $\frac{5M}{16} - 2$ (`3, 8, 18, 38, 78`), equal to the 2-anchor $(1,-1)$ nullity on $\mu_{M/2} \setminus \{1,-1\}$. If so, every characteristic-0 4-anchor norm collision is $Y^2$-symmetric, and a $Y^2$-pullback converts $(\tilde{s}+1)/\tilde{M}$ into $(2\tilde{s}+1)/(2\tilde{M})$, losing $1/M$ relative to working at $\tilde{M} = M/2$.
   - **Antipodal-flipped factor products** ($C_j = \{z^j, -z^{-j}\}$ against $D_j = \{-z^j, z^{-j}\}$): the $M/4 - 1$ difference vectors are reported to have full rank for $M = 16, \dots, 256$, which would exclude a non-trivial characteristic-0 collision preserving $D(Y) = Y(Y^4-1)$.
   - **Generic mod-$p$ equations (heuristic).** Over the 158-bit primes an unstructured $\mathbb{F}_p$-linear congruence costs about 158 bits of entropy, which suggests $s/M \le H_2(\rho)/158 \le 0.0063 < 2/128$.
   - **Rate $1/2$, $R=3 = \{0, 32, 16\}$, $M=64$, $t=33$ (reported computation).** The maximum 25-slot population with $\max_k \le 12$ is reported as about $2.133 \times 10^9 < 2^{31}$. This suggests that the existing values `500,520,279` and `502,025,926` cannot be improved by this particular $M = 64$ single-tree construction. It is not a lower bound on the first failing error count.
2. **Small-$n$ search ($\mu_{16}$, $k=4$, agreement $6$, one step past Johnson; reported computation).**
   - Coordinate ascent from the degree-2 quotient center $w_0(x) = (x-1)(x^6 + \zeta^{14})/x^2$ (`7` codewords) is reported to reach a center with 20 codewords in its closed ball (`12 → 17 → 20`), over both $\mathbb{F}_{65537}$ and $\mathbb{F}_{p_1}$.
   - The reported center keeps $w_0$ on 9 sites (4 full fibers plus $\{1\}$), changes one fiber to a different $(x-1)$-scaled value, and changes two fibers to $(x-\zeta^{12})$- and $(x-\zeta^{10})$-scaled values. If confirmed, it shows that at very small $n$ a piecewise multi-divisor center can beat single-divisor quotient congruences, which makes it a useful test case for list lower bounds past Johnson.
