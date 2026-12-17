# A complete affine kernel interval beginning at budget 635

On every smooth 32-site coset over a finite field, in dimension two and
at every positive finite interleaving width, let `B = floor(q / 2^128)`.
For **635 ≤ B ≤ 1127**, literal nonjoint MCA first fails at **28 errors**
and list decoding first fails at **31 errors**. The MCA good radii are
exactly `[0, 7/8)`. Their supremum is `7/8`, and the endpoint fails.

This end-to-end Lean result adds 37 budgets to the previous
[kernel interval](affine-pencil-kernel.md). It does not
settle budgets 631–634, the exact maximum number of bad labels at five
agreements, or either grand challenge at production length `2^30`.

The final theorem is in
[`AffineStrongOperational07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineStrongOperational07i.lean).
Its field, grid, dimension, width, real-radius and nonjointness requirements
are explicit. No local price, finite enumeration result, or geometric
classification is a theorem hypothesis.

## Counting planes from received rows

Use the full simultaneous affine cores and full nonjoint planes of the
received rows. Full planes include the vertical direction. Distinct literal
bad labels inject into this plane family, so counting all these planes is
safe for the operational problem.

For a plane with `s` sites, let `a,b` count its full three- and four-site
cores, `w` be the size of its four-core union, and `H = 4b-w`.
Let `N33,N44` count ordered intersecting core pairs of the respective sizes.
Let `N34` count mixed pairs once, with the three-core first.
Let `T` be the number of nonjoint triples.

[`AffineMixedTransfer07h.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineMixedTransfer07h.lean)
proves the following bounds directly from the rows.

- mixed point capacity `2r_i + 3j_i ≤ s-1`
- mixed flags `(s-3)a + 2(s-4)b ≤ T`
- pair resource `3a+6b ≤ choose(s,2)`
- joint debit `T+a+4b ≤ choose(s,3)`
- equality in that debit when no core exceeds four sites
- exclusion of larger cores when `a+3b > choose(s-5,2)`
- the mixed intersection partition among actual full planes.

[`AffineMixedGeometry07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineMixedGeometry07i.lean)
retains the exact global support in the coverage inequality
`sum_P H_P ≥ sum_i (j_i-1)_+`. It also transfers the five- and twelve-site
premises and the triple lower envelope to arbitrary received rows.

For each integer direction price `m`, put

```
R(s,m) = max_(0 ≤ j ≤ 10) (j-m)_+ floor((s-1-3j)_+/2).
```

[`AffineMixedDirections07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineMixedDirections07i.lean)
proves `N34 ≤ 3am + w R(s,m)` by summing the actual point capacities.
The certificate uses `m = 1,2,3,4,5`. This module also transfers the existing
sixteen-site population and pair exclusions, using evenness of the ordered
intersection count to avoid a rounding loss.

Two local configurations give sharper bounds.

1. **Fourteen-site pair saving.** A four-core cannot consist of four
   degree-four sites. The same projective chart would supply four rich
   directions on ten points. Thus each four-core contains at most three
   high sites. Double counting gives `4h ≤ 3b`. At a covered site,
   `j(j-1)+3 ≤ 3j+3[j=4]`, hence
   `4N44 + 12w ≤ 57b`. At `w=14,b=12`, evenness improves the former pair
   relaxation from `N44≤132` to **`N44≤128`**.
   [`AffineFourteenPairs07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineFourteenPairs07i.lean)
   proves the graph argument and its transcendental transfer to arbitrary rows.
2. **Thirteen-site mixed exclusion.** The existing no-three-high-sites
   lemma and the ten-four-core cap imply at most five degree-four sites.
   Mixed point capacity gives `r+2j ≤ 7+[j=4]`. Summing yields
   **`3a+8b≤96`**. In particular, six full three-cores cannot coexist with
   ten full four-cores on thirteen sites.
   [`AffineThirteenMixed07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineThirteenMixed07i.lean)
   proves this for simultaneous full cores of the received rows.

## The verified lower envelope and global accounting

The corrected triple charge from the earlier transfer is

```
C_P = T_P + sum_(full cores K in P)
          choose(|K|,3) (|P|-|K|)/(32-|K|).
```

Its total over the counted planes is at most `choose(32,3)=4960`.
Every plane has the lower charge
`T + a(s-3)/29 + b(s-4)/7`. Let

| S | A3 | A4 | BH | B44 | B34 | B33 |
|---:|---:|---:|---:|---:|---:|---:|
|1000000|61343|385715|1155397|495569|178360|59161|

Every full nonjoint plane with at least five sites satisfies

```
S C_P + 10 A3 a(s-3) + 10 A4 b(s-4)
  ≥ 10S + 10 BH H + 5 B44 N44 + 10 B34 N34 + 5 B33 N33.
```

For `5≤s≤19`, the Lean kernel checks a finite table of necessary integer
profiles, using the exact mixed lower envelope and the proved geometric
exclusions. The actual intersection and triple counts remain arbitrary.
[`AffineStrongCertificate07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineStrongCertificate07i.lean)
proves how the table applies to them. For `20≤s≤32`,
[`AffineStrongLarge07i.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AffineStrongLarge07i.lean)
uses a small point-capacity certificate and mixed flags directly, avoiding
an extensive enumeration of large-plane profiles.

The three edge types partition among the same full planes. The exterior-site
pencils cost at most `29L3` and `28L4`. At each of the 32 sites, the kernel
checks all mixed degree states `2r+3j≤31` and bounds

```
z(r,j) = (29 A3/3)r + 7 A4 j - BH(j-1)_+
         - (B44/2)j(j-1) - B34 rj - (B33/2)r(r-1)
       ≤ 13081427/3.
```

Summation gives

```
M ≤ 496 + 32(13081427/3)/1000000
  = 59581427/93750
  = 635.535221333... < 636,
```

so **`M≤635`**. The complete theorem is
[`AffineStrongBound07i.five_plane_count`](../../../ArkLib/Research/ProximityGap/Frontier/AffineStrongBound07i.lean).
It holds on any injective 32-site grid in characteristic zero or greater
than seven.

## Operational assembly and verification

For the new budgets `635..671`, the field cardinality itself excludes
characteristics 2, 3, 5 and 7. The proof compares the following consecutive powers.
`2^137,2^138`, `3^86,3^87`, `5^59,5^60`, and `7^48,7^49`.
The already verified `672..1127` theorem supplies the rest of the interval.
The smooth four-agreement construction supplies 1128 distinct bad labels,
and the independent list theorem gives the 31-error endpoint. The existing
interleaving equivalence supplies every positive width.

The interval has a concrete left endpoint. Take the prime
$81299 \cdot 2^{121}+1$ and the subgroup of order 32. The proof of
`AffineMixed635Endpoint.prime` uses Lucas's criterion with base 3.
The theorem `AffineStrongOperational07i.certified_endpoint` instantiates
the operational result on that subgroup at every positive width.

Every final theorem's printed axioms are contained in
`{propext, Classical.choice, Quot.sound}`. The tables use kernel `decide`.
There are no admissions, added axioms, native decisions, or untrusted terms.

```sh
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffineStrongOperational07i
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineStrongOperational07i.lean
python3 -B scripts/probes/probe_affine_mixed_07i.py
python3 -O -B scripts/probes/probe_affine_mixed_07i.py
```

The independent Python verifier uses only the standard library and exact
integers/rationals, with explicit failures active under `-O`. It checks the
local envelope over the full size range, all 96 global point states, the
large-plane point certificate, the characteristic sieve, and direct line/plane
reconstruction on three rational-coordinate controls. A deliberately
inadmissible five-site profile is a negative control. The controls test the transfer definitions. Lean establishes the
field-uniform statement.
