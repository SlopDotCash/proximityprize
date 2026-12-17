# The half-rate list bound at 722,349,000 agreements


At length $2^{30}$, dimension $2^{29}$ and prime $p\ge P_{\rm BLS}$,
every radius-351,392,824 list on an injective grid has at most
$\lfloor p/2^{128}\rfloor$ words. The result holds for every positive
finite interleaving width. This raises the written lower bound on the
first failure by 1,000, from [351,391,825](combined-722350.md) to
**351,392,825**. The new marking is **722,349,000 joint agreements**.

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/HalfListWeightedFlag.lean)
checks the arithmetic of the largest comparison, the support guards
and the endpoint conversion. The residual construction, local-rank
theorem and cofactor geometry remain written inputs. The exact threshold
is open.

## The change that matters

Let `D=k-1`, `A=722349000`, and `gamma=A-D+4=185478093`.
The residual construction at 722 million hits is unchanged. An over-budget
list would still give one primitive irreducible fourth-order equation H,
with last degree q, derivative weight w, total jet degree d, and at least

    R = 146759943553630590310599705471681762236

regular trajectories. Every original hit remains available. The six degree
cuts use the old source supports at the new A and leave the same 68 triples.
They have positive margins
`2954511, 1103208, 474063, 1373017, 1545777, 5881139`
at weights 8 through 13, respectively.

For `(w,d)=(11,28)`, the old source at the new A has margin **-71,738**.
Changing only the height slope from `1/3` to `19/55` still gives **-47,401**.
Thus a direct numerical reuse of the preceding proof does not work.

The successful source has

    (m,W,v,c,h) = (26000000,19248400,34971700,3600500,122377500),

where the constraints on a jet monomial are total degree `t<=v`, derivative
weight `p<=W`, last exponent `s<=c`, and `3t+2x<=h`, with x its positive-slot
degree. This last weighted flag is tighter than in the old source. The
other three support caps are adjusted at the same time.

Assume H has grade `mu=max_H(3t+2x) >= 93`. At shift l use

    t+28l <= v,                 p+11l <= W,
    s+l <= c,                  3t+2x+93l <= h,
    55t+(55*28+19)l <= floor(55*(mA+W+gamma)/D).             (1)

The last condition follows from `19D<=55gamma` and the discounted-degree
inequality `Delta(H)+11>=28D`, exactly as in
[late-eleven.md](late-eleven.md#three-tests). This concerns polynomial
quotient generators before taking their F(X)-span. It does not assert
that a rational row basis inherits individual coefficient heights.

For the source, let Z be its monomial count, P the sum of total degrees,
U the sum of derivative weights, and C its enlarged local Taylor rank.
The source-dimension lower bound is the signed sum, so dropping the positive
parts of negative coefficient widths is conservative. The exact values are

| Quantity | Value |
|---|---:|
| Z | 6275786525082198860170177353097321 |
| P | 132654094279464164773714468506266767502563 |
| U | 95082285771322300937807462838400588051060 |
| C | 43161199420074053093127102341138230485283 |
| S = mAZ-DP+U-nC | 303901795820047929688722107003695225628221829975 |
| M, count of (1) | 1638403104819956339658435611309266833429 |

Consequently `ceil(S/M)-gamma=8492>0`. A maximizing cofactor section has
charge

    ceil((8/3)*(k+80)^3 * phi(28,11;v,W))
      = 58371222312133416806634654957253427200 < R.           (2)

A trajectory outside that section forces the contradictory inequality
`S<=gamma*M`. This proves **mu<=92**, for either q=1 or q=2, while preserving
the full population R. In particular, no new inverse theorem or global
lifting statement is being inserted.

The standalone counter implements the eight triangular-rank polytope counts,
the three monomial moments and (1), all with Python integers and Fractions.
It compares both cone specializations 101 and 100003, and compares the
weighted rank and moment formulas with direct enumeration on 48 small
supports. These are controls of the existing written
[triangular rank theorem](triangular-contact.md), not small-field evidence
for production safety.

## The remaining comparisons

The marking is smaller in every branch that previously needed 722,350,000.
The proof does not apply an old list theorem to a larger hypothetical list.
It redoes the required inequalities, using the same H throughout.

1. **Weights 8–10.** Recompute the affine rows at A. The degree-22 excess
   cutoff becomes **454,908,123**. The two Newton schedules are recomputed
   and checked against every local curve. They still have six and twelve
   sections in degrees 21 and 22. Reprice the 1,208 retained moment patterns
   and replay every signed comparison. The old population allowances remain
   sufficient. No charges from separate alternatives are added.
2. **Weight 11, degrees 22–25.** The existing
   [early-eleven](early-eleven.md) proof already uses exactly A, and is
   replayed without changing its marking.
3. **Weight 11, degree 26.** Keep both source supports and the conclusions
   `mu<=97`, and `3e<5D` if `mu>=96`. The new primary margins are **14,516**
   and **408,267**. The two pairs `(U,V)` are
   `(6876785,153019/10^9)` for grade 78 and
   `(4186596,94103/10^9)` for grade 92.
   Their uniform/shifted floors are `(104,100)` and `(102,100)`.
   All 1,698 moment patterns (871,635 local states) pass, with least moment
   margin **120,004**. The 578 ordinary signed comparisons have minimum
   **949,250**. The eight height-priced comparisons have minimum
   **72,965,458**. Their section allowance is unchanged.
4. **Weight 11, degree 27.** Mark 722,346,876 original hits, as before. All
   primary, signed and moment inequalities are unchanged and replayed.
5. **Weight 11, degree 28.** Use the new grade comparison above, then the
   existing 2,203 retained patterns with grade at most 92. Recompute their
   costs at A. The interval pair is
   `(U,V)=(1728726,20891/500000000)`, with floors `(101,100)`.
   The same 19 full signed patterns, 152 signed comparisons and four-section
   allowance apply.
6. **Weight 12, degrees 22–23.** The old proof marks 722,200,000 hits, and
   is replayed unchanged.
7. **Weight 12, degree 24.** The old source now excludes **mu>=81**, with margin **227,682**.
   Thus `mu<=80`. The enlarged set of retained pairs is

       (d0,r) = (22,4),(22,5),(22,6),(22,7),(23,4),(23,5),(24,4).

   These follow from `12<=3r+q`, `q<=2`, and `3d0+2r<=80`.
   All **296** retained patterns, comprising **123,995** local states, pass
   the moment test at `(U,V)=(1105892,5749/200000000)` with floors `(100,100)`.
   The least local moment margin is **29,014,259**. No signed alternative
   is needed for these pairs. Retained degrees at most 21 still use the
   earlier 722-million proof. Its four-section allowance also covers this
   larger retained-pair collection: a fixed H selects one pattern.

The largest charge is now (2), still at `(w,d)=(11,28)`.
It is below R by **88388721241497173503965050514428335036**. The weaker
weight-12 grade cutoff changes no triple in the 68-case census. Every
triple has an impossible regular population, contradicting overflow.
Since `n-A=351392824`, the first failing integer is at least 351392825.

## Field, grid, width and proof boundary

All statements retain the prime-field restriction `p>=P_BLS` and degree
bound D. Every source exponent is below `k-2600`. The new maximum is
34,971,700. The cofactor witness inequality `mn+5<B`, with
`B=floor(p/2^128)`, and the graph conditions `6A>=n`, `10(A-k)>=n`
are checked. In particular the characteristic exceeds every derivative
and interpolation order used. An arbitrary injective grid suffices.
Packing finitely many interleaved rows by powers of a transcendental
preserves degree, distinctness and joint hits. The regular-trajectory and
proper-section bounds are precisely the existing written geometric inputs.
This argument concerns list size only.

The separate [finite relative-height theorem](finite-jet-heights.md)
provides a consistency check. It gives
an exact first-jet rank for arbitrary finite coefficient heights and a
counterexample to blindly truncating a maximal-height triangular basis.
That counterexample is why (1) is imposed on polynomial generators before
passing to a rational row space.

## Reproduction

Run the following from the repository root using the Python standard library.

    python3 -B scripts/probes/probe_finite_jet_heights.py
    python3 -O -B scripts/probes/fourth_order_lists/flag_count_722349.py
    python3 -B scripts/probes/fourth_order_lists/combined_722350.py --full
    python3 -B -m scripts.probes.fourth_order_lists.combined_722349 --report /tmp/combined-722349.json

The first two programs are self-contained. The last two replay the in-tree
exact counting and certificate libraries. They reject disabled assertions.
The new replay uses explicit errors in its own checks, enumerates the same
68 triples, and replaces the changed charge in the final maximum. The optional JSON report includes the final charge for each of the
68 triples.

After the provided warm-up, the numerical Lean check is

    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/HalfListWeightedFlag.lean

The output includes the axiom set for each numerical theorem.

## Failed variants retained for review

The negative-width refund is already present in
[joint-quarter.md](joint-quarter.md#a-correction-for-negative-coefficient-widths). Merely changing the height slope fails
at A, as quantified above. Another attempt relaxed the degree-28 grade cap
to 93 and imported the degree-27 signed certificates. It fails for
`q=1,r=6,pi=1^15 2^3,mu=93`, with signed margin **-12,611,570**. The successful
proof retains `mu<=92` and checks its actual weighted source instead.
