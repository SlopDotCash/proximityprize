# Retained coefficient grades and independent boundary comparisons

For every prime `p` at least the BLS12-381 scalar prime, every injective grid
of length `n=2^30`, and dimension `k=2^29`, every received word has at most
`floor(p/2^128)` codewords within **351,491,824 errors**, at every positive
finite interleaving width. Equivalently, 722,250,000 joint agreements suffice,
and the first failing error count is at least 351,491,825. This improves the
[joint boundary proof](joint-boundary-list.md) by 33,000 errors and the
[high-site bound](contact-high-sites.md) by **29,157 errors**.
Write `D=k-1` throughout.

This is a written geometric proof with a complete exact replay and local Lean
certificates. The geometric assembly is not yet an operational Lean LIST
theorem. The smaller named-prime budgets are outside the characteristic
hypothesis; no MCA, other-rate, exact-threshold or prize-closure claim is made.

The new [replay](../../../scripts/probes/probe_retained_boundary.py) uses the
same irreducible fourth-order factor and regular population
`R=146759943553630590310599705471681762236` extracted in
[combined-722293](combined-722293.md). All marked agreements are retained.
The changes below are comparisons on that factor, not a new classification
hypothesis. The inherited contact bands, primitive polynomial division,
proper-section charges, packing and scalarization remain written inputs.

## A grade forced by the retained coefficient

Write `t` for total jet degree and `x` for positive-slot length. Choose a
shortest positive monomial of maximal derivative weight, of length `r`, with
coefficient `B(X,Y0)`. If its retained root partition is `pi`, then
`deg_Y0 B >= sum(pi)`. Consequently the actual grade of the factor satisfies

    mu = max_H (3t+2x) >= max(3d, 3(r+sum(pi))+2r).             (1)

Indeed a term of `B` of maximal ordinate degree has total degree
`r+deg_Y0 B` and positive length `r`. Separately the factor has a term of
actual total degree `d`. Taking the maximum proves (1). Removing singleton
multiplicity groups only weakens this lower bound.

The previous weight-eight curvature calculation used the shift `3d` for
all retained partitions. Use the stronger shift in (1) in its multiplier
mass instead. This is an upper bound on the multiplier mass: replacing an
actual grade by a lower bound enlarges the counted set. The source, local
rank, curvature bounds and coefficient prices are unchanged.

All 790 degree-21 and 984 degree-22 retained patterns are replayed, after the
same six direct exclusions as before. There are sixteen grade groups in
each degree. At 722250000 hits the largest schedules have nine and eight
sections, respectively. Every rational overlap and interpolation inequality
is checked again. A fixed factor has one retained coefficient pattern, so
one pays the maximum number of sections among these alternatives. Within a
schedule one still pays the sum of its proper sections. The implementation
restores the longest schedule before calling the inherited population
calculation; the last enumerated grade cannot silently determine the bill.

## Combine the height cut with its marked-contact price

For a fixed support let `C_g` be the exact signed local cost, `z=Z-Y`, and
let the local order be `b-rho*g`. Put `s=rho*z`, `sigma=Y-s`, and
`B0=(d-1)D+A-w+4`. The joint marked comparison from
[joint-boundary-list](joint-boundary-list.md) permits a debit price `lambda`
whenever `-s <= lambda <= sigma`: it is the **total** price `s+lambda` that
must be nonnegative. Define

    M0=max_g C_g,  Mt=max_g(C_g-lambda*g),
    margin=left-(n-A)M0-A*Mt-lambda*B0.

For `lambda<sigma`, failure implies
`margin+(sigma-lambda)*e <= 0`. Thus the first excluded integer excess is
`max(0,floor(-margin/(sigma-lambda))+1)`. Search the lower admissible endpoint, zero, and every admissible
pairwise slope of the finite upper envelope. Each returned cutoff is checked
by its strict inequality; no concavity assumption or global optimality of
this search is needed.

Applying this independently at actual grades 50, 51 and 52 of the reserved
thirteen-root coefficient gives cutoffs 444925392, 495199247 and 506322113.
The direct Newton comparison using `16g <= 162+38h+c_pair` then has normalized
margins 37876583, 10305657 and 4192277. The highest grade is essential: the
unpriced cutoff there is 547170895 and its direct margin is **-18195725**.
All cutoff and reserved supports fit the already charged weight-eight caps.

The weight-eight degree-23 grades 52, 53 and 54 use the preceding joint
support, now checking all three. Degree 24 uses the ungraded source
`(b,W,V,c,rho)=(180914,120992,186909,25727,2273)` and pays its actual section
charge. The changed coefficient comparison at weight ten is also inside
its previously charged enclosing support.

## Prices on the actual coefficient and exact rank increments

Here is the finite comparison used for the new hard coefficient patterns.
Let `(Z,T,U,R)` be the source count, degree sum, derivative-weight sum and
local rank at order `m`. Let `(Y,T',U')` be the multiplier moments and
`R'_g` its rank at order `m-g`. Set

    delta0=dD-w,
    f=mA(Z-Y)-D(T-T')+U-U'+delta0*Y-n(R-R'_0),
    K_g=R'_0-R'_g.

For a coefficient partition with group multiplicities `lambda_i`, group
sizes `a_i`, content order `h`, pair orders `c_ij`, and full-fibre indicators
`I_i`, choose nonnegative integer prices `z_ij,b_i` and content price `M=10^9` satisfying

    b_i + 2(a_i-1)z_ii + sum_(j<i) a_j z_ji
        + sum_(j>i) a_j z_ij <= lambda_i M.                   (2)

Each diagonal pair contributes twice; each unordered off-diagonal pair
contributes once to each of its two groups.
The existing coefficient discriminant and group-mean bounds give a total
bill

    D sum_(i<=j) a_i(a_j-[i=j]) z_ij
      +(n-A+D) sum_i b_i +(d-r-sum(pi))DM + n*c0.              (3)

Choose `c0` so that every realizable Newton state satisfies

    M K_g <= Y (c0 + M h + sum z_ij c_ij + sum b_i I_i).       (4)

As in the inherited Newton calculation, only the first content order of an
unchanged-loss run is needed. Increasing content by one increases the contact
ceiling by one. The exact rank debit increases by at most `R'_0-R'_1<=Y`,
while its content payment increases by `M`; thus (4) persists along every
omitted order. The replay still counts the full debit array through `d+w`.

Then the failed signed quotient would imply `M*f <= Y*bill`. The content and
group-height contributions absorb the full nonnegative excess because
the content price equals `M`; the missing retained degree is explicitly paid in (3). The full-fibre
mean bound removes the same at most `2d` exceptional polynomial trajectories
already included in the population charge. This uses actual coefficient
height bounds, not independent or arbitrary valuations assigned to its roots.

The old supporting-line estimate may replace `K_g` by
`g(R'_0-R'_1)`. For the narrowest new cases the replay uses every exact finite
increment instead. This change is a legitimate improvement because it is the
actual multiplier rank difference in the signed quotient.

At degree 25, weight 11, three fixed coefficient-price rows repair the
nineteen formerly failing grade cases:

| Length and partition | `(m,W,V,c,Hcap)` | Pair prices; full-fibre prices |
|---|---|---|
| `6; 1^11 2^4` | `(100000,80000,134800,16000,474000)` | `(39302345,0,330428850); (0,0)` |
| `8; 1^11 2^3` | `(100000,84026,135988,16964,480000)` | `(46248960,0,246657737); (0,308329788)` |
| `9; 1^16` | `(200000,168052,271976,33928,950000)` | `(32557366); (0)` |

All use content price `10^9`. Floating optimization was used only to propose
integers. The final verifier has no optimizer dependency: it checks (2), all
Newton states, every required grade and both last degrees with exact arithmetic.
The complete degree-25 replay has 2219 retained patterns, 408 signed
comparisons, 2647168 signed states and a least signed margin of 61357. The
highest-grade squarefree case was tested explicitly: its earlier smaller
source failed at grades 95 and 96, and doubling the revised support repairs
both grades for both last degrees. These are source-comparison failures, not
Reed–Solomon counterexamples.

## The revised initial boundary

The six initial cuts become `(w,d)=(8,41),(9,38),(10,36),(11,33),(12,29),(13,25)`.
Their exact margins at the target marking are respectively
2595939, 462472, 2213645, 2107780, 936346 and 1905562. These cuts account for
146 of the 268 terminal triples. Twenty-two exposed affine cases at weights
at most eleven use independent marked comparisons. The 24 cases of weights
13–15 and degrees 22–24 use their weight-specific coefficient bands and
moment comparisons, with all three last degrees included where applicable.

At weight twelve the degrees 25–28 use a direct marked comparison above
grade cutoffs 95, 92, 88 and 88, respectively. Every actual grade through
`3d+24` and both last degrees is checked. The grade-92 degree-26 row is a
necessary extension: retaining only its old grade-93 cutoff leaves an
unresolved `r=7, pi=1^10 3^3` moment corner.

Weight eleven, degree 26 uses a separate `3t+2x`-graded marked board,
with `(b,W,V,c,Hcap)=(907750,577460,980545,118635,3450000)` and
`rho=floor(99Y/(100(Z-Y)))`. Both last degrees and all 23 actual grades
78–100 pass. The older `t+x` board at grade 33 required 722265293 hits,
so it cannot simply be reused at the present marking. Degrees 27 and 28
pass their full inherited grade inventories at the new marking.

Below these cutoffs, replay the complete coefficient-moment inventory.
At degree 25 the new fifteen-root boundary coefficient uses
`(100000,78696,137768,15834,485330)` with pair price 35714285, all grades
90–94 and both last degrees; its missing degree costs `DM`. The sixteen-root
coefficient uses cap 480000 on that support, exact rank increments, and pair
price 32359678 or 32359676 for last degree one or two. Both grades 93 and 94
are checked. The hardest of these four rows has margin 27647. No successful
lowest-grade test is extrapolated to a higher grade.

## Additional moment prices

The lower marking also exposes two ordinary moment patterns that the old price
bank did not cover: `(r,pi)=(8,1^15)` in degree 23 and `(6,1^19)` in degree 25.
Use the following integer rows in the order `(c,s,Q,z_pair,b_full)`, again with
content price `M=10^9`:

| Pattern | First row | Second row |
|---|---|---|
| `8; 1^15` | `(983887993,1524458918,12991653250,35714285,0)` | `(975387089,1545600791,12979012281,35714285,0)` |
| `6; 1^19` | `(8254944260,-18960556622,28067927423,25741478,73306789)` | `(2163679720,-1325600637,14956008316,26837348,27539585)` |

For each state and every marking frequency `0<=x<=1`, the checked polynomial is

    c + M h + z_pair C_pair + (s-Mg+b_full I)x + Q x^2 >= 0.

The first family has 3534 full-fibre states and the second 4994. Both endpoints
and the exact interior minimum are checked. The full-fibre price is charged on
marked incidence, as in [fibre-moments](fibre-moments.md), and satisfies
`2(a-1)z_pair+b_full<=M`. For one fixed pattern either row may be selected at
any descent step; this is the maximum of two valid lower bounds for the same
pattern. It is not the minimum used to cover different unknown patterns.
Every chosen overlap and strict interpolation inequality is independently
rechecked. The new schedules have six and seven sections. The previously
published switching prices for `6;1^11 2^3` use six sections here. The maximum
over the complete 1208-pattern replay is 25 sections, and its actual enclosing
caps and number of sections are charged.

Independent rational-root valuation enumeration checks the price envelopes on
4038, 21778 and 6225 rational-slope partitions for the fifteen-root,
nineteen-root and sixteen-root cases, respectively. It computes the pair price
as twice the sum of pairwise minimum valuations and the full-fibre bit by
positivity of every root valuation. It includes every content order. The
inherited engine keeps only the first order of each unchanged-loss run; before
comparing envelopes the check restores the continuation `(g,cost) ->
(g+1,cost+M)`, justified by the nonnegative term `M(1-x)`. Literal dictionary
equality without that continuation fails at `(g,I)=(30,1)` for fifteen roots.
This is a compression difference, not a missing local inequality.

## Assembly and population charges

The following partition is disjoint and covers both independently reconstructed
268-triple terminal inventories:

| Comparison | Terminal triples |
|---|---:|
| Revised primary cuts | 146 |
| Exposed affine boundaries | 22 |
| Weights 13–15 | 24 |
| Weight-twelve degrees 25–28 | 8 |
| Low weights | 48 |
| Weight-eleven degrees 22–24 | 6 |
| Weight-eleven degree 25 | 2 |
| Weight-eleven degree 26 | 2 |
| Weight-eleven degrees 27–28 | 4 |
| Weight-twelve degrees 22–24 | 6 |

The largest population charge is
`135716351763242027709850028243660800000`; the largest charge among the old
68-case tail is `11033865319831096987024945943279424050`. Both are strictly
less than `R=146759943553630590310599705471681762236`.

For completeness, apply the extraction in [combined-722293](combined-722293.md)
to an over-budget scalar list. It supplies a single irreducible factor with
at least `R` regular polynomial trajectories, in one of these terminal triples.
Within that triple the actual coefficient partition and grade select a proved
comparison or descent schedule. The schedule's proper-section population charge
is below `R`, a contradiction. Section charges add within a schedule; alternative
triples, retained partitions and grades take a maximum, since the extracted
factor has one fixed choice of each. The inherited scalarization then applies
to every positive finite interleaving width and every received word. Monotonicity
of closed Hamming balls gives every error count through `n-722250000=351491824`.
No factor classification beyond the inherited exhaustive inventory is assumed.

## Exact limits of the selected supports

**Update.** [A new coefficient comparison](list-top-coefficient.md)
reaches the target below by changing the tests on the affected rows.
The two failures of the original fixed comparisons still hold.

The fixed squarefree supports above do not establish the original target of
722236260 agreements. With all support and price entries held fixed, the
weight-eleven, grade-96 comparison first becomes strict at 722249180 hits;
the weight-twelve, grade-94 comparison first becomes strict at 722249661.
Their predecessor integers fail. At 722236260 their normalized margins are
-966557 and -1090411. The source surplus is affine in the agreement count,
and these two rows have zero full-fibre price, so their bills are constant.
This calculation uses exact integer slopes, not an extrapolation of numerical
samples. `fixed_support_boundaries` in the Lean certificate checks both
predecessors and both failures. Improving these supports or finding an
independent comparison remains necessary for that target; these failures do
not obstruct other supports or prove an unsafe Reed–Solomon list.

## Validation and formalization scope

The complete replay passes all 268 terminal triples, covering schedules,
contact arrays, inventories and population charges. The independent transcription
checker matches all 54 Lean tables and 773 entries, recomputes the integer
source and bill formulas, and checks every stated price constraint. The
[Lean certificate](../../../ArkLib/Research/ProximityGap/Frontier/RetainedBoundaryList.lean)
checks 16 declarations, all with axioms contained in `propext`,
`Classical.choice`, `Quot.sound`.

Run these commands from the repository root.

```sh
python3 -B -m scripts.probes.probe_retained_boundary --jobs 3 --report /tmp/retained-boundary-list.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/RetainedBoundaryList.lean
python3 -B -m scripts.probes.verify_retained_boundary_tables /tmp/retained-boundary-list.json
```

The replay rejects optimized Python. The command above uses three workers
and one parent. On platforms with a working address-space limit, the
worker guard requests a 4 GiB limit per worker. On macOS the guard warns
and continues without enforcing that limit.
It includes 48 direct weighted-flag checks, 48 multi-cut support checks,
144 actual chart matrices, and 37440 ordinary plus 74880 joint marked-set
inequalities, in addition to the independent valuation enumeration above.
The production moment and rank counts agree under both exact cone
specializations 101 and 100003. Small controls test the implementation. The production arithmetic and
written geometric proof carry the stated bound.

The Lean module proves the retained-grade inequality, summed coefficient-price
contradiction, quadratic-price test and finite evaluations. It does not formalize
Newton-state realizability, the full interpolation and proper-section geometry,
or the complete scalarization and LIST assembly. Those remain the written
arguments cited and extended above. No new geometric assumption or numerical
optimizer output is used as a proof hypothesis.
