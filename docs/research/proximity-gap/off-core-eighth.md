# Full contact costs and off-core coefficients improve eighth-rate MCA

At length **n=1073741824**, degree strictly below **k=134217728**, on
**every injective grid** in every prime field at least the BLS12-381
scalar prime, and at every positive finite interleaving width,
**751833618 errors are MCA safe at tolerance 2^-128**. The first failing
error count is at least **751833619**, improving the preceding written
bound by **33794 errors**. The exact threshold remains open.

Here the minimum prime is exactly

    p0=52435875175126190479447740508185965837690552500527637822603658699938581184513.

The count budget is floor(p0/2^128), independently of the grid. This is
the sponsor large-field regime; no claim for the separate named-prime
budget-n problem is made by this result.

This is a written mathematical argument with an exact integer/rational
[verifier](../../../scripts/probes/probe_retained_cascade.py) and its
[coefficient tests](../../../scripts/probes/eighth_contact_sections.py). It uses the
strict assignment, Taylor-rank, proper-section, scalar-projection and
persistence arguments of [the retained cascade](retained-cascade.md)
and [the joint contact budget](joint-contact-budget.md), together with
[algebraic coefficient descent](algebraic-section-descent.md) and
[off-core interpolation](off-core-contact.md). Normalization and
coefficient-curve geometry remain written mathematics. Every witness
retains its original full nonjoint support. No common agreement set,
nonjointness after puncturing, or list-to-MCA inference is assumed.

## Six coefficient cases, with every alternative paid

Put D=k-1, A0=321974000, A=321908206 and t=A0-A=65794.
The failed signed comparison supplies a *joint* budget for sites outside
the distinguished contact pair and weighted-degree excess:

    F O+n beta E <= n(t-alpha).

The six schedules concern E3/degree 11, E2d/degree 10,
E6/degrees 5, 6 and 7, and Q2/degree 10. E2d now starts at height
249, and the E6 degree-five schedule is replayed on heights 423 through
560. Its coefficient degrees are smaller than the conservative degree-four
caps already used for E6/7, so the same local identities and moment bounds
apply; only the source shift changes. The off-core improvement says
that, for a large family off a coefficient's linear primitive factor of
excess u, its core is at most

    n-2A+3D+(A-2D)/1024+2u.

Each of the 79 rational dual certificates mixes this with the old first
moment using only its unused excess allowance. Discriminant, pair-resultant
and vertical-content prices remain unchanged. The full replay verifies
all local states and 374 contact-schedule comparisons. The five
nonquadratic cases pass 170 global multiplicity-partition comparisons.
Their strict gaps are:

| Case | Gap below n | Ordinary coefficient root slack |
|---|---:|---:|
| E3/11 and E2d/10 | 23517930748101/3436000 | 25327379/443347 |
| E6/5, E6/6 and E6/7 | 289876287082601/3560000 | 3039521092609/55625 |

Q2 uses the new [full contact cost proof](full-contact-eighth.md).
An integral identity plus 18 exact row identities proves that its quadratic
coefficient inherits every weighted contact order. All 67 multiplicity
partitions then pass 1736 local cost inequalities and 70 schedule checks,
with minimum normalized surplus 212028797/3400. This spends contact and
excess once in the same determinant inequality, replacing the old binary
contact bound. The five other cases retain their joint defect/excess proof.

For a nonzero coefficient split the assigned labels into those on and off
its equation. Algebraic descent pays the on family; the off-core argument
bounds the off family. This single split costs at most

    on  = 558((4D+2)9-2D)+9(n-A+1) =2553145229259,
    off = 1023(2D+2)+(n-A+1)       = 275361305107,
    total                          =2828506534366.

This is below every corresponding signed-row fee. The coefficient caps
are (total scalar/value degree, value degree, X degree) at most
(558,9,9D+66000000), and the characteristic guard 18D+66000000<p is
checked. If the first two coefficients vanish identically, the
ordinary-coefficient argument below handles the last coefficient.
Thus the conclusion covers both sides of every equation and all cases.

## Price low-contact deficits separately

For E3 and E2d, the ordinary coefficient C=[U2 U3] has order at least
min(4,max(0,g-1)) once the preceding two coefficients vanish. Define its
lost root order at a site by

    d_g=max(0,4-max(0,g-1)).

The exact schedules give M_g>=886694 d_g, while their outside-contact
price is only 859000. These are separate consequences of the same margin;
they are never added as independent budgets. The verifier checks every
contact and both height endpoints for the larger deficit price.

If C is nonzero on an assigned witness, its original A marked sites give
at least 4A-sum_x d_g roots, against a degree cap at most 9D+E. The
failed determinant simultaneously implies

    886694 sum_x d_g + n beta E <= n t.

It follows that the root surplus is at least

    4A-9D-t max(n/886694,1/beta)=25327379/443347 > 0.

This proves the last coefficient alternative at the displayed endpoint.
For these fixed conservative constants, decreasing A by one makes this
particular surplus -513316921/443347. That is a limitation of this root
certificate, not an unsafe MCA instance or an exact operational threshold.

## E1 closes with two source shapes

The old E1 source fails near delta=9D at the new A. A single source was
unnecessary. At actual factor caps (w,last,combined)=(6,1,3), jet degree
2 through 9 and height at most 560, use the following auxiliary sources.
The intervals include both endpoints.

| Row | Weighted interval | m | W | L | V | H | U | slope i | b |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| E1low | [9D,floor(21D/2)] | 10000000 | 10541200 | 2540570 | 23999000 | 24000000 | 5270600 | 48000 | 5 |
| E1 | [floor(21D/2),15D] | 400000 | 359592 | 97049 | 986948 | 90000000000 | 178210 | 17239 | 5 |

E1low reuses the numerical source shape of E2c, but its factor shifts,
height and degree ranges, every contact, and fee are all recomputed for
E1. It passes **6880** signed comparisons. The old E1 source passes
**960** comparisons on its new interval. Both include the first zero
contact tail, not just the near-minimizing contacts used during discovery.
The source populations and local images are separately affine in actual
height in the checked chamber; weighted degree is separately affine.
Thus endpoint checks cover the entire rectangles for every integer jet
degree. Each factor has one actual weighted degree, so the larger of the
two fees pays this alternative; their fees are not added.

E4a similarly uses E4b's auxiliary source and slope on E4a's own range:

    (m,W,L,V,H,U,i,b)=
    (10000000,10540000,2540000,23999000,24000000,5270000,47000,7).

All **884** E4a comparisons pass, including every contact. Its price is
2669781339418435451773935015002500000. This transfer of numerical caps
is not a transfer of a theorem with the wrong factor range.

## Earlier sources, all shapes, and the budget

The primary source now uses (m,W,H,L,U)=(66,64,3607,16,32), with jet cap
158. The early degree/index source uses height 5338 and combined cap 60.
The peel source uses height 377360 and combined cap 1118, with jet cap
5276. Prefix prices, the primary exceptional count, and every survivor
reservation are recomputed using these actual caps.

The index-seven tall handoff moves to 8D. Both J7 and K7 extend through
8D, with all contacts checked. The index-six and index-five handoffs
remain 15D and 19D. The Q2 degree-eleven/twelve source keeps its old caps but changes slope
from 1735 to 1720, while the degree-ten source keeps slope 1735. Its 288
pointwise comparisons pass with positive minimum normalized margin
2278759092761145308405074204337/51051987995850976149525000.
The other chosen source parameters are unchanged; every derived jet cap
is recomputed from A.

The complete calculation passes **16 uniform cuts** and **18040
signed-or-coefficient comparisons**. It covers **183828 singleton
shapes**: **98882** directly and **84946** by weighted-degree intervals.
The empty and two-factor cases are included separately. Every interval
cover reaches the actual primary weighted cutoff **66A-1**.

    unreserved prefix  8858795504729267329709637223182633906
    maximum total      154093508411226479031451819198004999490
    BLS budget         154095187621958656428822154526901524485
    spare              1679210732177397370335328896524995

The maximum is the direct shape (h,d,w,last,combined)=(197,12,6,1,3).
The original scalar-projection argument supplies every positive width,
and monotonicity supplies every smaller error count.

## Replay and limits

    python3 -B scripts/probes/probe_retained_cascade.py --profile offcore
    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore
    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore --only controls
    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore --only coefficients
    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore --only sharpness
    python3 -BO scripts/probes/probe_algebraic_section_descent.py
    python3 -BO scripts/probes/probe_off_core_contact.py
    python3 -BO scripts/probes/probe_e1_contact_tail.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AlgebraicSectionDescent.lean
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthContactTail.lean

Both full Python modes and the independent controls pass. The program
uses the standard library and local probe modules, with explicit errors. Its earlier checks include exact coefficient-row
identities, complete rational-dual covers, two independent global lattice
counts, finite substitution matrices, symbolic volume/parity identities,
quintic price polarizations, negative controls, and full degree coverage.
The supporting verifiers pass 892, 6857 and 396 checks. The two Lean
files check 36 theorems and one definition. These include the exact
boundary of the ordinary root inequality, both population prices and
the final comparison with the minimum prime. The axiom sweep uses only
subsets of propext, Classical.choice and Quot.sound.
Exact price dominance also passes all 84322 distinct
triples, including the empty reservation. The operational
assembly and geometric theorems have not been formalized end to end.

An additional [all-contact coefficient identity](e1-contact-tail.md)
gives another way past the formerly missing
E1 coefficient case. It is independently sharp and kernel-checks its
algebraic identity and bootstrap arithmetic. The full endpoint above
uses the simpler two-source E1 cover and does not depend on that extra
branch theorem. No exact first failure or prize closure is asserted.
