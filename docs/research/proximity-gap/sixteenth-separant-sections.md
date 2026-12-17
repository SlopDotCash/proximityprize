# Proper separant sections in the full sixteenth-rate certificate

At length `n=2^30`, exclusive degree bound `k=2^26`, and tolerance
`2^-128`, **860,030,824 errors are MCA safe** on every injective grid
over every prime at least the BLS12-381 scalar prime, at every positive
finite interleaving width. First failure is at least **860,030,825**.
This improves the [previous floor](pp26-clips.md) by 673. The [two-contact argument](quadratic-contact-rebates.md) adds 15,000 more. Both use written geometry and exact arithmetic.

Keep the scalar projection, original full nonjoint supports, strict
assignment, singular allowance, uniform cuts and survivor-conditioned
accounting of [the retained interval certificate](pp26-clips.md).
Set `A=213711000`. Two additional proper auxiliaries fill the degree-thirteen
index-eight interval. The cheaper [quadratic separant graph sections](separant-graph-sections.md)
pay for them. The latter note proves its three-cap formula as well as
the four-cap version. Only its three-cap version is needed here.

For a regular irreducible constituent with third-jet degree at most two,
put `g=(h,d,w)`, `s=(h-1,d-1,w-3)` and `L=(h-1,d-1,w-2)`. An auxiliary
with caps `q=(H,V,W)` has regular price

    ceil((k+1)^3 (D_g D_q P5(L)/20 + D_g D_s D_q P5(L)/60)).

Here `P5=(360(2hd-d²)w³-330hw⁴+85w⁵)/216`. All cap directions used
belong to the closed common nef chamber `h>=d>=w>=0`. The proof first
retains the separant graph on its regular open, then intersects the
proper auxiliary. It does not assume injectivity on an unsaturated graph
ring, nor omit a boundary Ehrhart term. Upper bounds on the constituent
are legitimate by nef intersection. Every index-eight product has
third-jet degree at most two, so this applies to whichever constituent
the signed determinant misses. Entry bounds, rather than an unrelated
larger product, continue to govern the preceding removal allowance.

The new auxiliary data `(q0,W,L3,H,i,U,V)` are

    (115222,102753,23550,100000000000,3709,46293,310931),
    (346836,311208,70650,130000000000,10812,140160,941568).

Both use actual `(w,a,z)=(8,2,4)`, actual degree thirteen, and heights
3 through 1350. Their closed weighted-degree intervals are
`[872415219,920992932]` and `[920910124,1275068397]`. Their overlap
is verified by comparing the integer endpoints. All other signed intervals are
recomputed at the new agreement count. Every local order through the
zero tail is included. Both height endpoints and both weighted-degree
endpoints are checked. Affinity before the maximum supplies the interior.

The complete replay checks 121 signed intervals, 2,984 height/contact
pairs, all 16 uniform sources and division debits, and all 801,151
singleton shapes. Of these, 251,029 use a direct price. Empty and
pair ends are charged separately. The largest bill remains the direct
quadratic at `(h,d,w,a)=(456,20,7,2)`, including preceding removals, and is given by

    153963152009338920270378197579589357239.

The budget is `154095187621958656428822154526901524485`, leaving
`132035612619736158443956947312167246` labels. Scalar persistence
segments, characteristic guards, positivity of unit prices, and full
integer coverage are checked. Original nonjoint supports are retained
for the persistent-curve count. The argument works on arbitrary injective grids.

Reproduce with

    python3 -B scripts/probes/probe_sixteenth_separant_sections.py
    python3 -O -B scripts/probes/probe_sixteenth_separant_sections.py

The standalone standard-library verifier contains no assertions, imports
from older probes, saved counts, network access or floating-point
arithmetic. It reuses only the relevant arithmetic definitions in a
single reduced replay. Controls include 120 raw population/moment
counts, 45 raw local ranks, three independent substitution matrix ranks,
36 direct-graph lattice coefficients, and the partial-summation identity.
All 499 production source populations/moments and 22,334 strip/graph
counts have independent alternatives. These controls validate the
implementation. The general geometric statements remain written proofs.
