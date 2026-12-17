# Proper sections for the densest linear terminal classes

Four high-degree linear factor classes at rate one sixteenth admit a
proper auxiliary section, costing less than 4.52*10^36 labels apiece.
Their complementary combined-degree classes retain a substantially
cheaper direct terminal count. The [complete bound](sixteenth-combined-endgame.md) also pays for
all previous removals and exceptional cases.

The exact section data below pass both height endpoints, every contact
through the zero tail, and the full closed weighted-degree window at
A=213590000. All numbers use n=2^30, k=2^26 and D=k-1.

| Actual index w | Actual jet degree d | Actual combined degree z | delta interval | Regular section fee |
|---:|---:|---:|---|---:|
| 7 | 28 | 4 | [28D,29D] | 3087949349070275651178402895156566030 |
| 8 | 24 | 4 | [24D,25D] | 4250186637101462170343599140981400750 |
| 9 | 17 | 5 | [17D,19D] | 4188298854416816781885775428704337110 |
| 9 | 18 | 5 | [18D,19D] | 4511532253081765206276969333490658756 |

Here f is primitive irreducible and linear in U3, with actual height
h between d and 1350. Its evaluated separant is nonzero on the selected
strictly assigned polynomial witnesses. Work over F_p(X), p>=BLS, on
any injective grid and with each original full nonjoint support. The
usual simultaneous projection applies to any positive finite width.
No condition on the leading coefficient at individual marked sites is
assumed. This is written geometry with exact computation.

## A signed section for each dense class

All four rows use source caps

    (H,V,W,L,U)=(2000000000,154154,59797,12529,25012)

and q0=60320. Use slope i=1500 in the first row and i=1600 in the other
three. At backward contact g use order q_g=max(0,q0-i*g). This uses only
the ordinary separant contact budget. No leading-coefficient rebate or
additional exceptional locus is needed here.

For the actual factor shift (h,d,w,1,z), let N,J be the source population
and jet-degree moment, with N',J' for the shifted source. Put E=N-N' and

    K=max_g [R(q_g;H,W,L,U)-R(q_g-g;H-h,W-w,L-1,U-z)],
    M=(q0-i)A+iD-i*delta.

The same complementary-minor argument as in
[mca-signed-minor.md](mca-signed-minor.md) gives a proper auxiliary when

    E*M + N'*delta - D*(J-J') - n*K > 0.                 (1)

The last-degree shift is **one**, unlike the quadratic source tables.
The verifier checks E>0 and N'-iE>=0 at h=d and h=1350. For every fixed
contact, all terms in (1) are affine in h because H-1350 exceeds both
V and q0+W. Thus the two height endpoints and the lower delta endpoint
suffice throughout each rectangle. It also checks M>0 at the upper
endpoint. The statement is restricted to the printed finite intervals.
No all-tail extrapolation from the slope check is used.

There are 318 complete contact/height comparisons. Their least
normalized margin at A=213590000 is exactly

    3291846154693919327946415477087909 /
    20919218856703816505431266080.

The resulting auxiliary Q is proper on f. Apply the three-cap version
of [the proper separant graph theorem](separant-graph-sections.md), with
upper factor triple (1350,d,w) and auxiliary triple (H,V,W). That theorem
allows upper caps and applies to last degree at most two, including the
present linear case. Its regular graph has T=0 when f_33=0. Vertical
components are discarded on the separant-nonzero open before intersecting
Q. Three terminal cuts and persistence on the original supports give the
four fees. Scalar powers, the characteristic inequalities and the common
nef chamber are checked explicitly. This does not price an unrestricted
last-degree-three product by a quadratic graph.

## The complementary direct classes

Write z=max(j+2ell) on a linear U3 factor of index w. Then
2<=z<=floor((w+1)/2). For w=7,8,9 the dense classes above are respectively
4,4,5. Keep all the other classes. They cannot be deleted merely because
the dense class has a good section.

The linear recurrence gives increments
(h-1,d-1,w-2,z-1) and last exponent at most one per step. Choose

    b=max(d-1,w-1,6),
    a=max(h-1,b+1,ceil((n-A+1)/k)),
    ell=(a,b,w-2,z-1), e=(1,1,3,2), g=(h,d,w,z).

All four terminals fit (k+2)ell with last-exponent cap k+2. If P is the
normalized five-volume from [joint linear terminal](joint-linear-terminal.md),
then the normalized quartic degree is

    J_z = [D_g P(ell) - D_(g-e) P(ell-e)]/5.             (2)

A tail with nonpositive combined cap contributes zero. For every
complementary class used here, the remaining bodies satisfy W>=2U>=0,
so precisely that chamber's polynomial is valid. The two cap identities
and first Hilbert difference prove (2), using actual caps of f. The
periodic part has degree at most three and cannot affect this quartic
coefficient. No second-difference parity term is being discarded.

The direct regular fee is ceil((k+2)^4 J_z). For one fixed irreducible
factor, its actual z selects exactly one class. Therefore a bound for
all its assigned labels, when delta is in the stated window, is

    max(section fee for the dense class,
        max_{2<=z<dense} ceil((k+2)^4 J_z)).              (3)

The actual classes for a single remaining factor are mutually exclusive,
so a maximum suffices. When using (3) in a complete
proof, the preceding factor-removal charges are still required. At the
upper delta endpoint a separate all-class removal source must take over.

## Why this differs from simply adding another terminal cap

For odd w, a last-exponent cap ell<=r and index cap (w-2)r already
imply j+2ell<=((w-1)/2)r. Thus at the densest combined class the extra
cap is redundant. The direct degree at w=7 or 9 does not decrease
by imposing it again. The actual saving is the proper section on that
dense class, paired with the nonredundant cap on its complement.
This explains the failed attempt to generalize the old index-eight
all-class direct saving to odd indices without a new section.

## Reproduction

    python3 -B scripts/probes/probe_linear_combined_sections.py
    python3 -O -B scripts/probes/probe_linear_combined_sections.py

The verifier independently counts 48 small populations by raw enumeration,
checks 84 quartic lattice coefficients on all six residue classes, and
checks 351 support monomials. Production ranks reuse the existing exact
in-repository lattice kernel. All counts and endpoints are recomputed,
with explicit exceptions and integer/Fraction arithmetic. These controls
support the general recurrence and Hilbert proof. Small instances are
not extrapolated to establish production safety. No end-to-end Lean
MCA theorem is claimed.

The focused Lean companion is
[LinearCombinedSections.lean](../../../ArkLib/Research/ProximityGap/Frontier/LinearCombinedSections.lean).
Its ten audited axiom sets contain only the three standard axioms or
subsets. It checks cap exhaustion, odd-cap redundancy, finite-window
algebra and selection by an actual class. It does not formalize the
rank or geometric arguments. Both normal and optimized Python runs
pass, including the cubic recurrence negative control.

These four section rows are now used in the complete
[sixteenth-rate endgame](sixteenth-combined-endgame.md), which gives
860,151,824 safe errors at tolerance $2^{-128}$.
