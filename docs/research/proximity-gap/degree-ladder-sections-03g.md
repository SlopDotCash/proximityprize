# Proper sections on complete degree tails

Four additional linear-factor classes in
the sixteenth-rate accounting admit proper sections on their **entire**
weighted-degree tails. Their regular fees are between 1.36 and 1.84
billion billion billion billion labels, against direct bills of order
10^38 for several of these classes. This is a component result, not
a new operational agreement threshold.

## The all-tail corollary of the signed determinant

Use the exact scalarization, strict assignment, characteristic guards,
regular witnesses and original full nonjoint supports of
[mca-signed-minor](mca-signed-minor.md). Take multiplicity one. Let f
be primitive irreducible, linear in U3, with actual maxima
(h,d,w,1,z) for height, jet degree, derivative index, last degree and
combined degree j+2l. Let delta=Delta(f), D=k-1 and A marked hits.
For source (H,V,W,L,U), write N,J and N',J' for the source and
actual shifted populations and jet-degree moments. Set E=N-N'.
Choose integers q0>i>0 and use q_g=max(0,q0-i*g).

If no proper auxiliary exists, the complementary-minor proof selects
E witness rows and constructs a nonzero polynomial R(X) with

    deg R <= D(J-J')-N' delta,
    sum_x ord_x R >= E M-n K,
    M=(q0-i)A+iD-i delta,
    K=max_g[rank(q_g)-rank'(q_g-g)].

Consequently

    E M+N' delta-D(J-J')-n K <= 0.                       (1)

**No positivity assumption on M occurs in this implication.** A
possibly negative lower bound on orders is still a lower bound. The
polynomial degree bound and order bound contradict each other if the
left side of (1) is positive. In particular, a negative degree upper
bound is itself impossible. This keeps the sign of the order term in the original determinant argument.

The left side is

    C+(N'-iE) delta,
    C=E((q0-i)A+iD)-D(J-J')-nK.

Thus E>0, N'-iE>=0 and positivity at delta0 prove the section for
every delta>=delta0. Check every contact through ceil(q0/i), including
the zero tail. In the affine chamber H-hmax>=max(V,q0+W), C and the
degree slope are affine in actual h. Their two height endpoints suffice.
This gives a complete degree tail from one finite exact certificate.
It does not infer tail validity merely from a sampled range of contacts.

All actual factors still satisfy the original upper bound delta<p.
The claim of an entire tail means all actual degrees in that allowed
range. The verifier also checks the algebra at a point with M<0 to
test the sign convention directly.

## Four new classes

At n=2^30, k=2^26 and A=213590000, every row below uses H=2000000000
and q0=60320. Actual height lies between d and the displayed hmax.
The source is otherwise (V,W,L,U), with last-exponent cap L.

| w | d | z | hmax | (V,W,L,U) | i | Degree tail |
|---:|---:|---:|---:|---|---:|---|
| 9 | 18 | 4 | 539 | (157458,56040,13529,27055) | 1699 | delta>=18D |
| 8 | 23 | 4 | 524 | (149324,58087,13529,26389) | 1683 | delta>=23D |
| 7 | 27 | 4 | 645 | (154154,59797,12529,25012) | 1500 | delta>=27D |
| 6 | 42 | 3 | 664 | (154154,59797,12529,25012) | 1300 | delta>=42D |

These classes are restrictions on the **actual** combined degree. For
example the first row covers z=4, previously part of the sparse
complement of the degree-18 index-nine dense class z=5. It does not
cover z=2 or z=3 by implication. A complete proof must retain and pay
for every complementary class.

The exact least integer agreement needed by these particular section
tests, respectively, is 213322315, 213332198, 213234979 and 212373180.
These are **section thresholds only**. The primary interpolant, other removal sources and endgame costs still
need independent proofs at any reduced agreement.

Apply the one-section case of the
[retained-cap mixed-degree theorem](retained-multisections-03f.md),
with factor upper triple (hmax,d,w), terminal body (hmax-1,d-1,w-2),
auxiliary (H,V,W) and its retained last cap L. All required vectors
lie in the common nef cone. The scalar persistence condition holds
on the original supports. The four regular fees are exactly

    1831653868285477538474413883771564424
    1791795346535230412421012141943318374
    1434914733517324724593203055919471619
    1368445027194864176620201585865092476.

The source is never differentiated. Only the original linear equation
supplies the terminal recurrence. There is one proper auxiliary, not
an unproved assertion that several independent kernel vectors cut
transversely.

## Verification and scope

    python3 -B scripts/probes/probe_degree_ladder_sections_03g.py
    python3 -O -B scripts/probes/probe_degree_ladder_sections_03g.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DegreeLadderSections03g.lean

The small checker imports the existing exact production lattice kernel
and the retained-cap checker rather than copying either. It recomputes
328 complete contact/height comparisons, four nonnegative degree slopes,
four proper-section prices and the characteristic/persistence guards.
It reads no saved search output. The retained-cap volume controls are
reproduced by `probe_multisection_prices_03f.py`. The source rank controls
remain those of the imported production kernel.

Lean proves the determinant contradiction with unrestricted M, the
exact degree slope, all-tail and affine-height implications, two useful
support-degree inequalities and the adaptive bend algebra. It does
not formalize the complementary-minor construction, local ranks or
geometric terminal count. All printed axiom sets are standard.
