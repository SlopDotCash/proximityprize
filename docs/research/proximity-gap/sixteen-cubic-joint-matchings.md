# Joint matching charges lower the sixteen-site cubic cap to 67

The [complete seven-cubic classification](sixteen-cubic-seven-rigidity.md)
identifies 48 word classes on 34 eight-site supports under the same
guard. At most three exceptional selections can coexist. If each
selected full support contains no joint head of size six or larger,
the cap drops to **58**. The unrestricted case below still allows 67.

For every smooth sixteen-site coset, every positive interleaving width and
every received pair, the number of projective MCA-bad labels at eight errors
for degree-below-four decoders is at most **67**, provided the characteristic
is zero or

`p^b > 2^160`, where `b = |⟨p,−1⟩ in (Z/16Z)×|`.

In particular, **p > 2^80** suffices. Arbitrary extension fields, all decoders
and full agreement supports of sizes eight through sixteen are included.
The [previous bound of 68](sixteen-cubic-matching-prices.md) used the same
characteristic guard. Together with the
[29-label construction](sixteen-cubic-double-extra.md), this gives
**29 ≤ M₈ ≤ 67** in this range. The unrestricted-field, arbitrary-injected-domain
upper bound remains 71.

This is a **computer-assisted written global theorem**. The
[exact verifier](../../../scripts/probes/probe_sixteen_cubic_joint_matchings.py)
replays the frozen prerequisites and checks the new joint cases. The
[Lean component](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicJointMatchings.lean)
proves the forbidden-pair implication and energy arithmetic. Geometric
extraction, Gram realization, finite search, characteristic transfer and
the global MCA assembly remain outside Lean.

## 1. Keep the support charge and the core identity together

Use the full-support extraction, head closure and positive Gram kernel from
the frozen proof. Write

```
F(t) = (t−4)(t−1)(8t−11)/48,
V = 533/8,                 R = 4057/60 = V+119/120.
```

A critical full six-core has four or five selected supports of size exactly
eight. Their fresh pairs are disjoint. There are at most eleven critical
cores; any two meet in at most two sites; their groups are label-disjoint;
their total number C of selected short supports is at most fifty. All
remaining rows, including mixed short/long groups, cost at most V per
selected support. These are the previously proved joint statements, with
the same convention of averaging **all** eight-marks of each full support.

For a six-core A and exterior pair P, let w(A,P) be the largest locator-ratio
fiber among its twenty triples, computed at the reference primitive root
in F₆₅₅₃₇. The frozen norm transfer proves that this is an upper bound over
every field in the stated guard. No new modular identities are promoted
to characteristic-zero identities here.

If W is the sum of these edge prices in the selected matching, the total
group invoices, including the saturated negative charge in both orientations,
are

```
four sections: 4F(8)+12F(6)+2W F(5),
five sections: 5F(8)+20F(6)+2W(F(5)+2F(3)).
```

Subtract R **per section**, rather than once per core. In units of 1/120,
the two excesses are respectively

```
q₄(W)=580W−6516,                 q₅(W)=320W−3520.                 (1)
```

This distinction matters: a five-section baseline charged eleven times
would overcount the available critical support mass. Positive parts may
be taken when upper-bounding the total excess.

## 2. Exact joins through the uncovered sites

Suppose distinct critical cores A,B have intersection size two. A selected
fresh pair P outside A cannot be contained in B. Otherwise A∪P meets B
in four sites, so full-head closure forces B⊆A∪P. But B has only two sites
in A and at most two in P, contradicting |B|=6. This implication is proved
in Lean as `forbidden_pair`, with the four-anchor closure property explicit.

Thus every other core B meeting A in two sites forbids all fresh-pair edges
contained in B\A. For a family H, accumulate the **union of all these
forbidden edges** before maximizing (1). The restrictions are imposed on
both orientations of every pair, and the invoices of already selected cores
are recomputed after each new core is joined. Independent pair maxima are
not added as if their choices were simultaneously attainable.

The finite calculation proves the following reusable statement:

> For any family H of at most eleven six-subsets of the cyclic sixteen-set,
> with pair intersections at most two, the sum of the positive maximal
> invoices (1), over four- or five-edge exterior matchings avoiding every
> forbidden edge induced by H, is at most **5120**.

Here is the complete search reduction and its exact verification.

* All 280 dihedral six-core representatives are priced, and their orbits
  cover all 8,008 cores. The unrestricted positive excess scores are zero
  for 7,568 cores, 320 for 360, 960 for 48, and 1280 for 32.
* Zero-score cores can be omitted from the search: they contribute no
  positive excess, and removing their restrictions only increases other
  invoices. The search therefore has 440 vertices.
* A core has exactly 945 five-edge exterior matchings and 4,725 four-edge
  matchings. Enumerating perfect matchings and deleting each of their five
  edges gives exactly these distinct states. Each state stores its edge
  mask and its integer invoice. A union of forbidden edges is tested by
  one exact mask intersection.
* Families using only score-320 vertices have invoice at most
  11·320=3520. Any violation must contain a score-960 or score-1280 vertex.
  Rotation and reflection reduce such a distinguished vertex to the five
  masks **1421,2587,4437,1365,5205**.
* The compatibility graph joins precisely cores meeting in at most two
  sites. The recursive search maintains all forbidden masks. It colors
  the remaining graph into independent sets and sums their largest current
  invoices. An extension uses at most one vertex of each color; future
  restrictions only decrease both old and new invoices. This is a valid
  upper bound for pruning. The verifier checks each color's independence
  and coverage, and stops extending after eleven vertices.
* Two complete searches use opposite vertex orderings. They visit **9,983**
  and **14,741** states and both prove 5120. A separate matching recurrence
  checks all unrestricted queried cores, deterministic samples of restricted
  queries, and every component of the boundary below: **525** and **568**
  sampled/unrestricted checks in the two runs. The recurrence is a check
  on the matching lookup, not a substitute for the complete searches.

The relaxation attains 5120 on the core masks
`[2842,10348,21525,45472,34498]`. Their conditional excesses are
`[960,960,1280,960,960]`, using five-edge matchings. These masks and their
joint restrictions are independently checked. This is a boundary of the
finite relaxation; it supplies neither a received pair nor a 30-label witness.

The search introduces only integer incidence restrictions. Its weights
inherit the frozen six-chord norm bound `2^56` and inversion/Frobenius
transfer. The older eight-five-core exclusion still accounts for the larger
guard `p^b>2^160`.

## 3. Global energy and every rich-head case

Let M be the size of a weak selected family, meaning no selected support
contains a full joint head of size at least seven. The joint certificate
and the critical mass bound give

```
M² ≤ energy
   ≤ V(M−C)+RC+5120/120
   ≤ (533/8)M+369/4.                                             (2)
```

At M=68, the lower bound exceeds the upper by **5/4**. The separation
increases thereafter, so a weak family has at most **67** labels. Every
support length and mixed group is retained from the frozen accounting;
the new bound changes only the invoice of critical short groups.

For the remaining cases, remove the selected sections of all rich heads
and apply (2) to the outsiders. The one-rich-core Gram lower factor
`5813/5000` excludes 59 outsiders, giving at most **58+9=67** labels.
For two rich cores meeting in three sites, the lower factor `269/200`
excludes 51 outsiders. Their common annihilating bad section limits their
union to seventeen labels, giving **50+17=67**. Two cores meeting in at
most two sites retain the old **49+18=67** bound.

Two of the thirteen three-head population types need better conditioners.
The verifier gives their full rational mixtures and checks every admissible
eight-mark type, both by hypergeometric sums and by literal eight-subset
averages. Their minimum inner products a, squared norms b and lower factors
are:

| Population cells | a | b | certified a²/b |
|---|---:|---:|---:|
| (1,4,4,0,4,0,0,3) | 48102425/28800288 | 19241201145325/11520230401152 | ≥5/3 |
| (1,4,3,1,3,1,2,1) | 5123779/2880000 | 2561957146609/1440000000000 | ≥7/4 |

Using the retained uniform energy bound `(279/4)M`, these give respectively
41 and 39 outsiders, hence totals 66 and 65 after the existing common-label
savings. The thirteen totals in the frozen table's order are now

`[66,66,66,66,65,39,43,67,65,54,57,60,64]`.

The other previously exhausted rich configurations have bounds
67,66,45 or19. Thus all joint cases give the stated **global M₈≤67**.
Generic scalarization into a rational function field, as in the frozen
proof, extends this to all positive interleaving widths without changing
the characteristic or roots.

## 4. A sharp local obstruction to the next improvement

Seven five-cores in an eight-support cannot simply be replaced by six.
This failure is integral and persists in **every odd characteristic**.
Let z be any primitive sixteenth root, and take the exponent set

`E={0,1,2,3,4,9,10,11}`.

Set u=0 at the first five listed sites and

`u(z⁹)=−z⁵,  u(z¹⁰)=z−z⁴,  u(z¹¹)=1`.

The full cubic interpolation supports within E of size five are exactly

```
{0,1,2,3,4}, {0,1,4,10,11}, {0,2,3,10,11}, {0,2,4,9,11},
{0,3,4,9,10}, {1,2,3,9,11}, {1,2,4,9,10}.
```

No cubic has six hits on E. The verifier interpolates on all seventy
four-subsets in `Z[z]/(z⁸+1)`, multiplying interpolants by eight to clear
denominators. Every nonzero residual has norm a power of two, at most
`2^32`; recursive norms and independent integer resultants agree. Thus
all nonzero residuals remain nonzero in every odd characteristic, including
fields where the roots are outside the prime subfield.

For an actual full nonjoint eight-support on sixteen sites, put v=0 on E
and v=1 outside E, and extend u arbitrarily outside E. The label selecting
v and decoder zero have full support E. Joint interpolation there is
impossible. The seven heads `(f,0)` above have exactly their stated full
five-cores, since v=1 outside E, and E contains no six-core. This proves
sharpness of the local seven bound. It does not show that all fourteen
possible five-overlap neighbors coexist in a global selected family.

This boundary and the attained joint-matching excess explain two remaining
obstacles. A further global reduction needs additional realization or
incidence information, especially for mixed full support lengths; lowering
these two local constants alone is invalid. Retuning the positive kernel
without stronger joint restrictions did not exclude 67 in the exploratory
optimization and is not claimed as a theorem.

## 5. Reproduction and precise scope

Run the following commands at the repository root.

```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_joint_matchings.py
python3 -B scripts/probes/probe_sixteen_cubic_overlap.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicJointMatchings.lean
lake env lean -DautoImplicit=false -Dpp.fullNames=true ArkLib/Research/ProximityGap/Frontier/SixteenCubicJointMatchings.lean
```

The first Python command also replays the earlier certificate for 68.
The second retains the 29-label control. The fifteen Lean declarations audit
only to the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
The exact verifier uses no numerical optimizer and no external scratch data.

Budget **67** is newly safe through eight errors under the stated guard.
Its first failure is still only known to lie in **{9,10}**. At tolerance
`2^-128`, the guard in this budget interval holds for prime fields,
quadratic extensions with p modulo 16 in {7,9}, and quartic extensions with
residue in {3,5,11,13}, exactly as for the previous budgets 68–70.
This calculation concerns eight errors at length sixteen. The exact
maximum and the production cutoffs remain open.
