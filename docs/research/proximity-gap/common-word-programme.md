# What one received word can realize

Results for [the common-word programme](https://github.com/SlopDotCash/proximityprize/issues/4789).
The main structural result is an [inverse theorem](common-word-inverse.md).
It also gives a construction. A list occupying more than
$1-rs/((r+s)(r+s-1))$ of the shared binomial bound forces a common
rational parameter. Its fibres can be used to realize the full binomial
count at a possibly different centre on the same grid. Here $r\ge2$ and
$s\ge1$ are the affine dimensions of the messages and the complementary
locators after packing. The hypothesis concerns density relative to
these dimensions. The [volume obstruction](list-volume-obstruction.md)
still applies to absolute list sizes.

On the interpolation side a common equation correlates the leading
coefficients and contact orders across all sites. One can force savings
using the zeros of **one** leading coefficient, or charge the Taylor
conditions shared by **all** terminal equations. A bound for one
equation still needs a complete count over the residual classes.
We have no general implication converting one of these interpolation
certificates into a classification of extremal locators.

A second consequence concerns the large-grid construction problem. The
[dimension-134 exclusion](mixed-five-cuts.md) uses the same two slots
twice. A relation on a small cut has a three-dimensional image inside
a five-dimensional locator space. If the annihilating lines have no
common point, using the two slots in either order forces both images
into a single line of vectors. If they have a common point, its kernel
defines a hyperplane that survives removal of every locator cut.
These alternatives exclude the last two profiles for the BLS test.
They suggest keeping track of the images of contractions, beyond the
dimensions of the kernels alone.

The [locator pencil](locator-pencil.md#quotient-by-the-actual-message-products)
also connects the two kinds of rank. Translate by a line inside the affine
span of the marked pairs. Multiply the remaining fixed-scalar directions
by all marked locators. The relevant rank is the number of additional
dimensions supplied by multiplying the two residual words by the same
locators. At the minimum possible dimension sum of 131 on the four BLS
MCA tests, the two words can supply only one new dimension between them.
On a six-site line the refined calculation counts precisely three labels
where the original dimension bound permitted six.

## Results by question

Each linked note gives the mathematical assumptions, proof, exact replay
and the scope of its research Lean modules. The large-prime tests use
$n=2^{30}$, $P_{\mathrm{BLS}}\le p<2^{256}$, smooth cosets, all positive
widths and budget $\lfloor p/2^{128}\rfloor$. Several individual results
also apply to arbitrary injective grids. The separate fixed-field
obstructions use the BLS scalar prime and budget
$154095187621958656428822154526901524485$.

| Investigation | Result | What the result leaves open |
|---|---|---|
| [#4779](https://github.com/SlopDotCash/proximityprize/issues/4779) · [Fixed word](fixed-word-prolongation.md) | Projection inequality, finite cutoff, all depths for the triple-product family. The 32-site count falls from 407 to the exact 155. | Independent cuts break the lifted recursion even on six sites. The unlifted recursion is still valid. |
| [#4780](https://github.com/SlopDotCash/proximityprize/issues/4780) · [Annihilator](locator-annihilator.md) | The monic scalar generator is the squarefree product over nonjoint labels. A single truncation detects all 29 cubic witnesses. A weighted degree estimate charges extra hits while subtracting persistent fits. The [locator pencil](locator-pencil.md) bounds all the marked labels together using the syndrome rank. | The degree counts one received line. Its raw presentation still has exponential size in unrestricted dimensions. |
| [#4781](https://github.com/SlopDotCash/proximityprize/issues/4781) · [Histogram](contact-histogram.md) and [coefficient comparisons](switching-contact.md) | The retuned histogram gains 3,761 over its original baseline. Switching gains 1,052 over the later joint boundary. [Pricing zeros with multiplicity](coefficient-list.md) gains another 1,683 and [pricing high sites](contact-high-sites.md) adds 1,108. [Unit content](content-high-sites.md) adds another 1,000. [Retaining grades](retained-boundary-list.md) improves on this by 28,157. | The next failed comparison in a given schedule is a limit of its certificate. It does not provide a received word. |
| [#4782](https://github.com/SlopDotCash/proximityprize/issues/4782) · [Taylor base conditions](mca-taylor-base-loci.md) | The direct price survives the stated persistence guards. At $1/16$ the revised profile adds 1,680 safe errors. At $1/8$ a Taylor cost and [mixed fourth and fifth powers](mca-taylor-dual.md) add 12,819 over the two-root proof. | The sixteenth-rate gain also follows using the previous four sections after separating the index-ten payment. Further gains require the full maximum to decrease. |
| [#4783](https://github.com/SlopDotCash/proximityprize/issues/4783) · [Mixed cuts](mixed-five-cuts.md) | At $A=549453955$ on the BLS grid, any overflow needs combined affine dimension **at least 135**. The last two patterns fail by [evaluating two slots](mixed-five-nonconcurrent.md) or by a common locator hyperplane. | The proof uses the marking on the original list. It gives no rank-23 bound for arbitrary cut spaces. Dimension 135 and above remain open. |
| [#4784](https://github.com/SlopDotCash/proximityprize/issues/4784) · [Moving cofactors](moving-cofactor.md) | Exact obstructions at both quotient sizes under repeated-pole hypotheses. With two opposite double poles, a 512-site overflow needs some support with four through 24 antipodal pairs. | Other divisors and the intermediate supports remain possible. The merged small-grid counts in the specified slice give no improvement over the constant cofactor. |
| [#4785](https://github.com/SlopDotCash/proximityprize/issues/4785) · [Anchor shortening](cubic-anchor-shortening.md) | The [16-site cubic cap at eight errors](cubic-pair-closure.md) is 59 projective labels on all injective grids. Sixty weak labels would force an [impossible design](cubic-design.md). | The known 29-label family survives. A [saturated pair](saturated-cubic-pair.md) admits 15 labels through a single anchor. The exact maximum is open. |
| [#4788](https://github.com/SlopDotCash/proximityprize/issues/4788) · [Observable](contact-observable.md) | A simple branch proves conditional properness. Explicit counterexamples defeat unconditional properness even with the prescribed mask. All three charges fail at 722 million hits. | A uniform gain needs a proper cut for each exceptional branch and a complete inventory whose total charge fits. |
| [#4789](https://github.com/SlopDotCash/proximityprize/issues/4789) · [Inverse statement](common-word-inverse.md) | The density hypothesis forces minimal product dimension. Minimal product already forces complete fibres, completion on the same grid and no rank loss at any lift depth. | At the BLS test the necessary capacity fails for $r+s\ge86$. This excludes the dense regime there, leaving less dense lists to the mixed-cut analysis. |

## Reading the bounds

At length $2^{30}$ compare the written **safe error counts**
with two references and a construction. The first two numbers use the [comparison
script](../../../scripts/probes/probe_prize_comparison.py)'s finite
Johnson formula and floor of the [Dao–Kominers–Thaler](https://eprint.iacr.org/2026/2056)
first-order radius times the length. The latter is a reference
curve requiring positive slack, not an exact finite guarantee.
For the last column use the first admissible dyadic quotient in
[Al Kindi's product construction](https://eprint.iacr.org/2026/2245)
with the uniform bound $2^{128}-1$ on the list budget. This gives an
upper bound on the first failure. The smaller half-rate and quarter-rate
ceilings are in the linked list table.

| Rate | Finite Johnson | DKT reference | Written LIST safe | Written MCA safe | Al Kindi LIST fails by |
|---|---:|---:|---:|---:|---:|
| 1/2 | 314,491,699 | 332,969,542 | 351,505,564 | 346,051,824 | 528,482,305 |
| 1/4 | 536,870,913 | 570,379,879 | 599,662,224 | 588,218,622 | 796,917,761 |
| 1/8 | 694,116,762 | 731,154,480 | 763,069,705 | 752,041,824 | 931,135,489 |
| 1/16 | 805,306,370 | 839,549,996 | 869,444,371 | 860,170,824 | 1,002,438,657 |

The table includes the [full-degree coefficient bound](list-top-coefficient.md)
and [polar compression](mca-polar-terminal.md) at half rate,
[two quartic intersections](quarter-multiplicity.md) at quarter rate,
[the early degree split](mca-eighth-split.md) at eighth rate
and [product contact](sixteenth-product-bridge-03g.md) at sixteenth rate. The written first-failure tables are [list first failures](grand-list-experiments.md#what-still-needs-a-proof)
and [MCA first failures](full-prize-review.md).
Each lower endpoint is one greater than the last integer known safe.
These results change lower endpoints only. Keep the
[operational Lean brackets](full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields)
and the separate named-prime budgets distinct. The current work includes
new kernel-checked algebra, counting and numerical certificates. The
full geometric reductions and the large shape enumerations still rely
on the written proofs and exact computations.

The half-rate entries combine separate lines of work. The
[retained-grade census](retained-boundary-list.md)
and the [shared-intersection MCA bound](mca-clipped-rank.md) apply
to all injective grids in this range. The [independent degree-sixteen
calculation](mca-degree-sixteen.md) reaches 344,860,229 safe errors.
The [conditional Hankel
argument](log-derivative-hankel.md) gives a second proof at a simple
quadratic branch. Its two-order counterexample is feasible for a
relaxation, but the coefficient estimate excludes it at excess zero.

## Replay

Use the repository root with assertions enabled. For short regressions run

~~~sh
python3 -B -m unittest discover -s scripts/tests -p test_common_word_certificates.py
~~~

These are the entry points for the main numerical checks, in the
order of the table. Use the linked notes for the full arguments,
field-specific controls, and Lean statements. The sparse 16-site
specialization uses a C++17 compiler. Its dense alternative uses Python
FLINT. Each large profile runs in its own process.

~~~sh
python3 -B scripts/probes/probe_fixed_word.py --full
python3 -B scripts/probes/probe_locator_annihilator.py
python3 -B scripts/probes/probe_locator_cubic_matrix.py --sparse
python3 -B -m scripts.probes.fourth_order_lists.contact_histogram --jobs 2 --report /tmp/retuned.json
python3 -B -m scripts.probes.probe_coefficient_list --jobs 2 --report /tmp/coefficient-list.json
python3 -B -m scripts.probes.probe_contact_high_sites --jobs 2 --report /tmp/high-sites.json
python3 -B -m scripts.probes.probe_content_high_sites --jobs 1 --report /tmp/content-high-sites.json
python3 -B -m scripts.probes.probe_retained_boundary --jobs 2 --report /tmp/retained-boundary-list.json
python3 -B -m scripts.probes.verify_retained_boundary_tables /tmp/retained-boundary-list.json
python3 -B scripts/probes/probe_list_separated.py
python3 -B scripts/probes/probe_mca_taylor_frontiers.py
python3 -B scripts/probes/probe_mixed_five_cuts.py
python3 -B scripts/probes/probe_mixed_five_nonconcurrent.py
python3 -B scripts/probes/probe_moving_cofactor.py
python3 -B scripts/probes/probe_opposite_jet_split.py
python3 -B scripts/probes/probe_joint_jet_profiles.py
python3 -B scripts/probes/probe_cubic_anchor_shortening.py
python3 -B scripts/probes/probe_saturated_cubic_pair.py
python3 -B scripts/probes/probe_cubic_pair_closure.py
python3 -B scripts/probes/probe_cubic_design.py
python3 -B -m scripts.probes.fourth_order_lists.contact_observable --report /tmp/observable.json
python3 -B -m scripts.probes.fourth_order_lists.log_derivative_hankel
python3 -B scripts/probes/probe_common_word_inverse.py
~~~

The [projected lifts](projected-lifts.md) and [diagonal degree
test](locator-label-degree.md) give independent controls. The
[base charge](mca-taylor-base-charge.md) and [mixed-rank bound](mixed-cut-rank.md)
record the intermediate reductions used before the final exclusion.
The two inherited BLS exclusions
can be replayed with [the quotient verifier](quotient-escape.md#verification).
Use the [campaign build instructions](AGENTS.md) for Lean, including
the generated umbrella and changed-module axiom audit. The
[disproof log](DISPROOF_LOG.md) records the failed implications.
