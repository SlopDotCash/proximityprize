# Assigned-factor contact and a shared determinant budget

A regular product inherits an adaptive contact
bound from its assigned constituent. The other factors need only their
evaluation-degree budgets. The complementary determinant also bounds
how many selected rows can belong to each constituent. Keeping those
row counts couples the contact excess to the same source degree.

This gives a proper section, at agreement **213500000**, for a product
of two linear factors each with actual jet degree seven, index five,
combined degree two and height at most 675. The certificate covers the
complete admissible weighted-degree tail. The same fixed source and
slope fail if only the factor-count contact estimate is used.
This **component theorem** supplies one part of the
[complete calculation](sixteenth-product-bridge-03g.md) at a different agreement.

## Transfer the constituent's contact bound to its product

Use the strict assignments, regular witnesses, original full nonjoint
supports and characteristic guards of [signed minors](mca-signed-minor.md).
Let G=product_{a=1}^s f_a be the primitive squarefree product of the
remaining assigned order-three factors. Put delta_a=Delta(f_a),
delta=sum delta_a, D=k-1, gamma=A-D. At a witness assigned to f_a,
regularity of G implies

    f_a(witness)=0,  (f_a)_{U3}(witness) != 0,
    f_b(witness) != 0 for every b != a.

Indeed two vanishing constituents would make the evaluated separant
of G zero. For b!=a, the evaluated polynomial in X is nonzero, has
degree at most delta_b, and has order at least the backward-chart
order at every marked hit. Therefore

    sum_marks nu(f_b) <= delta_b.

For the assigned factor the separant and triple commutator give

    sum_marks nu(f_a) <= delta_a+eta_a,
    eta_a=min(gamma,(delta_a-4D)/3).

By additivity of chart order,

    sum_marks nu(G) <= delta+eta_a.                       (1)

Thus a regular product also obeys the weaker singleton-shaped allowance
min(gamma,(delta-4D)/3). More precisely each strict factor has
delta_b>=4D+3, so a known factor count s gives the uniform allowance

    eta_s(delta)=min(gamma,(delta-4sD-3(s-1))/3).          (2)

No irreducibility assumption on G is used in (1) or (2). This extends
the earlier singleton-only use of the adaptive allowance. It is vital
that the cofactor evaluations are nonzero. A singular product witness
does not justify the argument and stays in the existing exceptional
payment. Nothing here changes which original supports must be nonjoint.

## The determinant knows each constituent's row capacity

Use source caps C=(H,V,W,L,U), actual product caps c, source dimensions
N,J and shifted dimensions N',J', and E=N-N'. Suppose no auxiliary
in this source vanishing on the witnesses lies outside (G). Then the
evaluation rows have rank E. Select E independent rows and let E_a
count those assigned to f_a. These are nonnegative integers with
sum E_a=E. Moreover

    E_a <= K_a := N(C)-N(C-c_a),                          (3)

where c_a is the vector of actual caps of f_a. Every such row
annihilates multiplication by f_a, whose image has exactly N(C-c_a)
dimensions by cap additivity. This proves (3) without a transversality
assumption or a second interpolation space.

Choose q_g=max(0,q0-i g), i>0. For each selected row, (1) gives at
least q0 A-i(delta+eta_a) total marked order. The original
complementary-minor proof therefore gives the sufficient comparison

    E(q0 A-i delta)-i sum_a E_a eta_a
      +N' delta-D(J-J')-n max_g K(g) > 0,                 (4)

where K(g) is exactly the difference of the two specified enlarged
local images in the signed-minor proof. The infinity degree and all
row marking orders belong to one determinant. No source term is paid
a second time. As in [complete degree tails](degree-ladder-sections-03g.md),
the intermediate marking lower bound need not be positive.

The row counts in (4) are unknown but constrained by (3) and their
sum. One may maximize sum E_a eta_a over that finite capacity polytope.
A simple closed bound is enough for the certificate below. If
K_a<=rho E for every a, then

    sum_a E_a eta_a
      <= E min(gamma,(rho delta-4D)/3).                  (5)

This follows both from eta_a<=gamma and from
3 sum E_a eta_a<=sum E_a delta_a-4DE<=rho E delta-4DE.
The factor degrees are spent once in the last inequality.

Put eta_rho(delta)=min(gamma,(rho delta-4D)/3). Its bend is

    delta_b=(D+3A)/rho.

The left and right degree slopes of (4), with (5), are respectively
N'-iE(1+rho/3) and N'-iE. If the latter is nonnegative, checking the
lower degree endpoint and the bend when inside the tail proves the
whole tail. With constant rho and the affine-height chamber, the two
height endpoints suffice as well. The bend may be rational. Checking
it exactly is a valid stronger check for integer actual degrees.

The conclusion is a section proper on **at least one** constituent.
It does not say that multiple auxiliaries intersect transversely, or
that the one section is proper on every constituent. Removal and
subsequent payments must respect that distinction.

## Exact two-factor certificate

Take n=2^30, k=2^26, A=213500000, q0=60320 and

    C=(2000000000,179039,53451,17000,24810).

Both constituents have actual caps (h_a,7,5,1,2), with 7<=h_a<=675.
The product has (h,14,10,2,4), 14<=h<=1350, and delta>=14D.
Let Kmax be the single-factor quotient dimension at h_a=675, and
Emin the product quotient dimension at h=14. Monotonicity of the
population gives K_a<=Kmax and E>=Emin. The exact ratio is

    rho = Kmax/Emin
        = 349588947481769989557784 / 698326154140764663610795.

It is slightly larger than one half. Use slope i=1495. The minimum
comparison, divided by (q0-i)E, is

    956348686371082087064286702548771892839193730824735972613
    /1306977071819955018199406806301590630790681239175000
    > 731725.

It occurs at h=1350, contact seven and the exact rational bend.
Every contact through the first zero tail is checked, as are both
height endpoints and both required degree endpoints. The final degree
slope is nonnegative. The same source and slope with only (2) have a
negative comparison of

    -21738877219505311161843654390090749

at the old bend. This is a negative control for that particular weaker
comparison.

Whichever constituent is omitted by the auxiliary is linear in U3.
The [retained-cap one-section theorem](retained-multisections-03f.md),
with upper factor (675,7,5), terminal body (674,6,3), source triple
(H,V,W) above and retained last cap L=17000, charges at most

    77756612555191062395483954086602141

regular labels on that removed constituent. The common nef chamber,
characteristic and original-support persistence conditions are checked.
The other constituent still needs its own removal or terminal bound.

## Additional product-count sections

With the same source, q0 and agreement, the checker also proves ten
complete-tail sections using (2). Actual index is ten, last degree two,
and height lies from d to 1350. The rows give (d,z,s,i) in order.

    (4,6,1,1657), (4,6,2,1491),
    (5,5,1,1734), (5,5,2,1560),
    (6,4,1,1820), (6,4,2,1638),
    (8,4,1,1778), (8,4,2,1600),
    (10,4,1,1737), (10,4,2,1737).

Here s=1 means an irreducible quadratic and s=2 means two linear
constituents. The tail starts at max(dD,s(4D+3)). These actual combined
classes cover a subset of the index-ten products. The checker enforces w<=2d+last, w<=d+z and
2last<=z<=floor((w+last)/2).

## Reproduction and remaining gap

    python3 -B scripts/probes/probe_product_contact_budget_03g.py
    python3 -O -B scripts/probes/probe_product_contact_budget_03g.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ProductContactBudget03g.lean

The small verifier imports the production lattice kernel and the
retained-cap degree checker. It recomputes 1,668 contact/height/degree
comparisons, exact quotient dimensions, the row-share bound and the
proper fee. No search output or saved numeric rank data are inputs.

Lean proves cofactor contact transfer, factor-count excess, finite
weighted row budgets, the shared determinant contradiction, the exact
bend and the production row-share interval. Its ten printed axiom sets
use only standard axioms. The polynomial contact, evaluation-rank and
geometric terminal arguments remain written mathematics.

The primary interpolation, all other actual classes, singular cases,
previous removals and residual components have not been assembled into
a new complete certificate at A=213500000. The original full nonjoint
requirements remain essential.
