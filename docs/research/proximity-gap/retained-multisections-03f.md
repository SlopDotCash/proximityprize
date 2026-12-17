# Retained last-jet caps through a sequence of proper sections

This extends the one-section retained-denominator argument to any
sequence of up to four proper auxiliary cuts, including upper factor
caps. The result is a written geometric theorem with exact volume checks.
It does not assert that a single interpolation test supplies transverse
cuts, and by itself determines no production threshold.

## Common divisor cone

Let C(v;r) be the real exponent body on Z,U0,U1,U2,U3 with caps
v=(H,V,W) on scalar-plus-jet degree, jet degree, and derivative index,
and cap r on the U3 exponent. Put e=(1,1,3). On the closed cone

    H >= V >= W >= 3r >= 0

these bodies have one common normal fan, allowing boundary contractions.
Indeed slice at U3 exponent l between 0 and r. The other four
coordinates have caps (H-l,V-l,W-3l). Their endpoints are linear in
v,r and all remain in the same chamber. All vertices of the five-body
therefore vary linearly. Minkowski sums add the cap data. They give nef
rational divisors on a common projective toric refinement. Their
normalized five-volume is

    Pcap(v,r)=P5(v)-P5(v-r e),
    216 P5(H,V,W)=360(2HV-V^2)W^3-330HW^4+85W^5.        (1)

The subtracted term is the translated part with last exponent greater
than r. For rational divisors, clear denominators simultaneously before
intersection and divide the resulting homogeneous intersection number.

## The layer theorem

Use the established strict-assignment and regular polynomial witness
setup over K=F_p(X), retaining the original full nonjoint supports.
Let f be irreducible and linear in U3, with nonzero evaluated separant.
Let g=(hbar,dbar,wbar) be **upper** bounds on its three grades, with
wbar>=5. Choose ell in the cone, last cap one, dominating
(hbar-1,dbar-1,wbar-2), and large enough that all coordinates and the
initial U3 fit 2ell. Require

    (k+2)ell_H >= n-A+1.

Let Q1,...,Qs, 0<=s<=4, have upper triples u_i and last caps lambda_i,
with every (u_i,lambda_i) in the same cone. Suppose each Qi cuts
properly on every retained component after the preceding cuts. Discard
components not meeting the selected regular witnesses. Then the number
of distinct selected scalar labels is at most the ceiling of

    (k+2)^(4-s) * (4-s)!/5! *
      [D_g D_(u1)...D_(us) P5(ell)
       -D_(g-e) D_(u1-lambda1 e)...D_(us-lambdas e) P5(ell-e)].   (2)

For s=0 this is the retained direct fourfold price. For s=1 its
coefficient is 1/20, recovering the previous proper-section formula.
For s=2,3,4 the coefficients are 1/60,1/120,1/120.

To prove (2), bound the divisor f by (g,1) and each Qi by
(u_i,lambda_i) on the common toric model. Successive proper cuts give
an effective cycle of dimension 4-s, with its mixed degree bounded by
intersecting these nef divisors and 4-s copies of (ell,1). Retaining
only components on the regular open cannot increase that degree.
Polarizing (1) gives precisely (2), including **every** auxiliary last
cap in the tail. Upper caps for f are permitted here because this is a
nef divisor bound. Equality for a restricted multiplication kernel is
unnecessary.

For completeness the linear separant recurrence is

    N0=U3,
    N_(r+1)=S D0 N_r-(D0 f)partial_3 N_r-r(D0 S)N_r,
    S=f_3,  D0=partial_X+U1 partial_0+U2 partial_1+U3 partial_2.

Each step adds at most (hbar-1,dbar-1,wbar-2) to the three grades and
at most one to the U3 exponent. The four terminal equations thus fit
(k+2)(ell,1). Use the ambient fixed-scalar rank-three theorem before
restriction to any Qi. Generic terminal cuts are proper through selected
points until only curves remain. A common curve satisfies the original
linear differential equation and the terminal equations. Persistence
uses the **full original** nonjoint support and bounds its bad labels by
n-A+1. The available scalar powers pay this cost. A constant-scalar
curve contributes at most one label. The remaining 4-s terminal charges
give the power of k+2 in (2). No auxiliary is differentiated.

Independent auxiliaries modulo f are insufficient for the properness
hypothesis. For example, f=U3, Q1=U0, Q2=U0 U1 are independent modulo f, but Q2
vanishes on the component cut out by f,Q1. The theorem must not be used
to declare automatic codimension growth from a large interpolation kernel.

## A production-sized one-section price

The index-ten branch in the prior sixteenth-rate endgame is explicitly
restricted to a product of last degree one, hence to one linear factor.
Its data at A=213590000 are

    g=(1350,42,10), ell=(1349,41,8),
    u=(8000000000,611085,221488), lambda=55168.

The one-section fee from (2) is exactly

    27209357571882023862441946293266618256.

The quadratic-graph fee previously available there was
71039562669063874602455972829025330445. This is a component-level
saving of about 61.7%. Other
classes, earlier removals, singular assignments and all interpolation
comparisons still need payment in a complete operational replay.

## Verification and the denominator guard

    python3 -B scripts/probes/probe_multisection_prices_03f.py
    python3 -O -B scripts/probes/probe_multisection_prices_03f.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/RetainedMultiSections03f.lean

The probe imports the existing exact derivative/lattice kernel and uses
an independent elementary retained-population sum for sixteen controls.
It checks all five layer coefficients on all six residue classes, with
divisor directions cleared by six. A raw third
or higher alternating difference can retain periodic terms at the same
degree as the desired intersection coefficient. The proof above uses
nef intersections of cleared divisors.
The probe also checks the literal one-section fee. Lean checks tail
additivity, the divisor cone, a shared-source degree-budget implication,
and both ceiling inequalities for that fee. Geometry and properness are
written inputs.
