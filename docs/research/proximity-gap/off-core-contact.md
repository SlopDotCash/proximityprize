# A second equation on the complement of a coefficient core

This continues [algebraic section descent](algebraic-section-descent.md).
At rate 1/8, the five coefficient cases of the [joint contact
budget](joint-contact-budget.md) have a population alternative of fewer
than **3,000,000,000,000 labels at A=321921000**. This lowers the required
agreement count for these cases by 21,000. The [extended
calculation](off-core-eighth.md) covers a sixth case, lowers the count
further and changes the remaining sources.

The new equation is interpolated on the complement of a core shared by the
coefficient factor. The witnesses' agreement sets need not be shared, and
their original nonjoint supports are kept for counting. In particular,
nonjointness is never asserted after puncturing to the complement.

## 1. The off-core interpolation lemma

Let a nonzero linear-in-Y polynomial H(X,Z,Y) have weighted degree D+u,
u>=0, and let c be the number of sites where

    H(x,Z,L_x(Z))=0 identically in Z.

Take a family of selected polynomial witnesses, all nonzero on H. Each
H(X,z,P_z(X)) is a nonzero polynomial of degree at most D+u. Consequently
each witness has at least

    t=A-D-u

agreements on the common complementary grid of size m=n-c.

Fix an integer scalar height J>=1. If t>D, consider polynomials Q(X,Z,Y)
linear in Y, with total (Z,Y)-degree at most J and (X,Y)-weighted degree
at most t-1. Their coefficient space has dimension

    (J+1)t + J(t-D).                                    (1)

Require Q(x,Z,L_x(Z))=0 as a polynomial in Z at each of the m sites.
There are at most m(J+1) linear conditions. If (1) is larger, a nonzero Q
exists and vanishes identically on every selected witness: its evaluation
has degree below t and at least t distinct roots.

Apply algebraic section descent to this Q, using the original A hits on
all n sites. Its Y-degree is at most one, X-degree at most t-1 and total
(Z,Y)-degree at most J. At production parameters its population is at most

    T_J = J(2D+2)+(n-A+1).                               (2)

If Q is independent of Y, one nonzero X-coefficient bounds the labels by J.
The generic-family coefficient n/(A-D) is smaller than 2D+2, and the
characteristic guard is t-1+D<p. Thus a family larger than T_J must satisfy

    m >= ((2J+1)t-JD)/(J+1).                             (3)

If t<=D, (3) is automatic: its right side is at most t, while m>=t.
This includes negative t. Hence no case has been omitted.

Equivalently every family above (2) satisfies the new core bound

    c <= n-2A+3D+(A-2D)/(J+1)+(2-1/(J+1))u
      <= n-2A+3D+(A-2D)/(J+1)+2u.                      (4)

The old one-witness bound is c<=n-A+D+u. Equation (4) improves its
intercept by J(A-2D)/(J+1), but costs one more unit of excess. At J=1023
and A=321921000 the gain is exactly

    27357856779/512 > 53 million sites.

This is not a claim of independent contacts. It comes from a single
coefficient-space rank inequality on a common complement, followed by the
single global derivative filtration of the preceding note.

## 2. Spend only the unused excess price

Keep each of the 79 exact local dual certificates from the predecessor.
For multiplicity group e, degree d_e, its diagonal dual coefficient is
v_e. Only groups with d_e=1 use the first moment. Let lambda be the
certificate's common weighted-excess price, and let r_e be the old total
coefficient of that group's excess u_e, including the cross-resultant
terms. The old check is r_e<=e lambda.

For v_e>0 and d_e=1 put

    theta_e=min(1,(e lambda-r_e)/v_e).

Otherwise put theta_e=0. Use the convex combination with weight theta_e
of (4) and the old first moment. Its intercept decreases by

    v_e theta_e J(A-2D)/(J+1),                           (5)

and its excess coefficient increases by at most v_e theta_e. Thus it
still fits **the same** e lambda budget. The local cover, vertical-content
price, discriminant budgets and cross-resultant budgets are unchanged.
All mixtures are exact rationals.

For the formerly limiting degree-eight partition (5), theta=2/3: only
that fraction of the improved moment fits its existing excess price.
Increasing lambda instead would lose some of the benefit. For the
contact-four partition (4), the whole improved moment fits.

Use the predecessor's same joint charge for contact defects and weighted
excess. Its bound becomes

    good <= new_base + lambda E,
    outside + lambda E <= (drop-alpha) max(n/F,lambda/beta).

The following exact slacks result at drop=53000, A=321921000. The
ordinary coefficient column uses the unchanged truncated local identities
and hit-deficiency charge.

| Case | n minus the new high-contact bound | Ordinary coefficient root slack |
|---|---:|---:|
| E3, degree 11 | 5026622763939/219904 | 11574991891/859 |
| E2d, degree 10 | 5026622763939/219904 | 11574991891/859 |
| E6, degree 6 | 22074697437983/227840 | 31201975179/445 |
| E6, degree 7 | 22074697437983/227840 | 31201975179/445 |
| Q2, degree 10 | 18323925403/135936 | not used |

All are strictly positive. There are 225 global partition comparisons.
The worst partitions remain (5) and (4). The same certificate fails Q2
at drop=54000; no extrapolation beyond the checked range is asserted.
The slacks improve with A on this interval: each improved base decreases
with A, the defect allowance decreases, and ordinary root counts increase.

## 3. Count both sides of the coefficient equation

The conclusion differs from the joint-budget argument. The new first moment
uses a **large family**, so it does not prove that a coefficient vanishes
on every witness from one nonvanishing witness.

Instead, if Q=[U1 U2 U3]f is a nonzero polynomial (or R=[U2^3]f if Q=0),
partition the assigned family into those on and off that coefficient.
The on-coefficient family has, by algebraic section descent, at most

    T_B = 558((4D+2)9-2D)+9(n-A+1) = 2553145114113.

The X-degree guard is now at most 9D+53000000; it is still far below the
production characteristic. If the off-coefficient family exceeds T_1023,
every linear multiplicity group simultaneously satisfies (4). The table
then contradicts the failed signed comparison. Thus the off family costs
at most

    T_1023=275361292313.

The sum is **2828506406426**, strictly below 3,000,000,000,000. This is a
single on/off split; there is no extra factor for the number of groups.
For Q2 use its nonzero [U3^2] coefficient in the same way.

If Q=R=0 as polynomials, actual combined degree three makes C=[U2 U3]f
nonzero. The unchanged ordinary root-count column forces C to vanish on
all witnesses, so the T_B bound suffices directly. Thus the coefficient
branch population is always below the displayed 3-trillion price.
On the other branch the original proper auxiliary and its original fee
remain valid. That fee is much larger than 3 trillion and pays for either
alternative. No singular-fiber exclusions or punctured-nonjoint assumptions
are introduced.

## 4. Reproduction and limits

    python3 -B scripts/probes/probe_off_core_contact.py
    python3 -BO scripts/probes/probe_off_core_contact.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AlgebraicSectionDescent.lean

The new standalone standard-library verifier embeds only the 79 small
rational dual rows as data. It checks their full local covers, old and new
excess payments, every mixture, 225 global comparisons, small exact source
counts, all trivial cases, and both production population prices: 6,857
explicit checks in either Python mode. The [integrated replay](off-core-eighth.md) checks the original
coefficient identities together with the new schedules.

The Lean file additionally proves the source count identity, the t<=D
case, the strengthened moment arithmetic, convex mixing and exact total
price. Its five off-core theorems use only the standard
axioms. The existence of the interpolant and the geometric count are
written arguments.

At A=321921000 the old complete cascade fails its Primary source and
signed E1/E4a tests, even though the five improved coefficient cases pass.
The old Primary source alone needs A>=321933323. Those failures concern the previous source choices only.
