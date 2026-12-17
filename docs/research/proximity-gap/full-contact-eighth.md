# Price every contact order in the quadratic eighth-rate branch

This strengthens the Q2 coefficient branch of
[the complete eighth-rate proof](off-core-eighth.md).
It uses the same primitive-factor moments and the same signed determinant,
but retains their compatibility at every contact order. The finite certificate
is in `q2_full_contact_checks` in the [coefficient tests](../../../scripts/probes/eighth_contact_sections.py).

## The top quadratic coefficient sees every contact

Let f have derivative index at most six, last degree two, and total jet
degree at most ten. Put P=[U3^2]f. The index bound makes P a polynomial
only in X,Z,Y, and its Y degree is at most eight. At a site center set
T=X-x and translate Y by the received affine line. Let g be the contact
under the free chart

    Y=Tv-T^2u+T^3w-T^4e,  (U1,U2,U3)=(v,u,w).

Then, for the local weight giving T weight two and Y weight one,

    nu(P) >= g                                           (1)

for **every** g, not only contacts five and six.

First prove the ordinary tail ord_(T,Y) P>=g-2. With H the second Hasse
coefficient in Y and E the first Y coefficient of the term linear in
w, the quadratic chart coefficients have the form

    [w^2]fbar=P(Tv)+T^3 E+T^6 H,
    [w e]fbar=-T^4 E-2T^7 H,
    [e^2]fbar=T^8 H.

Consequently

    T^2[w^2]fbar+T[w e]fbar+[e^2]fbar=T^2 P(Tv).          (2)

This is an integral identity, checked in Lean over every commutative
ring. If T^a Y^s occurs in P, it implies a+s+2>=g. For a>=2 this
already gives 2a+s>=g. Only a=0 and a=1 remain. For each s=0,...,8,
the verifier constructs an exact row combination in the full free-chart
matrix at order 2a+s+1 which recovers that source coefficient. These
**18 identities** have common denominator 20, invertible at every stated
prime. The chart preserves total degree in Y,v,u,w,e, so the homogeneous
block of degree s+2 contains every possible cancellation; higher-degree
blocks cannot affect this coefficient. They cover any larger g by truncation. This proves (1) without
sampling contact orders or extrapolating from a finite maximum g.

## The actual costs left by the determinant

Keep the old Q2 source, factor degree ten and anchor delta0=10D. At each
height endpoint 128 and 560, all contacts through the zero tail give

    M_g(A0,delta0) >= ell(min(g,5)),
    partial_delta M_g >= beta=1/1000,

where A0=321974000 and

    ell=(9297633,6054617,3524735,1693348,540268,9728).

The 70 exact inequalities are checked after clearing their positive
denominators. Height affinity gives the intervening heights. Once both
local ranks are zero the expression is constant in g, so the tail is
included. Write delta=10D+E, E>=0, and t=A0-A. If the proper auxiliary
is absent, the original determinant argument gives

    sum_x M_gx(A0,10D) <= n(t-beta E).                    (3)

## A local inequality paid by global moments

Factor nonzero P as V product_e H_e^e over the scalar function field.
Let d_e=deg_Y H_e, u_e=Delta(H_e)-Dd_e and a=sum_e e d_e. The
weighted budget is

    deg_X V+sum_e e u_e <= (8-a)D+E.

At a site let v=ord_x V and m_e=nu(H_e). Primitivity gives
0<=m_e<=d_e. Equation (1) says g<=nu=2v+sum_e e m_e. Since ell is
nonincreasing, the local determinant margin is at least ell(min(nu,5)).

Use the 67 degree-eight dual rows from the earlier coefficient argument.
For each partition they give a nonnegative polynomial in local debits

    price(v,m)=v0 v +sum_e dcoef_e p_e(m_e)
                        +sum_(e<f) c_ef m_e m_f,

where p_e(m)=m for d_e=1 and m(m-1) otherwise. Let lambda be the
common weighted-excess price of that dual. The off-core first moment is
mixed into the linear terms with its previously checked allowance. The
global bound is

    sum_x price(v_x,m_x) <= base+lambda E.                (4)

This still has the on/off-family qualification from the [off-core argument](off-core-contact.md). If the
family off P is larger than the linear interpolation price, every first
moment used in (4) holds simultaneously. Labels on P are counted by the
algebraic-section theorem. Both sides are paid in the completed cascade.

For each partition the new table supplies nonnegative rational c and b
such that

    ell(min(2v+sum_e e m_e,5))+c price(v,m) >= b,          (5)
    c lambda <= n beta.                                 (6)

Every allowed m_e and v=0,1,2,3 is checked: **1736 states** in total.
For v>=3 the ell term is already constant and the nonnegative vertical
charge only increases, so this covers the infinite vertical tail.
All old and mixed excess payments are rechecked as well.

Summing (5), using (3) and (4), gives

    n t >= n b-c base+(n beta-c lambda)E
        >= n b-c base.                                  (7)

The new finite certificate has b-c base/n>t for every partition, hence a
contradiction. At A=321908206 and t=65794 the minimum strict normalized
gap is

    212028797/3400 > 62000,

at partition (1,1,1,1,1,3). This is a **branch margin**, not an independent
production threshold: the other cascade rows must also pass at A.

## Why the binary contact bound lost so much

For partition (5), the local state with no primitive core and vertical
order two can have contact at most four. Its determinant margin is at
least 540268, but its vertical moment has already paid two-thirds of the
old high-contact cover. The binary argument discarded that compatibility.
The new row uses c=1591620 and b=1601348. It checks that state's complete
cost together with the contact margin, alongside all other states. It
does not charge two independent budgets or assume independent contacts.

The data were found by exact one-dimensional lower-envelope optimization.
The verifier reads no optimizer output: all 67 rational rows are embedded
and checked directly. Optimality of these rows is neither used nor claimed.

## Verification boundary

    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore --only coefficients
    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore --only controls
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthContactTail.lean

The integrated verifier additionally replays the inherited coefficient
identities, all other factor cases, source cuts and budget coverage. Lean
checks (2), the ordinary-to-weighted tail arithmetic, and the abstract
budget deduction (7) and its contradiction. Coefficient interpretation,
factor geometry and the operational assembly remain written mathematics.
The exact prize threshold is not determined by this branch improvement.
