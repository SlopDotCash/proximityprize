# A linear-in-length count after an algebraic coefficient section

**Branch theorem.** At the rate-1/8 production parameters

    n=1073741824, D=134217727, A=321942000,

any family of original nonjoint MCA witnesses supported on a nonzero
coefficient equation B(X,Z,Y) of total (Z,Y)-degree at most 558,
Y-degree at most 9, and X-degree at most 9D+32000000 has at most

    2553144925113

distinct scalar labels. This holds on every injective grid over every prime
at least the BLS scalar prime. The four coefficient-section branches
E3/E2d/E6/Q2 of [the joint-budget proof](joint-contact-budget.md) fit these
caps. Its coefficient alternative can thus be counted directly, instead
of paying the third-order intersection price (for example
1348464933698906359946813904000 in E3/E2d).

For fixed coefficient caps and fixed agreement and message rates this is
O(n), replacing an O(n^3) proper-section estimate on these branches.
The [extended eighth-rate argument](off-core-eighth.md) uses the same
general theorem at a lower agreement count and a larger X-degree cap.

The mechanism uses one denominator filtration along the algebraic branch.
There are just two outcomes: a nonzero scalar eliminant, or a generic
polynomial family. Both are counted. Singular specialized witnesses are
included without dividing by their separant. No common agreement support,
characteristic-zero transfer, or finite-field sampling assertion is used.

## 1. General statement

Work over an algebraically closed field k of characteristic zero, or prime
characteristic p. Let D>=0, A>D, and let n distinct physical sites carry
received affine lines L_x(Z)=u0(x)+Z u1(x). A selected witness is one
polynomial P_z(X) of degree at most D for each distinct scalar z, with at
least A agreements and its original support retained for nonjointness.

Let B be a nonzero polynomial with

    deg_X B <= a, deg_Y B <= b, deg_(Z,Y) B <= H.

In positive characteristic assume p>b, p>D and p>a+bD. Suppose every
selected witness satisfies B(X,z,P_z(X))=0 identically. Put

    C >= max(1, (4D+2)b-2D, n/(A-D)).

For b>=1 the population is at most

    H C + b(n-A+1).                                      (1)

If b=0 the population is at most H. An affine head is counted using the
original nonjoint support. For base-field labels, a head defined over an
algebraic extension and containing two base-field witnesses is defined
over the base field, by interpolation in those two labels. A head with
only one selected label is harmless. Thus (1) applies directly over the
production prime field, and after the inherited nonjoint scalar projection
at every positive width.

Here and below factorization is over k[X,Z,Y], not just over k(X)[Z,Y].
Degrees in X, Y and (Z,Y) add on products. Each witness lies on at least one
irreducible factor. Repeated factors can be discarded. Y-independent
factors cost at most their Z degree: one nonzero X-coefficient already
bounds the scalars where the specialization vanishes identically.
It remains to count a positive-Y-degree irreducible factor F of actual
Y-degree q and total (Z,Y)-degree h.

## 2. One cleared derivative filtration

Write S=F_Y and let delta be differentiation with respect to X in the
separable function field F=0, fixing Z. Define polynomial numerators

    N_1=-F_X,
    N_(j+1)=S^2 (N_j)_X-S F_X (N_j)_Y
             -(2j-1)N_j(S S_X-F_X S_Y).                  (2)

Then delta^j Y=N_j/S^(2j-1). The **same polynomial identity** on a
specialized polynomial section is

    N_j(X,z,P_z(X)) = S(X,z,P_z(X))^(2j-1) P_z^(j)(X).   (3)

To prove (3), differentiate F(X,z,P_z)=0, then induct using the product
rule. During the induction multiply the chain rule by S and replace
S P_z' by -F_X. No inverse of the specialized S is ever used. Thus (3)
also holds when S(X,z,P_z) is the zero polynomial. In particular N_(D+1)
vanishes on **all** selected sections, singular or regular.

The common filtration, valid for all j>=1, is

    deg_Z N_j <= (2j-1)h,
    deg_Y N_j <= t_j=(2j-1)(q-1)+1,
    deg_(Z,Y) N_j <= H_j=(2j-1)h-2j+2.                  (4)

The initial bounds follow from N_1=-F_X. Each term of (2) adds at most
2h in Z degree, 2(q-1) in Y degree, and 2(h-1) in total (Z,Y) degree.
Zero numerators cause no difficulty. This keeps all levels in one
filtration; it does not multiply a separate worst-case cost for each jet.

## 3. The nonzero-eliminant branch

Set j=D+1. If F does not divide N_j over k(X,Z)[Y], the resultant
R(X,Z)=Res_Y(F,N_j) is nonzero. Every selected scalar is a root of every
X-coefficient of R by (3). This remains true at degree-dropping
specializations, using the polynomial Sylvester identity. Choose any
nonzero X-coefficient. Hence the number of labels is at most

    h((4D+2)q-2D).                                     (5)

Indeed the rectangular bound on scalar degree is
q(2j-1)h+t_j h. If N_j has Y-degree zero the same assertion follows from
R=N_j^q. If N_j is identically zero, this is the other branch, not (5).

The shared total-degree filtration gives the sharper **stair bound**

    deg_Z R <= h((4D+2)q-2D)-(2D+1)q^2.                 (6)

For actual Y-degree t of N_j, the coefficient of Y^i has Z-degree at most
H_j-i, and that of F has degree at most h-i. Every resultant monomial
has q numerator coefficients, t factor coefficients and total Y-index
qt. Its scalar degree is therefore at most q H_j+t h-qt. Since h>=q,
this is nondecreasing in t; substitute t<=t_j. Equation (6) follows.
Formula (1) uses the looser (5), making the aggregation immediate.

## 4. The zero-eliminant branch is a polynomial family

This is the essential rank-loss classification; simply assuming the
resultant is nonzero would be wrong. Irreducibility of F implies that
zero resultant means F divides N_j and delta^(D+1)Y=0 in its function
field. Extend the constant field k(Z) to its algebraic closure C and
choose any branch. Separability in Y follows from q<p (or characteristic
zero). Choose a finite X=x0 where the branch is etale and Y is finite.
It has a unique formal series y(T) in C[[T]], T=X-x0.

In characteristic zero, delta^(D+1)y=0 makes y a polynomial of degree at
most D. In characteristic p the same conclusion does **not** follow
without a size guard. The exact conclusion first is

    y(T) = P(T) mod T^p,    deg P<=D.

For D+1<=s<p, the coefficient of T^(s-D-1) in the (D+1)-st derivative
is the coefficient of T^s multiplied by a product of nonzero integers
below p. It must vanish. Substitution gives F(x0+T,Z,P(T)) divisible
by T^p. But its degree in T is at most a+qD<p. It is zero identically.
The unique etale lift at x0 then equals P. Thus the original generic
root is a polynomial in X of degree at most D over C. This proves the
claim for every branch, including inseparable-constant concerns after
passing to the algebraically closed constant field.

The strict guard is necessary. In characteristic 5,
F=Y^2-X^5-Z has F_X=0, yet has no polynomial root over the algebraic
closure of k(Z), since a square cannot have odd X-degree five. Here
p>a+qD fails for D=0. The production guard has enormous slack.

## 5. Counting the generic polynomial family without a surface theorem

Write the generic root as sum c_i X^i, i<=D. Its coefficient field
L=k(Z,c_0,...,c_D) is finite separable over k(Z). Indeed, choose D+1
distinct constant values of X avoiding the zeros of the leading coefficient
and the Y-discriminant of F over k(Z). This is possible because F is separable
in Y and k is infinite. The values of the polynomial root there are separable
over k(Z). Vandermonde interpolation puts the coefficients in their finite
separable compositum. The degree of L over k(Z) is q since
conjugates of the coefficient vector and conjugates of the polynomial
root are exactly the same orbit. Consequently

    L(X)=k(X)(Z, sum c_i X^i).

Let C0 be the smooth projective curve of L. The linear series generated
by 1,Z,c_0,...,c_D, normalized by its common pole divisor, has degree h.
Here is the degree argument in detail. Over k(X), the three sections
1,Z,sum c_i X^i define the normalization map onto the projective plane
curve of F, of degree h. It is birational by the displayed field equality.
They have no base point: possible poles of the coefficients are constant
points of C0, and the highest pole coefficient of sum c_i X^i cannot
cancel because X is transcendental. A generic plane line therefore
pulls back to a divisor of degree h, which is the degree of the stated
coefficient linear series as well. In particular every nonzero
function sum c_i x^i-u0(x)-Z u1(x) has at most h zeros on C0, counted
outside its poles.

Every selected finite polynomial section lifts to a point of this
normalization. Because its Z value is constant and C0->P1_Z is finite,
the lift is a constant point of C0. All c_i are regular there: a pole
in one would give a pole in sum c_i X^i, inconsistent with the finite
polynomial ordinate. Its specialization is exactly P_z. This also
handles singular points of the plane curve; pick any lift. Distinct
scalar labels give distinct chosen points.

Call a physical site a core if that function is identically zero on C0.
All witnesses agree on every core, with no missed-core correction. If
there are D+1 cores, polynomial interpolation in X forces the generic
polynomial to be a(X)+Z b(X), deg a,deg b<=D. Irreducibility makes F an
affine polynomial head. Otherwise there are at most D cores. Each
noncore site serves at most h chosen points, so

    M(A-D) <= hn.                                      (7)

This is a curve-degree argument, with no Hodge index, no irreducibility
specialization theorem, and no characteristic transfer input. The generic
family can have arbitrary algebraic dependence on Z; it need not be
rational in Z. For example Y^2-Z X^2 has zero second-derivative resultant
and generic roots +/-sqrt(Z) X. It is an explicit test of this branch.

For an affine polynomial head, let c be the size of its joint core.
At each site outside the core at most one scalar agrees. Every nonjoint
witness needs at least max(1,A-c) such agreements. Thus
M max(1,A-c)<=n-c, implying M<=n-A+1. This is the sole use of nonjointness.
Summing (5), (7), vertical factors and at most b heads proves (1).

## 6. Production application and verification boundary

The prior joint-budget argument already produces one nonzero B vanishing
on every assigned witness of each relevant coefficient branch. Q and R
have Y-degree at most eight; C has at most nine. Their total (Z,Y) degree
is at most 558. The shared-budget inequalities give excess at most
32000000, and all their X-degrees fit 9D+32000000 (the E6 cap is smaller).
The field guard here is merely

    a+bD <= 2447919086 < P_BLS.

Take C=4563402736. It exceeds n/(A-D) and one. Formula (1) is exactly
2553144925113. The proof counts each coefficient branch's labels directly;
it does not assume B is smooth, irreducible, separable at a chosen witness,
or a new strict differential factor. It introduces no new lower-order
or singular fee on this branch.

[The verifier](../../../scripts/probes/probe_algebraic_section_descent.py)
is self-contained exact standard-library Python. It checks cleared
identities on polynomial sections including identically singular fibers,
all degree inequalities in those examples, an actual nonzero eliminant,
nine algebraic generic polynomial families, the characteristic trap,
a received-line incidence example, and the production arithmetic.
The long order D+1 is handled by the proven recurrence and degree formula,
not by expanding a 134-millionth derivative. The small examples are
regression controls, not the proof of a production bound.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/AlgebraicSectionDescent.lean)
checks cleared recurrence identities in every commutative ring, their
iteration and singular-fiber consequence, the characteristic-p Taylor
coefficient gap, degree/order forcing of a zero polynomial, the staircase
identity, scalar root counting, incidence arithmetic and production integers.
The 22 theorems and the recursive definition use only subsets of propext,
Classical.choice and Quot.sound. The implicit-chain specialization, curve normalization and
linear-series argument, coefficient-section existence, and full operational
assembly remain written, not kernel-checked here.

    python3 -B scripts/probes/probe_algebraic_section_descent.py
    python3 -BO scripts/probes/probe_algebraic_section_descent.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AlgebraicSectionDescent.lean

Both Python modes pass 892 explicit checks.

## What this does and does not unlock

This replaces a third-order count by a linear one whenever an algebraic
coefficient section is forced. It also classifies the rank losses of that
eliminant, rather than leaving an integrable residual. Two coefficient
sections may first be replaced by their gcd: if the gcd is one, their
ordinary Y-resultant already pays for the labels; otherwise the theorem
applies to the common factor. No independent budget is required at every
jet level.

Repricing this alternative alone leaves the direct quadratic and other
removal branches. The [extended calculation](off-core-eighth.md) addresses
them by changing the interpolation sources and the contact estimates.
