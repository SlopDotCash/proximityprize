# A mixed fourth-jet graph and Newton vertices at half rate

For $n=2^{30}$, $k=2^{29}$, any prime $p$ at least the BLS12-381
scalar prime, every injective grid and every positive finite width,
the following written argument gives MCA safety at tolerance $2^{-128}$
through **344,347,824 errors**. The first failure is at least
**344,347,825**. This adds 156,000 safe errors to the
[three-unit reservation](mca-reserved-degree.md). At the BLS prime
the [upper bound](mca-exact-supports.md) is still 520,091,245.

## Why keep another derivative?

At the previous endpoint we could afford an intersection bound that
gave the fourth derivative a separate projective line. That treats its
coefficient as if it could use all the lower derivatives at once.
Differentiation does something more restrictive. Each fourth derivative
replaces a third derivative. The powers of the lower derivatives and
the new variable therefore compete for the same degree. Tracking that
competition makes the difference between a count above $1.87\cdot10^{38}$
and one below $1.54\cdot10^{38}$ at the largest index.

The opposite end of the argument needs a different improvement. When
only one small equation remains, the terms of one coefficient give bounds
on its order of contact. Multiple roots make some terms cancel. We keep
only the vertices of its Newton polygon, where cancellation cannot
remove the term. We also need to control labels lost when taking a
factor out of the coefficient. In MCA a single polynomial root can
serve many labels. Section 4 gives a separate count using a differential
resultant and the original nonjoint supports.

The [December abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
motivated comparing local contact with global degree. Its number-field
inequalities do not give the finite-field estimate used here. The
Newton calculation adapts [retained multiplicity](retained-722389.md)
to an independent scalar. The new points relative to the earlier
MCA proof are the common weighted graph for several active orders,
the count after removing nonlinear copies, and the use of whole
Newton edges with truncated multiplicity. We make no claim of priority
outside this sequence of arguments.

## 1. Getting to one regular factor

Let $D=k-1$, $A=729394000$, $\gamma=A-D$ and
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Select one polynomial witness per distinct bad scalar. Project all
columns to one simultaneously as in [the shared charge](mca-shared-price.md)
§1. Each chosen nonjoint support forbids a proper subspace of projection
vectors, and at most p such subspaces cannot cover all nonzero vectors.
Mark A hits on each witness. Retain its original full support for
nonjointness, including extra hits beyond the marks.

Use the notation and free chart of [the reservation proof](mca-reserved-degree.md)
§1. Write Z for the scalar, $L_y(Z)$ for the received line at y,
$T=X-y$ and use divided jets

    U = Y₀ − L_y(Z) = T v − T² W + T³ C − T⁴ E,    (Y₁,Y₂,Y₃) = (v,W,C).

Let $\nu_y$ be the T-order in this chart and $\Delta$ the maximum
termwise X-degree plus D times total jet degree. Both add on products.
For exponents $(c,s,i,j,\ell)$ of Z and the four jets write

    x=i+j+ℓ,     t=s+x,    I=i+2j+3ℓ.

Use caps $(H,V,W,L)$ on $(c+t,t,I,\ell)$, reusing W for the index
cap outside the chart. Take $(m,V,W,L)=(102,138,58,16)$ and impose

    j+2ℓ ≤ 32,   j+ℓ ≤ 26,   2j+3ℓ ≤ 53,   x ≤ 2 floor((174−t)/2).

These inequalities survive recentering $Y_0$ in either direction.
The last cap implies $t+x\le174$. We only use that linear consequence
after interpolation.

For each fixed $(i,j,\ell)$ put
$e=58-I$, $f=16-\ell$, $a=32-j-2\ell$, $b=26-j-\ell$,
$c'=53-2j-3\ell$. Take

    Y = min(2a,a+f,j+a,2b,b+f,2 floor(c'/2),floor(c'/2)+f,
            floor(2(c'+j)/3),floor((c'+j+f)/2)).

Maximize $q+\min(Y,2q,q+f,2e+i-2q,e+i+\min(j,f)-q)$ over integers
$0\le q\le\min(s,e,2\lfloor(174-t)/2\rfloor-x)$ to obtain g.
The mixed pivots of [the pooled rank calculation](mca-pooled-degrees.md)
§2 give the local rank bound $\sum (H+1-t)(m-s-g)_+$.
Writing N for population, J for the sum of t and R for this upper
bound gives

    (N,J,R) = (H+1)(694127,56495593,19804478)
                   − (56495593,5348940387,1067060031).

Since $DV<mA$, the available dimension is at least $mAN-DJ-nR$.
At $H=4032$ it is at least 4,440,412,920,966. For each witness
some irreducible factor f of a nonzero interpolant has
$\sum_{\rm marks}\nu_y(f)>\Delta(f)$ by additivity. This strict
inequality forces f to vanish on the witness. Content in X alone
cannot be strict. The maxima of each linear cap on distinct factors
add to at most the corresponding primary cap. Denote the first three
actual maxima on f by $(h,d,w)$.

At most one third-order factor has index $e\ge30$. If present, use
the same shape for its Individual section, with respective heights
$H_e$ in order from 30 to 58,

    6891 6446 6107 5821 5559 5350 5171 5004 4869 4751
    4642 4551 4473 4400 4340 4288 4241 4201 4168 4138
    4114 4094 4078 4064 4054 4046 4040 4036 4034.

Use the division argument in [the reservation proof](mca-reserved-degree.md)
§1 with lower corner $(\lceil e/3\rceil,\lceil e/3\rceil,e,1)$.
For clarity, the corner $(h_0,d_0,w_0,l_0)$ bounds height, $\Delta/D$,
index and last exponent from below. Division number u costs at most
$\gamma$ times the ordinary population with caps

    H−u h₀, floor((mA−1−u D d₀−(u−1)γ)/D), W−u w₀, L−u l₀.

Negative caps give zero. Only one division can occur here. The
minimum net dimension is 3,897,595,321,731. For the squarefree
pending product Q the last partial loses at most one unit of local
order. Its nonvanishing on regular assignments bounds their total
marked Q-order by $\Delta(Q)+\gamma$. Retain X-content in quotients
and retighten by $\gamma$ at each division. This preserves strict
vanishing on regular assignments. Before freezing, multiply a
positive-step section by the last partial to cover singular assignments
as well. This fits the freed linear caps, including $t+x,j+2\ell,2j+3\ell$.
The partial is coprime to Q by squarefreeness and the small last
degrees. A step-zero nonmultiple already covers every assignment.

Continue with basic caps and $t+x\le F$ on the outer space. Use the
ordinary rank with this additional cap from the same pooled calculation.
Subtract the largest applicable division cost, ignoring the extra
cap when counting the loss.

| Step | m,H,V,W,L,F | Alternative corners | Minimum net dimension |
|---|---|---|---:|
| Bridge | 180,9200,244,105,27,308 | (2301,1,3,1), (45,45,3,1), (5,5,15,1) | 164305693258399796 |
| Early | 350,100000,475,199,54,598 | (31,31,3,1), (3,4,9,1) | 295849778926989585895 |
| Small | 650,140000,883,370,100,1111 | (3,4,8,1) | 6901986259404489643245 |
| Middle degree | 2600,1100000,3532,1560,403,4445 | (21,21,3,1) | 446156127163759902350042 |
| Middle index | 2600,1100000,3532,1469,416,4445 | (3,4,7,1) | 1836063121314416549254846 |
| Middle pair | 2600,1100000,3532,1469,273,4445 | (2,8,6,2) | 572174655963333426250120 |

After each removal recompute the product and its triggers. Bridge
leaves $G_0=(2300,44,14)$. Freeze the cost of the product separant
for singular assignments, including intersections. Drop factors
without regular assignments. Regularity persists on subproducts
containing the assigned factor. Every remaining factor satisfies
$\Delta(f)\ge D+3k\ge4D$ by the [third commutator](mca-third-quotient.md)
§2. This pays the second coordinates 4 and 8 above. Early leaves
$(2300,30,8)$, Small leaves $(2300,30,7)$ and the three Middle tests
leave at most one regular factor, with

    3 ≤ w ≤ 6,     ceil(w/3) ≤ d ≤ 20,    d ≤ h ≤ 2300,
    1 ≤ ℓ ≤ floor(w/3)

where ℓ now denotes the actual maximum third exponent.

## 2. The graph when the Individual index is at least 52

Work over $K=\mathbb F_p(X)$, now in ordinary jets. Rescaling
by factorials preserves every cap. For an additional fourth jet
R of exponent r, use these seven linear forms on exponents of
$(Z,U_0,U_1,U_2,U_3,R)$, with t, x and I still excluding R,

    c+t+r,   t+r,   I+4r,   r,   t+x+3r,   j+2ℓ+3r,   2j+3ℓ+5r.

A body consists of nonnegative real exponents cut out by upper
bounds on those forms. Let v be the vector of their actual maxima
on f, with fourth entry zero. We use $H=4032$ and the bodies

    U = (H_e,138,58,0,174,32,53)    for the Individual section,
    G = (H,138,59,1,175,33,55)      for the graph equation,
    E = (H−1,137,56,1,173,31,52)    per k for the remaining tests.

On each reduced three-dimensional component of the proper
intersection of f and its section, run the derivative chain of
[the higher variation proof](mca-higher-variation.md) §2.
A chain ending with a scalar constraint costs at most H labels.
Otherwise let M be the last identically vanishing member before
the first generically nonzero separant $S=M_{U_b}$ where b is the
actual order of M. Exclude the two boundaries where S or the chosen
lowest-order generically nonzero jet partial of f vanishes. Their
cost is included below. All statements about derivations concern
the ambient regular graph before restricting to the component.

For $b=3$ take $Y=R$. For $b<3$ first take Y formal and later identify
it with $U_{b+1}$. Put

    T₀ = ∂X + Σ_{j<b} U_(j+1) ∂_(U_j) + Y ∂_(U_b),     T₀Y=0,
    J₀ = T₀²M,    M₀=Y,
    M_(i+1) = S T₀M_i − J₀ ∂Y M_i − i(T₀S)M_i.

Since $\partial_Y(T_0M)=S$ the graph $T_0M=0$ carries the total
derivative $T_0-(J_0/S)\partial_Y$. Thus the jet of order $b+1+i$
is $M_i/S^i$. For $b=3$ the proper cut on the cylinder is $T_0M=0$,
linear in R with generically nonzero coefficient S. For $b<3$ cut
the cylinder by $R=0$ instead and include $T_0M=0$ with $Y=U_{b+1}$
among the compatibility tests. The latter equation identifies that
retained jet with the unique ambient next jet. Both cuts fit G.
At lower order R is a dummy variable. Lift the selected point with
R equal to zero and compute its actual higher jets by the active
recurrence. At order three any vertical component of the graph cut
over $S=0$ belongs to the boundary already charged. Retain only
components meeting the chosen open.

Here is a check of the recurrence for every order. Write $u_j$ for
the seven weights of the jth jet letter, including $u_4$ for R.
Put $p_b=0$ at order three and $p_b=-u_3$ otherwise, since an
order drop requires at least one third-jet partial. Let $\sigma_b$
be the componentwise maximum of zero and $u_{j+1}-u_j$ for $j\le b$.
Relative to $P'=(H,138,58,0,174,32,53)$, the increments for the terms
of the recurrence are at most

    p_b − u_b + σ_b,      p_b + 2σ_b − u_(b+1).

Subtracting their componentwise maximum from $E-P'$ gives

| b | height | degree | index | r | t+x weight | j+2ℓ weight | 2j+3ℓ weight |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 1 | 1 | 1 | 2 |
| 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 |
| 2 | 1 | 1 | 2 | 1 | 1 | 1 | 1 |
| 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The weight **three** on R in the fifth form matters. Two shifts
from $U_0$ to $U_1$ can cost two. The R partial must recover three
for a net saving of one. The last form requires five for the same
reason. Each initial letter and S fit E. Hence $M_i$ fits $(i+1)E$
and $i\le k-1$ through the last terminal test.

Impose the compatibility equations for every retained higher jet,
the first b total derivatives and order zero of all jet partials
of f below its generic vanishing order, and the vanishing of the
jets of orders k through $k+b$. The short equations need jets only
through order six. Padding each letter to denominator $S^6$ costs at
most $7E$, also for a scalar or a unit. Since $7H<k$, every cleared
test has support in $kE$. The graph equation used as a compatibility
test at lower order also fits $kE$ directly.

The rank and persistence argument of [higher variations](mca-higher-variation.md)
§§1–2 now applies unchanged. In detail, compatibility gives the same
ambient étale coordinates. At a selected point the iterated rows of
the lower partials and of the kth jet span the b directions at fixed
scalar. A deficient span would stabilize and give a nonzero polynomial
of degree at most D in the radical of the leading variation. Strict
contact forces this polynomial to vanish at k distinct marks. The
Taylor reconstruction uses $\Delta(f)<102A<p$. Thus common components
through selected points have dimension at most one. The extra iterate
on a common curve gives a polynomial family. At least k marks persist
and interpolation makes the family affine in Z. A varying family
costs at most $n-A+1$ labels by nonjointness. The scalar segment in
$kE$ has length $k(H-1)\ge n-A+1$ and pays for such a curve by
intersecting it with that many general scalar fibres. A constant scalar
costs at most one. Use generic linear combinations of the tests over
the infinite field K for proper cuts wherever a test does not vanish
identically, retaining the components that meet the selected open.

## 3. Computing the mixed degree

Use ordinary six-dimensional Euclidean volume V. The mixed product
of six copies of a body is $6!$ times its volume. We claim the open
part of §2 costs at most

    k³ D_v D_U D_G D_E³ V = 6 k³ D_v D_U D_G V(E).                 (1)

The left hand side uses the polynomial extension from the chamber of
E. The last equality is homogeneity. We explain why **one** arbitrary
direction v is allowed.

For caps $(h,d,w,r,F,a,C)$ slice at R-exponent y in $[0,r]$.
Use the adjusted caps

    H₀=h−y,  V₀=d−y,  W₀=w−4y,  F₀=F−3y,  a₀=a−3y,  C₀=C−5y.

At both endpoints for each of U, G and E the following inequalities hold,

    H₀>V₀>W₀>0,  F₀>2W₀,
    W₀>F₀−V₀>max(W₀/2,W₀−3a₀/4),
    W₀>C₀>3a₀/2,  2a₀>C₀.

They persist on all slices by linearity. With $z=2j+3\ell$, the slice
has Jacobian $1/2$ and ranges

    0≤z≤C₀,  0≤ℓ≤min(z/3,2a₀−z),  0≤i≤W₀−z,
    x=i+(z−ℓ)/2,  x≤t≤min(V₀,F₀−x),  0≤c≤H₀−t.

The polygon in $(z,\ell)$ has four vertices. Each has two i endpoints.
The plane $x=F_0-V_0$ cuts off just the vertex $i=W_0,z=\ell=0$.
All lower endpoints have $x\le W_0/2$ and every other upper one has
$x\le W_0-3a_0/4$. The t and c endpoints have a fixed incidence
pattern. In particular the switched upper t surface adds three
vertices on edges, giving 19 vertices before c and 38 afterwards.
All vertex maps are linear in the caps. The y endpoints give 76
simple vertices with the same active normals throughout the
chamber. The description extends by continuity to $r=0$.

For the intersection argument take the projective toric variety of
this common simplicial fan over an algebraic closure. Its origin cone
gives the affine six-space chart, including all coordinate zeros.
Assign a rational divisor to each cap vector by setting the lower
coordinate coefficients to zero and using its upper bounds on the
corresponding primitive normals. All rows here are primitive. On a
simplicial fan these divisors are rational Cartier. The classes of
U, G and E are nef by the vertex description. On the open chamber
the top intersection polynomial is $6!V$ by counting lattice points
of divisible dilates. Polarization and polynomial identity extend
this formula to the linear class of v.

Use the divisor of f **first**. Even if v is outside the chamber,
the monomials satisfy its inequalities. After clearing a Cartier
denominator, the corresponding power of f gives an effective section
containing the closure of its affine cylinder with at least the
required multiplicity. Dividing back costs exactly the class of v.
All remaining intersections are against nef classes. After each
proper affine cut we may therefore discard boundary components and
excess multiplicities. The Individual section uses U. Each chosen
graph cut uses G, so the resulting degrees sum with the same bound
even for different active orders. The three further cuts use $kE$.
Earlier payments for constant scalars fit the remaining degree since
E contains the unit simplex. This proves (1) without any positivity
assumption on v. It does not license a second unrestricted direction.

For reproducibility, on a band $L\le\ell\le J$ at fixed z put
$b=W_0-z$, $q=W_0/2-(J+L)/4$. Before clipping the upper t endpoint
the integral over that band is

    b(J−L)/2 · [H₀(V₀−q) + (q² + b²/12 + (J−L)²/48 − V₀²)/2].

Integrate from 0 to $3a_0/2$ with $[0,z/3]$ then to $C_0$ with
$[0,2a_0-z]$. In the clipped corner the density of x is
$(W_0-x)^2/4$ by integrating $j+2\ell\le W_0-x$. For
$g=W_0+V_0-F_0$ subtract $(H_0-V_0)g^4/48+g^5/240$.
Finally integrate over y. The z pieces have degree at most four and
the slices degree at most five in y, so the five-node closed
Newton–Cotes rule is exact. Evaluate the sixth alternating difference
of this homogeneous polynomial at zero with directions $v,U,G,E,E,E$.
Evaluations outside the chamber are polynomial evaluations only.

For $t'=H_e-4034$, the six coefficients in (1), omitting the zero
R direction, are $k^3/8$ times the following affine functions,

    392393694
    11771268616 + 729458 t'
    61271337002 + 3785896 t'
    2029099968 + 118720 t'
    13155465190 + 830439 t'
    7879266201 + 470098 t'.

## 4. Counting the labels lost when removing a factor

Now consider the surviving factor f with $\delta=\Delta(f)<102A<p$.
The following lemma uses the original projected support, even if
only A of its sites were marked.

Let Q be primitive in $Y_0$ over $\mathbb F_p(Z)[X]$, with a
polynomial lift primitive in Z, of ordinate degree $q\ge1$, total
$(Z,Y_0)$-degree a, and $\Delta(Q)<p$. Among the chosen witnesses,
the number of labels z satisfying $Q(X,z,P(X))=0$ identically is at most

    2(2k−1) q a.                                                    (2)

By Gauss's lemma it suffices to treat an irreducible factor. Degrees
q and a add under products, so summing the individual bounds suffices.
Write Y for the ordinate, $S=Q_Y$ and $T=S\partial_X-Q_X\partial_Y$.
Since $q<p$, the generic roots are simple. At an implicit root the
ith X-derivative is $N_i/S^{2i-1}$ where

    N₁=−Q_X,   N_(i+1)=S T N_i − (2i−1)N_i T S.

The Y-degree and Z-degree of $N_i$ are bounded respectively by
$(2i-1)q,(2i-1)a$. When Q does not divide $N_k$ over
$\mathbb F_p(Z,X)$ the resultant in Y is nonzero and its Z-degree
is at most (2). A polynomial witness of degree at most D has kth
derivative zero. Even when S vanishes identically on the specialization,
differentiating the equation gives $Q_X=0$ there and the recurrence
again gives $N_k=0$. The resultant identity survives specialization
including degree drops. A nonzero X coefficient of the resultant
therefore counts the labels.

If Q divides $N_k$, extend constants to an algebraic closure of
$\mathbb F_p(Z)$. Take a simple branch above an X value avoiding
the leading coefficient and discriminant. Its kth derivative
vanishes identically, so the Taylor coefficients in degrees k
through $p-1$ vanish. Truncation at D gives a polynomial root
modulo the pth power of the local parameter. It is an exact root
because the substituted degree is at most $\Delta(Q)<p$.

All conjugates are polynomials of degree at most D in X, since
embeddings act on the algebraic constants and fix X. They exhaust
the roots by irreducibility and separability. The monic normalization
has coefficients polynomial in X over the algebraic closure and
therefore in $\mathbb F_p(Z)[X]$ by division. Primitivity makes the
leading coefficient independent of X. At a site y where
$Q(y,Z,L_y(Z))=0$ identically, one conjugate equals $L_y(Z)$ there
and hence all do. A support contained in such sites would give a
joint explanation by interpolating k values of a single branch.
Every chosen witness thus has an extra hit where
$Q(y,Z,L_y(Z))$ is a nonzero polynomial of degree at most a.
These hits cost at most na labels, within (2).

In particular, with $q\le20$ and $a\le2300$ we can set aside at most
**98,784,247,716,000** labels. A constant product costs zero. The
dependence on labels matters even for $Q=Y$. Set $L_y=0$ at $A-1$
sites and $L_y=Z-z_y$ with distinct labels at the remaining sites.
The same zero polynomial serves all $n-A+1$ labels. The common zeros
force both coordinates of any joint explanation to vanish identically,
contradicting the extra slope at the last hit.

## 5. Keeping whole Newton edges

For $g=\nu_y(f)$ choose a nonzero coefficient $H_0(X,Z,Y_0)$ of
a monomial in the three positive jets of highest index w and
shortest length j among such monomials. At $w=3$ this is the
$Y_3$ coefficient. We have $\Delta(H_0)\le\delta-jD$ and
$\deg_{Y_0}H_0\le d-j$. Every nonzero centered term $T^aU^s$
of $H_0$ satisfies $g\le a+s+t(a)$ with the following t, starting
at zero and constant beyond the last entry.

| w,j | t |
|---|---|
| 3,1 | 0,1 |
| any admissible w,2 | 0,1,2 |
| 4,3 or 5,3 | 0,2,2,3 |
| 6,3 | 0,1,2,3 |
| any admissible w,4 | 0,2,3,3,4 |
| 5,5 | 0,3,4,4,4,5 |
| 6,5 | 0,2,3,4,4,5 |
| 6,6 | 0,3,4,5,5,5,6 |

Here are details of the finite linear check. Group centered terms
by total letter count N and by local exponent $a+N-I$. With
$W'=TW$, $B'=T^2C$, $J'=T^3E$, $u=v-W'+B'-J'$ the columns after
factoring out that exponent are
$u^{N-i-b-\ell}v^i(W')^b(B')^\ell$. Output letter count and T power
determine the two block labels by subtracting output weight with
weights 1,2,3 on $W',B',J'$. At the chosen term the common exponent
is $a+s+j-w$. Enlarge the columns to $w-a\le i+2b+3\ell\le w$,
excluding top lengths below j. Dehomogenize at $u=1$ and substitute
$v=1+W'-B'+J'$. The rows through output weight $w-j+t(a)$ recover
each chosen coordinate. For a second check set $v=1$ and multiply
by the unit $u^{w-N}$ before taking rows. Integer elimination in
both bases gives the same ranks with all pivot and common factors
below $10^{40}<p$. The column set stabilizes for $a\ge w$.
This gives 78 checks in each basis.

Factor over $\mathbb F_p(Z)[X,Y_0]$ as

    H₀ = C₀ Q ∏_{m=1}^j P_m^m.

Here $C_0$ is X content. Put every primitive linear factor into Q.
For a nonlinear irreducible of multiplicity b, put one copy in
$P_{\min(b,j)}$ and the remaining $(b-j)_+$ copies in Q. Lift
primitively in Z, assigning any scalar content to $C_0$. For
$\lambda=\deg_{Y_0}Q$, $r_m=\deg_{Y_0}P_m$ we have

    j + Σ m r_m ≤ d−λ,   r_m=0 or r_m≥2.

The nonempty groups are squarefree. Set $c=\operatorname{ord}_y C_0$
and $b=\nu_{11}(Q)$, the ordinary order in $(T,U)$ over
$\mathbb F_p(Z)$. Primitivity gives $0\le b\le\lambda$. Remove
the labels of (2). On each remaining witness $\sum_{\rm marks}b\le
\Delta(Q)$ by specialization of the low Taylor coefficient identities
and nonvanishing of the substituted polynomial.

For a nonempty group of degree r, translate by $L_y(Z)$ and make
the leading coefficient a unit locally by a projective substitution
$U\mapsto U/(1+\beta U)$, clearing to degree r. Such a constant
$\beta\in\mathbb F_p(Z)$ exists by primitivity and infinitude.
This change and its inverse preserve positive weighted orders and
the exposed lower vertices. The binary discriminant changes by a
unit. Clip the resulting nonnegative root valuations at one, counting
a zero root as one. Their sum e is the ordinary order. A strictly
fractional slope $u/(u+v)$ in lowest terms occurs in groups of
$u+v$ roots by integrality of Newton edge endpoints. Call each
such group a packet $(u,v)$. Then $\sum u\le e\le r-\sum v$.

Twice the sum of pairwise minima of clipped valuations is a lower
bound for the discriminant order. In the sum over all ordered pairs,
subtract the products of the valuations. The excess vanishes against
zero or one. For two fractional packets it is $\min(uy,vx)$ after
multiplying by their lengths. The diagonal contributes e to the
sum of minima. Thus a lower bound, including diagonal packet pairs,
is

    dloc = e(e−1) + Σ_{(u,v),(x,y)} min(uy,vx).

The nonzero binary discriminant has X-degree at most
$(r-1)(2\Delta(P_m)-rD)$ by homogeneity in coefficients and ordinate
weight. Use the site credit

    B_r = rD + floor(α_r [dloc−r(r−1)/2]),
    α_r = min(D/(r−1), 2D/(3 i_r)),
    (i₂,…,i₁₃)=(1,2,2,3,4,4,5,6,7,7,8,9).

Take $\alpha_{10}=D/10$ at $w=4$ and $\alpha_9=D/8$ at $w=5$.
Each choice is constant across sites and satisfies $2\alpha_r(r-1)\le n$.
Writing $\Delta(P_m)=rD+E$, the average correction is at most
$\alpha_r(r-1)[r(D/n-1/2)+2E/n]\le E$. Consequently

    δ−Δ(Q) ≥ average_y C_y,    C_y = jD + nc + Σ m B_{r_m}.       (3)

Combine the packets of all groups with m repetitions. Start at
$(a,R)=(c,\sum v)$ and advance by $(u,-v)$ in order of increasing
slope, **moving all equal slopes at once**. Use all vertices,
including the two ends. Then

    x = c + Σ m e_m + min_vertices [R + t(a)],     g ≤ b+x.       (4)

If Q has no fractional root valuation at the site, every vertex
is realized by a term of the centered $H_0$. To see this, take a
slope strictly between consecutive distinct slopes in $(0,1)$, or
just inside either endpoint. Each lower root contributes its
valuation to the T power and each higher one contributes a U.
The roots of Q clipped to one contribute b to the U exponent.
The sum of exponents at that vertex is $b+c+\sum m e_m+R$.
Apply the coefficient bound. This argument never assumes that an
interior lattice point of an edge survives cancellation.

If Q has a fractional root valuation, it belongs to a nonlinear
factor with j retained copies. At every vertex either $a\ge j$
or $R\ge j$ from that packet alone. Since $t(a)\ge\min(a,j)$,
the minimum in (4) equals j, attained at the last vertex.
The ordinary bound $g\le\nu_{11}(H_0)+j$ suffices. The same
saturation holds for $c\ge j$.

## 6. The final sections

Use basic caps $(H,V,W,L)$ and subtract $(h,d,w,\ell)$ to get
the inner space. Write N,K for their populations, $J,J'$ for summed
jet degrees, $R,R'$ for local ranks and $M=N-K$. The ordinary chart
rank at q is the sum of $(H+1-t)(q-s-G)_+$ over jet quadruples
$(s,i,b,l)$, where for $E=W-i-2b-3l$ and $F=L-l$ the gain G is
the minimum of

    3s, 2s+F, 3E, 2E+F, E+i+F, E+i+b,
    floor((6E+3i)/4), floor((4E+2i+F)/3).

The inner rank will be subtracted, so an upper bound alone would
be insufficient. Here is a determinant check of exactness. Fix t
and the scalar exponent after centering. Let B be the allowed jet
tuples in the block and N their number. It is closed under replacing
any letter by a lower-index one. In the four scaled output letters
of §5, the substitution has outside column power $T^{t-I}$ and
constant matrix with columns $(1,-1,1,-1),e_0,e_1,e_2$. This matrix
is $(1+L)^{-1}(1+L^t)$ for the lower subdiagonal shift L, where
the superscript on L denotes transpose. In the symmetric power
the right factor preserves B by downward closure. Project the
output to B. The two triangular factors have unit diagonals.
Restoring the unscaled output adds row power $T^I$, giving projected
determinant order Nt, even with negative outside powers.

The [triangular moves](mca-pooled-degrees.md) lift to a unit
triangular change of source columns, with each column divisible
by $T^{s+G}$. The [interval count](taylor-intervals.md) gives
$\sum G=\sum(i+b+l)$ within the block. In detail, successively
compress the fibres in $x_3,x_2,x_1$ to initial intervals in

    t≥x₁≥x₂≥x₃≥0,   x₃≤L,   m≤x₁+x₂+x₃≤W.

For a surviving triple $(i,b,l)$ set $g=m-b-2l$. After the first
compression the endpoints for the old third coordinate are
$\max(0,m-x_1-x_2)$ and $\min(x_2,L,W-x_1-x_2)$. To keep b after
the second compression write $x_1=b+l+w$ and test the upper
endpoint for $x_2$ minus b, equal to $l+R$ for
$R=\min(w,i+E-w)$. The conditions become

    R≥0,  w≤i+s,  w+2R≥g,  w+R+F≥g,  g≤E+i+b.

To keep i these must hold on an interval $[v,v+i]$. This is
equivalent to $0\le v\le\min(s,E)$ and
$g\le\min(3v,2v+F,2E+i-v,E+i+F,E+i+b)$. For positive g take
$v=\min(g,s,E,2E+i-g)$, and otherwise take zero. The condition
is precisely $g\le G$. Summing over positive m gives the claimed
sum identity. The divided columns now have a unit projected
determinant, hence an integral left inverse over the power series
ring. This proves the displayed rank for every cutoff.

Use [the signed comparison](mca-shared-price.md) §2. The principal
ideal of f in the outer space is exactly f times the inner space
since the maxima add. If fewer than M independent witness rows
remain there is already a proper section. Otherwise the ratio of
complementary minors has degree at most $D(J-J')-K\delta$ and
local order at least

    marked_rows_y q − R(q) + R'(q−g).

Fix $\theta=\lfloor K/M\rfloor$ at $h=2300$ for both endpoints.
We have $0<M\theta\le K$ throughout. With fixed site data the
surpluses below are affine in h because the scalar ranges do not
truncate. Check both endpoints $h=d,2300$ before minimizing.

**Newton comparison.** Set $B_0=m+o$ with $o=\theta\lambda$ at
$w=3,\lambda<5$, $\lfloor4\theta\lambda/5\rfloor$ at
$w=3,\lambda\ge5$ and $\lfloor3\theta\lambda/4\rfloor$ otherwise.
At each site use

    q = B₀−θb,   v = q−b−round(735(d−λ)/1000),   s = R'(v+1)−R'(v).

Nearest-integer rounding here agrees with the verifier. Convexity
gives $R'(q-g)\ge R'(v)+(q-v-b-x)s$ by (4). For the marked part
use $\sum_{\rm marks}b\le\Delta(Q)$ separately on each witness.
In $K\delta-M\theta\Delta(Q)$ use (3) on the difference
$\delta-\Delta(Q)$ and $D\lambda$ on $\Delta(Q)$. It suffices
that every site state satisfy

    M B₀ A − D(J−J') + (K−Mθ)Dλ − n[R(q)−R'(v)−(q−v−b)s]
        + K C_y − ns x > 0.                                       (N)

Enumerate $0\le b\le\lambda$ and all nonempty group degrees
$r_m\ge2$ with $\sum m r_m\le d-\lambda-j$, allowing also no
groups. The recurrence in the verifier stores the least credit
for each total ordinary order and multiset of packets. It enumerates
groups in increasing multiplicity and moves each distinct slope in
one step. The coefficients $\alpha_r$ stay fixed across the sites.
Testing c only up to j is enough by saturation, since another unit
adds $nK$ to the credit and costs $ns$ with $0<s<K$.

**Direct comparison.** Keep all assignments. Set
$B_0=m+\lfloor(\theta(735d+450)+500)/1000\rfloor$ and
$q=B_0-\theta g$. Use $\sum_{\rm marks}g\le\delta+A-D$ and
$\delta\ge dD$. Test

    M[B₀ A−θ(A−D)] + (K−Mθ)dD − D(J−J') − n[R(q)−R'(q−g)] > 0.   (S)

Here $0\le g\le d+w$ by [inverse chart substitution](mca-separant-discriminant.md)
§1. In each comparison, averaging the left side over sites contradicts
the minor degree and provides the proper section.

The verifier uses the smaller $A_0=729200000$ in (N) and (S).
Their coefficients of A are positive. The margins below are the
floors of the surpluses divided by those coefficients at $A_0$.
They cover 77 pairs $(w,d)$ including both last exponents at index six.

| w | d | Test | m,H,V,W,L | Comparisons | Margin |
|---|---|---|---|---:|---:|
| 3 | 1–13 | N | 5000,60000000,6800,3000,720 | 910 | 27369 |
| 3 | 14–20 | S | 4000,100000000,5440,2960,720 | 294 | 147503 |
| 4 | 2–14 | N | 5000,60000000,6800,3000,720 | 2210 | 56287 |
| 4 | 15–20 | S | 6000,140000000,8160,4200,1080 | 270 | 45525 |
| 5 | 2–15 | N | 3000,12000000,4080,1788,432 | 3330 | 66114 |
| 5 | 16–20 | S | 4000,24000000,5440,2520,720 | 240 | 143803 |
| 6 | 2–15 | N | 1100,1500000,1496,616,158 | 7540 | 244300 |
| 6 | 16–20 | S | 1700,2300000,2312,1020,340 | 500 | 50525 |

The least margin occurs at $w=3,d=h=13,j=1,\lambda=b=0,\theta=189$.
Its numerator is 170366451409854180582285230, with coefficient of A
equal to 6224613957857255105000. The earlier stages still use A.

## 7. Counting all labels

Put $\tau=kn/A$, $B_1=2\tau+1$, $B_2=3\tau^2+B_1$ and
$C=4k^3+2B_2$. With the normalized volumes of
[the shared charge](mca-shared-price.md) §5 use

    P₂(a,d,c) = d(2a−d)
    P₃(a,d,c) = 3c(2ad−d²−ac)+c³
    P₄(a,d,c) = 3c²(2ad−d²−ac)+7c⁴/8
    P₅(a,d,c) = [360(2ad−d²)−330ac+85c²]c³/216
    J(L,U)·v = C D_v D_U P₅(L+(0,0,2))/20.

Take $P=(4032,138,58)$ and $S=J(G_0,G_0)$ for the frozen singular
assignments. As in [the reservation proof](mca-reserved-degree.md)
§4 the first direction is the actual triple on each factor. The
orders zero through two have unit costs
$B_1\nabla P_2/2,B_2\nabla P_3/3,C\nabla P_4/4$ at $(4032,138,60)$.
Allow $40H$ for all scalar ends since $2\cdot16+3+1\le40$.
Define $M(b)$ as the coordinatewise maximum of the three lower
rows, S and

    J((H,138,b),(9200,244,105))
    S + J(G₀,(100000,475,199))
    S + J((2300,30,8),(140000,883,370))
    S + J((2300,30,min(7,b)),(1100000,3532,1560)).

An earlier removal pays once. A factor frozen after Bridge pays S
and at most one subsequent removal. A survivor keeps the frozen
charge. Use e=0 when there is no Individual factor. Before paying
the terminal section, use the following bounds and add $40H$.

* At e=0 use $M(29)\cdot P$.
* For $30\le e\le51$ take the coordinatewise maximum of $M(29)$
  and $J((H,138,e),(H_e,138,58))$ and apply it to P.
* For $52\le e\le58$ write p for the six coefficients in (1).
  The remaining index is at most six. All coefficients are positive
  and the first three dominate $M(6)$. Hence use

      p·(H,138,e,174,32,53) + (58−e) M(6)₃
          + (2B₂/C) J(P,(H_e,138,58))·P.

  The last term pays for both excluded boundaries by the ordinary
  base degree estimate. Height and degree of all remaining factors
  are already paid by the first two coordinates by additivity.
  Only the exact index e is charged at the mixed rate.

If a regular factor survives, its degree and index have not been
spent on discards. Keep its frozen cost, even when (2) removes all
its witnesses. Below index 52 the degree and index rates in excess
of S are at least $14\cdot10^{34}$ and $140\cdot10^{34}$.
At or above 52 the corresponding differences $p_2-S_2$ and
$M(6)_3-S_3$ are at least $22\cdot10^{34}$ and $110\cdot10^{34}$.
Thus one can subtract the following integer before rounding up,

    (14d+140w)·10³⁴   if e<52,      (22d+110w)·10³⁴   otherwise.

For each terminal row let b be the upper end of its degree range.
At $w\le5$ f is linear in the third jet. Use the regular graph
of [the shared charge](mca-shared-price.md) §6, clearing by the
Lth power of its separant. The proper section stays nonzero on
this free graph. Formula (2) has already paid for the omitted
roots. Thus the cleared section fits

    U = (H+2299L,V+(b−1)L,W+(w−3)L).

Use $Y=(2299,b-1,w-2)$ at $w=3,4$ and $Y=(4598,2b-2,5)$ at
$w=5$. The cost is $\lceil(k+4)^3D_U P_4(Y)/4\rceil$.
At $w=6$ use the ordinary chain with body $L'=(2300,b,6)$ and
charge $\lceil J(L',(H,V,W))\cdot L'\rceil$ at $A_0$.
After adding (2) on the Newton rows these are the resulting costs.

| w | d | Ceiling |
|---|---|---:|
| 3 | 1–13 | 208693309827119394169747044370908000 |
| 3 | 14–20 | 504042789533443301624322814461682560 |
| 4 | 2–14 | 812255502536528352047257624414215840 |
| 4 | 15–20 | 2638264149208130468337399922605895680 |
| 5 | 2–15 | 2875213118812235392858209925455149760 |
| 5 | 16–20 | 7231900246847947320260666723487316800 |
| 6 | 2–15 | 4600722578867809362918633033939466112 |
| 6 | 16–20 | 9965998119052353496398497414706143205 |

All costs fit both savings even at the lower degree in each row.
Of the 204 feasible combinations with a survivor the largest total
is **153634760836510360394310642529733667757** at $e=52,w=6,d=16$.
The largest total without a survivor is
**153812955796986742648358580844193780307** at $e=58$.
This leaves **282231824971913780463573682707744178** below B.
For comparison the ordinary Individual estimate applied to P at
$e=58$ would cost 187444172363471023954434933986301973075.
This proves the stated safety bound, including smaller radii by
monotonicity.

## 8. Reproduction and proof boundary

```sh
python3 -B scripts/probes/probe_mca_mixed_graph.py
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.McaReservedDegree
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaMixedGraph.lean
```

The [verifier](../../../scripts/probes/probe_mca_mixed_graph.py) supports
individual runs with `--only` and the names initial, blocks, terminal,
recurrence and prices. It checks integer ranks and losses, local blocks
in both bases, all 15,294 endpoint comparisons, graph supports, the
volume polynomial, its seven specialized price rows and every final
charge. The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaMixedGraph.lean)
checks the packet identity, saturation and credit inequalities, net
dimensions given the counts, the cost calculations given the mixed
coefficients, and the implication for the tolerance given the counting
bound. The local algebra, ranks, persistence, and mixed intersection
argument still require formalization. The result does not determine
the exact first failure or settle the linear-budget problem.
