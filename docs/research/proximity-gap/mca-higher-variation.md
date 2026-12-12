# Higher variations and the degree of the regular graph

For $n=2^{30}$ over a prime field at least as large as the BLS12-381
scalar field, any injective grid and every positive width, the following
are sufficient for MCA safety at tolerance $2^{-128}$.

| Rate | Required agreements $A$ | First failure at least | Gain over [height transfer](mca-multiplicity-transfer.md) |
|---|---:|---:|---:|
| $1/4$ | 486,600,000 | **587,141,825** | 424,917 |
| $1/8$ | 323,370,000 | **750,371,825** | 1,127,023 |
| $1/16$ | 214,950,000 | **858,791,825** | 996,738 |

These are computer-assisted written lower bounds. Section 7 distinguishes
the Lean results from the remaining written and computational steps.
The two benchmark primes with linear label budgets are outside this range.

## Why keep the lower partial derivatives?

At a simple solution the linearized equation constrains how the message
can change with the challenge fixed. At a multiple solution that entire
equation can disappear. The first nonzero homogeneous term still carries
information at the same agreement sites. To recover it one must keep
the linearizations of **all** partials one order below that term.
Testing only the value of the homogeneous form on a single direction
would confuse a zero with a direction in its radical.

This gives a common argument on the singular intersection, independent
of its scheme multiplicities. It also applies to the lower-order
product. Separately, the equations of the remaining regular graph
already impose two sets of linear relations among high-degree monomials.
Subtracting those dimensions, and adding back their intersection once,
bounds the degree needed for the last four equations. Both changes
save enough of the finite label budget to use larger interpolants.

We use [third-order interpolation](mca-third-quotient.md), the
[paired weight formula](mca-third-flags.md) and the
[two-stage argument](mca-two-stage.md) with the changes proved below.
The new comparisons are with those arguments in this repository.

## 1. A strict factor at an arbitrary multiplicity

As in [the assignment step](mca-third-quotient.md#2-strict-factors-and-fixed-scalar-variations),
work with one scalar witness per bad label. Write $k$ for the dimension,
$D=k-1$, $K=\mathbb F_p(X)$, $L_x(Z)$ for the received line at $x$,
and $JP$ for the ordinary derivatives of $P$ starting at order zero
through the active order, at most three. A witness $(z,P)$ with $A$
chosen agreements $I$ has an assigned irreducible factor $f$ satisfying
$$
 \Delta(f)<\sum_{x\in I}m_x,\qquad m_x=\nu_x(f).
$$
Here $\Delta$ is degree with weights one on the site variable, $D$ on
each jet and zero on the scalar. The factor vanishes identically on
the witness. Pure scalar factors are charged separately. We keep the
original full witness set for proving badness.

Use an independent polynomial variable $Y$. Let $G$ be the first
nonzero homogeneous term of $f(Y,z,JP+V)$ in jet displacements $V$,
of degree $r\ge1$. Each coefficient has degree at most $\Delta(f)-rD$.
For $t=Y-x$ the contact substitution implies
$$
 t^{m_x}\mid G(J(tU))
$$
for arbitrary $U$. Indeed vary the input by a formal multiple of $tU$
and take the coefficient of that multiple to power $r$. The substitution
works over polynomial parameter rings by the backward Taylor identity.

Take a nonzero coefficient $b$ with lexicographically greatest exponent
tuple, starting at the highest derivative. Jets of a generic cubic $U$
are independent coordinates over the polynomial ring in $Y$ by the
triangular Taylor matrix with factorial diagonal. The substitution
$(tU)^{(i)}=tU^{(i)}+iU^{(i-1)}$ only lowers indices. The leading
coefficient thus becomes $t^r b$, and $t^{m_x}\mid t^r b$.
If $s$ sites have $\operatorname{ord}_x b<m_x$, then
$$
 \sum_{x\in I}m_x\le\deg b+rs\le\Delta(f)-rD+rs .
$$
Strictness forces $s\ge k$. Everything in this argument remains valid
over an extended constant field.

**Radical.** Suppose the polarized form of $G$ has $JQ$ in its
radical for a polynomial $Q$ of degree at most $D$. At $Q(x)\ne0$
replace a generic cubic $U$ by $U-U(x)Q/Q(x)$ without changing
$G(JU)$. The latter now has full contact at $x$. Independence of
the jets implies that $b$ itself has full contact. Thus $Q$ vanishes
at all $s\ge k$ sites and is zero. Equivalently the linearizations
of the order-$(r-1)$ jet partials of $f$ have no common nonzero
polynomial direction of degree at most $D$. All needed factorials
are units because the primary degree is below $p$.

**Persistence.** Let $P_*(Y),Z$ be a polynomial family on an integral
curve over $K$, regular at the chosen witness and specializing there
to $P,z$. Suppose $f$ and all jet partials of order below $r$ vanish
identically on this family as polynomials in $Y$. At a hit $x$ which
does not persist, set
$$
 a=(L_x(Z)-P_*(x))/U(x)
$$
for a generic cubic $U$. This function is generically nonzero and
specializes to zero. Now $P_*+aU$ hits $x$. Divide the resulting
$f$-value by $a^r$. The expansion starts in degree $r$, so the quotient
is regular at the witness. Divisibility by $t^{m_x}$ over the function
field survives division since $a$ is independent of $Y$. It survives
specialization by monic division. The specialized value is $G(JU)$.
This implies full contact for $b$ at every nonpersistent site, so at
least $k$ hits persist. They determine an affine family $P_0+ZP_1$
by interpolation. Its bad labels number at most $n-A+1$ by the
[noncore-site count](mca-third-quotient.md#rank-three-and-the-last-curve).

## 2. One degree bound on the singular and order-two pieces

Use the primary embedding and its volumes $P_i$ from
[section 4 of the third-order proof](mca-third-quotient.md#4-exceptional-solutions-and-the-cost-of-removal).
Put $\theta=kn/A,\ B_1=2\theta+1,\ B_2=3\theta^2+B_1$.
The exceptional cost **before removals** is at most
$$
 E=5h_0+(P_3+P_2)(4k^3+2B_2)+P_1B_2+P_0B_1 .
\tag{1}
$$

To see this, take either a reduced $K$-component $C$ of the intersection
$G_3=(G_3)_{U_3}=0$ or one of $G_2=0$. These are the squarefree
products in the original assignment. Denote the relevant product by
$F$. The components have dimension at most three and the sum of their
degrees is at most $P_3+P_2$ by the proper intersection and hyperplane
bounds in that proof. Write $e=\deg C$. For order two use only the
three jets through order two in what follows.

Start the original derivative chain with $(G_3)_{U_3}$ or $G_2$.
The terminal scalar roots are already included in $5h_0$. Otherwise
take the last identically vanishing member $R$ before the first proper
cut on $C$. Its actual order is $j\le3$ and $s=R_{U_j}$ is nonzero
generically. Pay for $s=0$ by $eB_2$ using the original
[lower-dimensional descent](mca-third-quotient.md#descent-on-singular-loci).
For each factor $f$ of $F$ let $r_f$ be the minimum order of any
jet partial nonzero generically on $C$, allowing order zero. It
exists since otherwise every jet coefficient vanishes by Taylor
expansion, whereas all those coefficients together have gcd one in
$K[Z]$ by primitivity. Choose one such partial per factor. Their
product gives one proper base hyperplane or a unit, by downward
closure and additivity of the three caps. Its zero set costs at most
another $eB_2$ by the same descent, still using the original chain.
Off these two boundaries all the orders $r_f$ are unchanged at the
selected witnesses. In particular the assigned factor has $r_f\ge1$.

### Working on the regular chart

Add the next derivative in a projective line, even if it duplicates
a retained coordinate. The graph over this part of $C$ has Segre degree
at most $4e$ by the original graph argument. On the ambient graph
of $R$ using only its active jets and this extra derivative, the
coordinates $Z,U_0,\ldots,U_{j-1}$ are étale coordinates. Write
$\delta$ for its total derivative, $Y_i=\delta^i U_0$. Up to index
$j$ these are the original active jets. This derivation is defined
on the ambient chart. No invariance of $C$ is assumed.

On the graph above $C$ impose the following equations.

1. Equate every retained higher jet $U_l$, $j<l\le\operatorname{ord} F$,
   with $Y_l$.
2. For each $f$ with $r_f>0$ and every jet partial $H$ of order
   below $r_f$, including $f$, impose $\delta^q H(X,Z,Y_0,\ldots)$
   equal to zero for $0\le q\le j$.
3. Set $Y_k,\ldots,Y_{k+j}$ to zero.

At selected witnesses substitution commutes with differentiation in
$X$, so all equations hold. The compatibility equations in item 1
make projection to the ambient chart an isomorphism onto the image
locally, since every additional coordinate is recovered there.

Clearing units gives Segre equations of degree at most $k$. Indeed
the [numerator recurrence](mca-third-quotient.md#descent-on-singular-loci)
gives $Y_{j+1+i}=M_i/s^i$ with bidegrees bounded by $(i,i+1)$.
The last terminal index uses $i=k-1$. In item 2 take formal total
derivatives before substituting the jets. Only orders through six
are needed and total jet-plus-scalar degree stays at most $h_0$.
With common denominator $s^6$ each individual jet has numerator
bidegrees at most $(7,7)$, as do the padded scalar and unit. Thus
$7h_0<k$ suffices for the first two items.

### Rank and the remaining curves

At the actual solution take the rows of derivatives of items 2 and
3 in the $j$ initial coordinates at fixed scalar. Passing to a
$\delta$-derivative sends each evaluated row $v$ to $v'+vM$, with
$M$ the Jacobian of the initial velocities. This is the chain rule
in the ambient étale coordinates. Take the starting rows for every
$H$ in item 2 and the row for $Y_k$. For $j>0$ their iterates through
step $j-1$ span all $j$ directions. Indeed, if deficient, their
successive spans must stabilize by that step, including the case of
zero starting span. The product rule then keeps all subsequent
iterates in that span.

A nonzero annihilating column $u$ would give
$$
 Q(Y)=\sum_{i<k}(\nabla Y_i)|_P u\, (Y-X)^i/i!\in K[Y].
$$
Its initial data are $u$ and every Taylor datum of order at least
$k$ is zero, agreeing with the corresponding row applied to $u$.
The starting row for $H$ is $\sum a_l(X)(\nabla Y_l)|_P$, with $a_l$
its evaluated jet partials. Iterate the row operation **before**
applying $u$. By Leibniz this gives all ordinary derivatives of
$\sum a_l(Y) Q^{(l)}(Y)$ at $Y=X$. They vanish and its degree is at
most $\Delta(f)<p$. Thus the polynomial vanishes identically.
For the assigned factor this contradicts the radical argument of
section 1. For $j=0$ there are no directions to check.

The common locus therefore has dimension at most one near the chosen
points. Any integral common curve through one is a component of the
smooth local curve cut out by $j$ independent rows' equations in the
ambient chart. At the generic point those equations generate the
localized ideal. Their derivatives vanish by the extra iterate in
items 2 and 3. Thus $\delta$ descends to the curve field over $K$.
For $j=0$ the ambient chart is already a curve. In its function field
or that of the resulting curve,
$$
 P_*(Y)=\sum_{i<k}Y_i (Y-X)^i/i!
$$
has coefficients killed by $\delta$ by telescoping, since $Y_k=0$.
It specializes to the actual polynomial at the chosen point. For
each $H$ in item 2 the substituted polynomial vanishes at $Y=X$.
Repeated differentiation there gives all its ordinary derivatives,
so the degree bound below $p$ gives a polynomial identity. Section 1
applies. A varying-scalar curve has degree at least $h_0$ because the
embedding includes the scalar powers through $h_0$. Thus $k$ times
its degree pays for $n-A+1$ labels. Constant scalar costs at most one.

On the graph above $C$, generic linear combinations of items 1–3
cut properly on each retained component of dimension at least two.
On curves use another proper cut unless all equations vanish, in
which case the preceding argument pays. These choices avoid finitely
many proper subspaces over the infinite field $K$. Discard components
away from the selected open at each stage. The total graph cost is
at most $4ek^3$. Adding the two boundaries proves (1).

## 3. Direct counting by the Hilbert function

For the remaining regular product $G$, let $h,d,w$ be the **actual**
degrees in scalar-plus-jet degree, jet degree and derivative index.
Use the regular graph $G=\mathcal D G=0$ from
[the fixed-scalar rank proof](mca-third-quotient.md#rank-three-and-the-last-curve)
in the six coordinates $Z,U_0,U_1,U_2,U_3,R$. Here $R$ now denotes
the fourth jet. Count it as a jet of index four. Use four caps,
adding its exponent separately as the last entry. Then
$$
 g=(h,d,w,0),\qquad f=(h,d,w+1,1)
$$
are caps for $G,\mathcal DG$ respectively. The first is exact in
every entry. These polynomials are coprime over $K$ because $G$ is
squarefree, each factor actually uses $U_3$ with degree below $p$,
and the coefficient of $R$ in $\mathcal DG$ is $G_{U_3}$.

Use the monomial embedding with all exponents under caps
$L=(H,V,T,B)$, where
$$
 T=k(w-2)+4,\quad B=k+1,\quad V=\max(k(d-1)+1,T+1),\quad
 H=\max(k(h-1)+1,V+1,n-A+1).
$$
For the four terminal equations the numerator at index $4+i$
has caps
$$
 (1+i(h-1),1+i(d-1),4+i(w-2),1+i).
$$
Indeed the initial numerator is $R$. The recurrence multiplies the
shift derivative by $G_{U_3}$, the $R$ partial by $\mathcal D^2G$,
and the old numerator by a multiple of $\mathcal D G_{U_3}$.
A shift raises index by at most one, preserves the first two caps
and raises $R$-degree by at most one. The $R$ partial saves one
in each of the first two caps, four in index and one in $R$-degree.
These bounds give the displayed induction. The last index $k+3$
uses $i=k-1$. All four equations therefore cut by hyperplanes.

Let $C(l)$ count monomials under the four caps $l$, with negative
caps giving zero. The degree-$m$ Hilbert function of the closure of
the regular graph is bounded by
$$
 C(mL)-C(mL-g)-C(mL-f)+C(mL-g-f).
\tag{2}
$$
Indeed degree-$m$ products in the embedding restrict to a subspace of
the restrictions of *all* monomials under $mL$. Multiples of $G$
and $\mathcal DG$ with respective multiplier caps $mL-g,mL-f$
are in the kernel of the latter map. In their intersection the
multiplier of $\mathcal DG$ is divisible by $G$. Additivity and
the exact degrees of $G$ bound the common multiplier by $mL-f-g$.
Using the exact degrees on just this side is important. No assertion
about generation of all lattice points by products is needed.

### The leading term

Without the fourth cap the degree-six volume polynomial for the count is
$$
 \frac{P(H,V,T)}{576\cdot864},\qquad
 P(H,V,T)=T^4(864HV-432V^2-360HT+83T^2).
$$
Indeed the simplex of the four positive-index jets has volume
$T^4/576$. Their exponent sum $u$ has means
$\mathbb E u=5T/12,\ \mathbb E u^2=83T^2/432$ by simplex integration.
The other two coordinates contribute $H(V-u)-(V^2-u^2)/2$.

For clarity, taking a second finite difference of this leading term
requires control of the lower terms. For integral $H\ge V\ge T$
the exact count sums
$(V-u+1)(H+1)-(V(V+1)-u(u-1))/2$
over those four exponents. The generating series for their count
by the index **cap** is
$$
 \frac{1}{(1-x)\prod_{j=1}^4(1-x^j)} .
$$
Mark all four exponents by a common variable and differentiate zero,
one or two times at one for the corresponding moments. Away from
$x=1$ the original pole order is at most two and each differentiation
adds at most one. At caps of size $O(m)$ the nonidentity poles therefore
contribute at most $O(m^3)$, including the degree-two, degree-one
and constant prefactors of the three moments. The pole at one gives
a polynomial of total degree at most six with the displayed volume
as highest part. Its terms below degree six have second difference
of order at most $m^3$.

For the fourth cap subtract the count translated by $B+1$ copies
of the fourth jet, with caps shifted by $(B+1)(1,1,4)$.
In (2) this tail is eventually empty for $T<4B$. At equality it
is also empty since the shifts $g,f$ have index at least four
times their fourth component in this application ($w\ge5$).
For $T>4B$ the translated caps satisfy the same strict ordering
asymptotically, and the additional unit affects only lower terms.

Write $D_u$ for directional differentiation of $P$, $u=(h,d,w)$,
$v=(h,d,w+1)$ and $v'=(h-1,d-1,w-3)$. The dimension-four degree
is at most $4!$ times the leading coefficient of (2), namely
$$
 \frac{
 D_uD_vP(H,V,T)-
 {\bf1}_{T>4B} D_uD_{v'}P(H-B,V-B,T-4B)}{20736}.
\tag{3}
$$
On the regular graph the first three terminal equations cut properly
at selected witnesses by the original fixed-scalar rank theorem.
A fourth proper cut costs one per degree. On a remaining invariant
curve the affine-family alternative costs at most its degree since
$H\ge n-A+1$ and all powers of $Z$ through $H$ are present. This
proves the direct bound, counting only components through relevant
points as in section 2.

Use (3) for $w\ge5$. For $w=3,4$ use the
[low-index elimination](mca-two-stage.md) instead. Then the coefficient
of $U_3$ is independent of $U_2$, so solving for $U_3$ removes both
highest coordinates. With
$a=\max(h-1,3,\lceil(n-A+1)/k\rceil),\ b=\max(d-1,2),\ u=w-2$,
the bound is
$$
 (k+4)^4\bigl(3u^2(2ab-b^2)-3au^3+7u^4/8\bigr).
\tag{4}
$$
Increasing $a$ as indicated ensures $(k+4)a\ge n-A+1$ at every rate.

## 4. Summing the local ranks in linear time

For a profile $(m,W,V,H)$ let $V=\lfloor(mA-1)/D\rfloor$.
All profiles satisfy $H\ge V\ge m+W-1$. Use the
[local rank formula](mca-third-flags.md#1-formula) on exponents
$(s,i,j,l)$, $e=W-i-2j-3l\ge0$. Each term contributes
$$
 (m-s-\min(3s,3e,e+i+j,\lfloor(6e+3i)/4\rfloor))_+ .
$$
Sum the ranks and their moments in total degree $s+i+j+l$.
The cap $V$ misses no positive contributions. Initially sum $(m-s)_+$
over $s$ for each triple. For each $g=1,\ldots,\min(W,\lfloor3m/4\rfloor)$
subtract one over $\lceil g/3\rceil\le s\le m-g$ for each eligible
triple. Put $L=W-g,T=g-\lceil g/3\rceil$. The triple conditions are
$$
 j+3l\le L,\qquad
 0\le i\le\min(L+T-2j-3l,2L+T-4j-6l).
$$
At $g=0$ they count the initial triples too. If $2j+3l\le L$ use
the first upper bound. Otherwise put $a=2j+3l-L$. We then have
$1\le a\le\lfloor T/2\rfloor,\ j\ge a,\ 2(j-a)+3l=L-a$ and
$i\le T-2a$. Thus in both regions it suffices to store prefix sums
of the number of solutions to $2j+3l=b$ weighted by
$1,b,b^2,j+l,b(j+l)$. These are computed by splitting off $l=0$.
For the remaining coordinate use $\sum_{i=0}^u i=u(u+1)/2$.
If the resulting rank and first moment are $R,S$, including scalar
powers gives $(H+1)R-S$.

For the column counts use the degree-$t$ Gaussian numerator
$\prod_{a=1}^3(1-x^{t+a})$ over
$(1-x)\prod_{a=1}^3(1-x^a)$, as in the
[earlier counts](mca-third-quotient.md#exact-counts).
Each of the seven nonconstant numerator terms shifts the cap by
$a t+b$. Two successive prefix sums of stride $a$ implement the
sum with linear weights $H+1-t$. This gives constant-time population
queries $N(H,V,W)$ after preprocessing. The interpolation surplus is
$\Sigma=mAC_*-DJ_*-n((H+1)R-S)$ with $C_*,J_*$ the scalar-weighted
population and jet-degree moment.

## 5. Auxiliary tests and costs

Keep the [quotient telescope](mca-third-quotient.md#3-removing-factors-with-an-auxiliary-equation).
After the exceptional charge (1) only regular witnesses remain.
Discard unassigned factors. Repeatedly work with the whole decreasing
product $G$ of the remaining order-three factors. Each witness sees
a unique vanishing factor and all other factors nonzero. Removing
factors preserves regularity at the other selected points.

Put $\gamma=A-D$. At a lower corner $(x,y,l)$ for $(h,d,w)$,
given $\Delta(G)\ge\delta$ and
$\sum_{x'\in I}\nu_{x'}(G)\le\Delta(G)+\eta$ for every pending
witness, the sufficient test is
$$
 \eta\sum_{i\ge1}N\left(H-ix,\min\left(V-iy,
 \left\lfloor\frac{mA-1-i\delta-(i-1)\eta}{D}\right\rfloor
 \right),W-il\right)<\Sigma .
\tag{5}
$$
Indeed use the strict cutoff $mA-i(\Delta(G)+\eta)$ at step $i$
of the telescope. The width of the lost strip is $\eta$. The left
side decreases with larger caps of the product or a larger lower
bound on $\Delta(G)$, holding $\eta$ fixed.

Normally take $\eta=\gamma,\ \delta=\max(y,4)D$.
The extra $4D$ is valid since every pending product includes a
strict assigned factor. On such a factor the separant degree and
contact orders give $3\sum_I \nu_x(f)\le4(\Delta(f)-D)$, hence
$\Delta(f)\ge4D+3$, as in the
[quarter-rate transition](mca-two-stage.md#2-the-quarter-rate-transition).
This uses the contact inequality on a **factor**. Strictness of the
whole product is unnecessary.

For a round entered in body $(h',d',q)$, all entry factors share
one divisor of degree at most $P_3(h',d',q)$ in the corresponding
embedding. The graph uses the entry product throughout the round,
so require $w+2\le q$ upon entry. The quotient test itself uses the
current subproduct. An auxiliary passing (5) cuts at least one
factor properly. Remove one such factor each time. By the
[regular removal proof](mca-third-quotient.md#regular-factors-removed-by-the-quotient-argument)
the entire round costs at most
$$
 4k^3P_3(h',d',q)\left\lceil\max(H/h',V/d',W/q)\right\rceil .
\tag{6}
$$
If several profiles are used in the same round take their largest
dilation. The sum of the removed factor degrees stays bounded by the
entry divisor's degree. Each body here has $h'\ge d'\ge q$ and
$6\mid q$, and $kh'\ge n-A+1$.

## 6. The three allocations

The following triples specify $(m,W,H)$, with $V$ given in section 4.

| Role | Quarter | Eighth | Sixteenth |
|---|---|---|---|
| Primary | 60,46,1730 | 56,52,3202 | 66,76,5156 |
| Early | 119,92,3460 | 111,108,6300 | 131,150,9700 |
| Middle | 1800,1404,120000 | 1200,1180,45000 | 1000,1160,80000 |
| Index reduction | — | 2000,1910,200000 | — |
| Short | 12000,9720,192000 | 30000,29850,630000 | 12000,14280,384000 |
| Tall | 6000,4710,5400000 | 36000,34632,72000000 | 12000,13800,3120000 |
| Degree ten | 30000,23550,300000000 | — | — |

Use the primary body $(H,V,W+2)$ for the exceptional and early
charges. To reach a new body $(a,b,q)$ test the three lower corners
$(a+1,1,3),(b+1,b+1,3),(j,j,q-1)$ with $j=\lceil(q-1)/3\rceil$.
These cover every violation of $h\le a,d\le b,w\le q-2$ since
$h\ge d$ and $3d\ge w$. A successful round can end with no factors,
in which case no later charge is required.

| Rate | Body after early | Body for final tests | Final index cap |
|---|---|---|---:|
| $1/4$ | $(640,34,12)$ | $(640,34,12)$ | 5 |
| $1/8$ | $(1150,41,18)$ | $(500,28,12)$ | 6 |
| $1/16$ | $(2200,85,24)$ | $(1300,48,12)$ | 10 |

**Quarter.** The middle test $(2,2,6)$ removes factors whenever
$w\ge6$. At most one then remains. At $w=5$ test the tall auxiliary
at $(2,2,5)$. If $\Delta\ge5D$ take $\delta=5D,\eta=\gamma$.
Otherwise $3\sum_I\nu_x(f)\le4(\Delta-D)$ implies
$\sum_I\nu_x(f)-\Delta\le(\Delta-4D)/3<D/3$. Take
$\delta=4D,\eta=\lfloor D/3\rfloor$ in this case.
At $w=3,4$ use the short or tall tests from the verifier, or the
degree-ten test only at $w=4,d=10$. That last factor fits the
smaller body $(640,10,6)$, including its graph index allowance.
If no test applies count directly by (4). A successful final
removal leaves the empty product. Thus the final removal costs and
the direct count are alternatives.

**Eighth.** Use the middle profile to reach the final body and the
index-reduction profile at $(3,3,7)$ to reach $w\le6$. Determine the
number of remaining factors **before** using either final auxiliary.
If two remain both have index three. Count each separately by (4)
at half of the available budget. No index-three corner is removed
in the final tests. With just one remaining factor choose a single
short or tall removal, or count it directly by (3) or (4). Again
the two removal charges and the direct alternative are exclusive.

**Sixteenth.** Reach the final body with the middle profile. Keep
testing the whole remaining product with short and tall auxiliaries
as long as some corner is dominated. Pay (6) once at the larger
dilation. If the product is nonempty after the last removal, count
that entire product by (3) or (4). Here the final removal and direct
costs are **added**.

For the final tests the verifier enumerates every possible
$3\le w\le w_{\max},\ \lceil w/3\rceil\le d\le b,\ d\le h\le a$.
It omits from direct counting only triples covered by a successful
auxiliary test. It evaluates the direct formula at every other
triple, with no monotonicity assumption on the Hilbert bound.

| Rate | Tests | Triples | Direct evaluations | Largest direct cost at $(h,d,w)$ |
|---|---:|---:|---:|---|
| $1/4$ | 13 | 62,317 | 12,255 | $(229,22,3)$ |
| $1/8$ | 14 | 52,988 | 28,598 | $(304,5,6)$ |
| $1/16$ | 20 | 474,582 | 215,503 | $(345,38,6)$ |

In all three rows the sum with the prescribed alternatives is at
most $\lfloor P_{\rm BLS}/2^{128}\rfloor$, hence within the actual
prime-field budget. This covers any larger agreement requirement
by retaining $A$ hits for contact and the full support for badness.
Interleaving stability gives the positive-width result. Integer
rounding gives first failure at least $n-A+1$.

## 7. Reproduction and proof boundary

```sh
python3 -B scripts/probes/probe_mca_higher_variation.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaHigherVariation.lean
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaVariationBudget.lean
```

The [integer verifier](../../../scripts/probes/probe_mca_higher_variation.py)
calculates all rank and population moments, strip losses, direct
charges and budget comparisons. It uses rational arithmetic for
the lower-dimensional descent terms.
[Higher variation in Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaHigherVariation.lean)
proves the critical-site count and radical conclusion given local
divisibility, the narrow strip implication and the gain-tail
inequalities. [Budget checks](../../../ArkLib/Research/ProximityGap/Frontier/McaVariationBudget.lean)
verify the three comparisons from the supplied moments and maxima.
The Taylor and persistence arguments, dimension and degree estimates,
rank and loss enumeration, and assembly into MCA safety remain outside
Lean.
