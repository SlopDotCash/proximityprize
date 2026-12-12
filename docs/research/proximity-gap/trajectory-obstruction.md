# A limit on counting polynomial trajectories from the graph alone

A differential equation of order $s$ and bounded jet degree can have
$\binom{k}{s}$ distinct regular polynomial solutions of degree below
$k$, each transverse to the first $s$ Taylor tail equations.
Consequently polynomiality alone cannot give a uniform
$O_s(k^{s-1})$ bound even on this transverse population.

Agreement with one centre imposes additional restrictions. We give
a conditional reduction by one dimension for trajectories with
little unused contact allowance. It requires a proper Hankel cut,
and the degree data alone do not ensure properness. This note
establishes no new list threshold.

## The subset family

Work over $K=F(X)$ with $1\le s<k$ and $F$ of characteristic zero
or characteristic $p>k+s$. Write $f^{[i]}$ for the Hasse derivative,
the coefficient of $T^i$ in $f(X+T)$. Choose a set $U$ of $k$
distinct constants in $F$. Put
$$
 P=\prod_{a\in U}(X-a),\qquad
 f_T=P\sum_{a\in T}\frac1{X-a}\qquad(T\subset U,\ |T|=s).
$$
These polynomials have degree at most $k-1$. At $a\in U$ their
values are $P'(a)\ne0$ if $a\in T$ and zero otherwise, so all
$\binom{k}{s}$ are distinct.

For an unknown $f$ use the following linear forms in its jet
$Y_i=f^{[i]}$ through order $s$,
$$
 p_j=(-1)^{j-1}(f/P)^{[j-1]}
     =(-1)^{j-1}\sum_{i=0}^{j-1}Y_i(1/P)^{[j-1-i]},
 \qquad 1\le j\le s+1.
$$
The transformation is triangular with diagonal $(-1)^{j-1}/P$.
Define $e_0=1$ and use Newton's identities
$$
 i e_i=\sum_{j=1}^i(-1)^{j-1} e_{i-j}p_j .
$$
Our equation is $H=e_{s+1}=0$. At $f_T$ the $p_j$ are the power
sums of the $s$ quantities $z_a=(X-a)^{-1}$ for $a\in T$, so
$e_{s+1}=0$. The coefficient of $Y_s$ is the nonzero constant
$1/((s+1)P)$ in $K$. Thus $H$ is irreducible over $K$, and all
these trajectories are regular. One can clear denominators and
take a primitive representative over $F[X]$.

Giving $p_j$ index $j$, each monomial of $e_{s+1}$ has index
sum $s+1$. Each $p_j$ has jet degree one and derivative weight
at most $j-1$. Thus total jet degree is at most $s+1$ and
derivative weight at most $s$. The coefficients depend on $P$
and their degrees in $X$ can grow with $k$. The example concerns
bounds uniform in those coefficients.

### An ordinary-derivative formulation checked in Lean

[ManyTrajectories.lean](../../../ArkLib/Research/ProximityGap/Frontier/ManyTrajectories.lean)
uses $W_0=1$ and
$$
             W_{i+1}=P W_i'+(f-iP')W_i.
$$
For the subproduct $Q$ on $T$, one has $f_TQ=PQ'$ and induction
gives $QW_i=P^i Q^{(i)}$ with ordinary derivatives. This proves
$W_{s+1}=0$. The theorem `family` counts the distinct solutions of
one multivariate jet polynomial, `equation_degree` bounds its degree
by $s+1$, and `regular` gives slope $P^s$ in the last ordinary jet.
For characteristic $p>s$ the theorem `isolated` rules out nonzero
polynomial variations of degree below $k$ satisfying the explicit
product-rule linearization. The identification of that recurrence
with the formal derivative of the multivariate equation, and the
Taylor-tail and Hankel arguments below, remain outside Lean.

## Transversality at the polynomial trajectories

As on the [finite Taylor graph](finite-taylor-graph.md#counting-on-the-graph),
the Taylor functions $c_i$ on $H=0$ are the first $s+1$ coordinates
through $i=s$, then obtained by trajectory differentiation with
division by $i+1$. Explicitly let $z=Y_s$, $S=H_z$ and
$$
 \mathcal P=\partial_X+\sum_{i<s}(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal P H,\quad \mathcal V=S\mathcal P-R\partial_z,
 \quad \mathcal D=\mathcal V/S.
$$
Here $\mathcal D H=0$ and $(i+1)c_{i+1}=\mathcal D c_i$.
On an actual rational solution evaluation intertwines $\mathcal D$
with ordinary differentiation, by differentiating $H=0$ and solving
for the derivative of the last slot. Hence $c_i$ recover the Hasse
coefficients up to $k+s-1$ under the characteristic assumption.

Keep $P$ fixed and vary the $s$ pole positions independently as
parameters constant for $\partial_X$. Newton's identity still holds
for these rational functions. Their variations at the chosen tuple
are
$$
 v_a=\frac{P}{(X-a)^2}=Q_a(X)+\frac{P'(a)}{X-a},
 \qquad \deg Q_a\le k-2 .
$$
Differentiation in a pole position commutes with Taylor expansion
in the centre variable. On the resulting tangent vectors the
differentials of the $s$ functions $c_k,\ldots,c_{k+s-1}$ have
matrix
$$
 \left((-1)^j P'(a)z_a^{j+1}\right)_{k\le j<k+s,\ a\in T}.
$$
Removing row signs and column factors $P'(a)z_a^{k+1}$ leaves
the Vandermonde matrix on the distinct $z_a$. The determinant
is nonzero. Since $H=0$ is smooth of dimension $s$ there, the
tail equations have independent differentials and isolate each
point. This calculation also shows the polynomial variation kernel
is zero. A polynomial variation of degree below $k$ solving the
linearization gives a solution over the dual numbers, so its jet
annihilates the tail differentials and must vanish. Its zero slot
is the variation itself. The argument needs no description of
the differential constants in positive characteristic.

Retaining further Taylor functions cannot remove these polynomial
points. At $s=4,k=2^{27}$ the family already has
$13521605797971545398582863462400$ members.

## Degree required for a further equation

Suppose a polynomial $B$ in the original jet slots over $K$, of
total degree $r$, vanishes at all these trajectories. Substitute
$p_j=\sum_{a=1}^s Z_a^j$ into the inverse triangular transformation.
The resulting $B^*$ has degree at most $(s+1)r$ in each $Z_a$ and
vanishes on every ordered tuple of distinct members of
$\{(X-a)^{-1}:a\in U\}$. If $(s+1)r<k-s+1$, fix the first $s-1$
distinct members. There are at least $k-s+1$ choices for the last
one, forcing all coefficients in that variable to vanish on the
remaining distinct tuples. Inducting gives $B^*=0$.

The first $s$ power sums are algebraically independent. Indeed
Newton's identities give the first $s$ elementary symmetric functions
from them, and the $Z_a$ are algebraic over the field of those
functions as roots of their monic polynomial. Thus the substitution
is dominant on $H=0$, where $p_{s+1}$ is determined by the first
$s$ power sums. Therefore $H\mid B$. Every proper supplementary
equation through all these jets has
$$
                       r\ge\left\lceil\frac{k-s+1}{s+1}\right\rceil.
$$
This concerns jet degree on the original slots. Tail functions can
of course be linear coordinates on an enlarged graph.

## Effect of a common centre

On any injective grid of $n$ sites, at a site $x\notin U$ with
received symbol $y_x$ the hit condition is
$$
 \sum_{a\in T}(x-a)^{-1}=y_x/P(x).
$$
Given $s-1$ members of $T$, the last one is uniquely determined
if it exists. Each hitting subset contributes $s$ such choices.
Hence at most $\binom{k}{s-1}/s$ subsets hit that site. Each
polynomial has at most $k$ hits in $U$. For $M$ members agreeing
on at least $A>k$ sites each, incidence counting gives
$$
                    M(A-k)\le\frac n s\binom{k}{s-1}.
$$
For $(A-k)/n$ bounded below by a positive constant this is
$O_s(k^{s-1})$ with the constant also depending on that lower bound.
The subset example is compatible with a stronger bound using hits.

## A conditional Hankel cut from contact

Now let $H$ be any primitive equation irreducible over $K$ with
$S=H_{Y_s}\ne0$ and $2\le s<k$. Use the preceding operators
on $S\ne0$. Write $D=k-1$, and let $\Delta$ be the weighted
degree with weights one on $X$ and $D-i$ on $Y_i$. Fix a regular
polynomial solution $f$ of degree below $k$ with a choice $E$
of $A>k$ hits. Use the [locator calculation](indicial-list.md#the-locator-and-the-variation-operator)
with forward orders $g_a$. Put
$$
 P_E=\prod_{a\in E}(X-a),\qquad J=\prod_{a\in E}(X-a)^{g_a},
 \qquad t=\Delta+A-D+s-\deg J .
$$
For $A_i=H_{Y_i}(X,j_sf)$ we have
$$
 Q_i=\frac{\sum_{j=i}^s A_j P_E^{[j-i]}}{J}\in F[X],
 \qquad \deg Q_i\le t-s+i .
$$
Indeed perturbation by $P_E v$ preserves the hits and forces
divisibility of the linearized value by $J$ for every polynomial
$v$. Testing $1,X,\ldots,X^s$ recovers the stated divisibilities
by triangularity. The degree bounds follow from
$\deg A_j\le\Delta-D+j$. In particular $Q_s\ne0$ and $t\ge0$.

Define functions on the regular hypersurface by
$$
 b=H_{Y_{s-1}}/S,\quad c=H_{Y_{s-2}}/S,\qquad
 \mathcal I=c-\tfrac12(\mathcal D b+b^2).
$$
At $f$, writing $u=P_E'/P_E$, the two ratios
$Q_{s-1}/Q_s$ and $Q_{s-2}/Q_s$ are $b+u$ and
$c+bu+(u'+u^2)/2$. Thus the locator cancels and
$$
 \mathcal I_f=\frac{Q_{s-2}}{Q_s}
 -\frac12\left[\left(\frac{Q_{s-1}}{Q_s}\right)'
                 +\left(\frac{Q_{s-1}}{Q_s}\right)^2\right]
 =\frac{U_f}{Q_s^2},\qquad \deg U_f\le2t-2.
$$
A negative degree bound means zero. This same graph function
works for every choice of hits.

For an integer $u_0\ge1$ set $m=2(u_0-1)$ and additionally require
$p>4m+5$ in positive characteristic. Put
$$
 a_j=\mathcal D^j\mathcal I/j!,\qquad
 \mathcal H_m=\det(a_{i+j})_{0\le i,j\le m}.
$$
Every trajectory admitting a choice with $t<u_0$ satisfies
$\mathcal H_m=0$. Its coefficients $a_j$ through $2m$ are the
Taylor coefficients of a rational function of numerator degree
at most $m-2$ and denominator degree at most $m$. In the product
with the translated denominator the coefficients at degrees
$m,\ldots,2m$ vanish. The reversed denominator coefficients,
padded to length $m+1$ before reversal, therefore form a nonzero
kernel vector. Its constant coefficient before reversal is
$Q_s(X)^2\ne0$.

### Costs and the properness hypothesis

Let $d,w$ be the total jet degree and derivative weight of $H$.
Write $E_0=d-1$, $G=w-s$, $B=H_{Y_{s-1}}$, $C=H_{Y_{s-2}}$.
Then $\mathcal V$ raises caps by at most $(E_0,G+1)$ and
$$
 2N_0=2CS^2-S\mathcal V B+B\mathcal VS-B^2S,\qquad
 a_j=\frac{N_j}{S^{3+2j}},\qquad
 (j+1)N_{j+1}=S\mathcal V N_j-(3+2j)N_j\mathcal VS.
$$
These formulas give caps $((3+2j)E_0,(3+2j)G+2+j)$ on $N_j$.
Every determinant term has index sum $m(m+1)$. Consequently
$B_m=\det(N_{i+j})=S^L\mathcal H_m$ has bounds
$$
 L=(m+1)(2m+3),\qquad
 d_B=L E_0,\qquad w_B=LG+(m+1)(m+2).
$$

**Conditional count.** Suppose $B_m$ is nonzero modulo $H$.
The relevant regular points lie in a proper intersection
of dimension at most $s-1$ and ordinary degree at most $d d_B$
by Bézout. A nonzero constant cut gives the empty set. A direct
bound on their number is
$$
 d d_B\left(\frac{n[1+2k(d-1)]}{A-D}\right)^{s-1}.
$$
Indeed on the regular chart, clearing $c_{s+j}$ by $S^{2j}$
costs total degree at most $1+2j(d-1)$ by the same quotient
derivative formula. The first $k$ coefficients share denominator
$S^{2k}$ with numerators of degree at most $1+2k(d-1)$.
Every hit at $a$ is the equation
$\sum_{i<k}c_i(a-X)^i=y_a$. On a positive-dimensional integral
component meeting the chart at most $D$ hits hold identically,
since $k$ fixed evaluations would determine all coefficients
and hence all original jet coordinates. Every other hit cuts
properly after clearing denominators. Sum the degrees of its
components by Bézout and count incidences, using at least $A-D$
proper hits per target. Induction from dimension zero gives the
bound, discarding components outside the chart at every step.
For fixed $s,d,u_0$ and positive lower bound on $(A-D)/n$ this
is $O(k^{s-1})$.

For $s=4$ the [cylinder intersection estimate](primary-cylinder.md)
and [differential cuts](differential-cuts.md#which-charts-have-these-level-bounds)
also give the charge
$$
 4(k+80)^3\Phi(\max(d,w+1),w+1;d,w;d_B,w_B)
$$
when their hypotheses hold. In particular check the starting levels,
rate conditions and characteristic against the cycle charge before
using this version.

### A sufficient test for nonvanishing

Suppose there is a geometric point over an algebraic closure of
$K$ with
$$
 H=S=0,\qquad H_{zz}\,R\,B\ne0.
$$
Evaluate the already differentiated polynomial numerators there.
This avoids any need to differentiate in the residue field.
Write $v=\mathcal VS=-R H_{zz}\ne0$ at that point. Then
$N_0=Bv/2\ne0$ and the recursion gives
$$
 N_j=N_0(-2v)^j h_j,\qquad h_j=(3/2)_j/j!,
$$
where $(x)_j$ denotes the rising factorial. Removing nonzero row
and column factors leaves $\det(h_{i+j})$. Multiplying row $i$
by $(i+1)_m/h_i$ makes column $j$ the evaluation at $i$ of
$$
 p_j(T)=(T+3/2)_j(T+j+1)_{m-j}.
$$
At $T=-3/2-r$ for $0\le r\le m$ the matrix is triangular with
diagonal $(-r)_r(-1/2)_{m-r}$. These entries and all row factors
are nonzero in the stated characteristic. Hence the polynomials
form a basis through degree $m$, so evaluation at $0,\ldots,m$
is nonsingular as well. Thus $B_m$ does not vanish at this point
of $H=0$, proving properness.

Properness does not follow from the degree inventory. For example,
at order four take $H=Y_0^{d-9}Y_1^6Y_4^3+1$ for $d=28,29$.
The exponent vector is primitive, so a unimodular change of
Laurent monomials gives a coordinate plus one, irreducible.
No variable divides $H$, so it is irreducible in the polynomial
ring as well. It has weight eighteen and last degree three, but
$B=C=0$ and every displayed Hankel determinant vanishes identically.
The forward substitution at order zero has a nonzero constant
term, giving zero contact at every site. This illustrates a limit
of the criterion without supplying a large list.

The [exact controls](../../../scripts/probes/fourth_order_lists/trajectory_obstruction.py)
check the Newton equation and Taylor tails at a fixed centre on
381 small subset examples, and compare rational elimination with
the Hankel basis calculation for $0\le m\le13$. Run with
`python3 -B scripts/probes/fourth_order_lists/trajectory_obstruction.py`.
