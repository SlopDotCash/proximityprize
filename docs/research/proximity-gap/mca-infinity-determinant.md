# Reciprocal jets and mixed degrees on the fourth-derivative graph

At half rate, length $n=2^{30}$, dimension $k=2^{29}$ and tolerance $2^{-128}$,
**342,275,871 errors are safe** for Grand MCA on every injective grid of a
prime field of order at least the BLS12-381 scalar prime and every positive
width. This increases the written lower bound on first failure from
[342,275,866](mca-pooled-degrees.md) to **342,275,872**. The exact
first failure remains unknown.

## Two places where degree matters

A message of degree at most $D=k-1$ admits two polynomial descriptions,
one read from each end. Differentiating the usual polynomial kills its
constant term. Applying the analogous operation from the other end kills
its leading term. The two families can share the same local interpolation
space while providing different powers of the site variable in their
highest derivative terms. This gives the auxiliary equation we need.

Counting the solutions of that equation also requires a saving. In the
most expensive case we must account for factors removed much earlier in
the proof. They live on different components, each with its own equation
for the fourth derivative. A uniform degree bound for all four cuts
would treat the fourth derivative as a free variable at every step.
Instead, give the equation of the graph its own grading. The coefficient
with just one power of that grading charges the graph once, even when
the defining equation changes from component to component.

We retain the projection, strict assignment, full nonjoint supports,
division rounds, singular exit charge and signed comparison of
[the pooled proof](mca-pooled-degrees.md). In particular $M$ counts
distinct bad labels for one pair, with $A=731465953$ marks per witness.
All changes to the arithmetic are given below.

## 1. A second set of polynomial columns

Put $m=1200000$, $W=548603$, $L=259163$, $H=137983000000$,
$V=\lfloor(mA-1)/D\rfloor=1634953$. Use the order-two support
$e=Z^c U_0^s U_1^i U_2^j$ with $x=i+j$, $t=x+s$, $I_e=x+j$ and
$$
 t\le V,\quad c+t\le H,\quad I_e\le W,\quad j\le L,\quad
 x+2j\le3L,\quad t+2x\le3V-2m .
$$
It is closed under replacing a jet by any lower jet. Write $N$ for
its size and $J,I$ for the sums of $t,I_e$.

Act on a message by the operator $d-X\partial_X$. It multiplies its
coefficient at $X^a$ by $d-a$, so it lowers a degree bound $d>0$ by one.
Apply this first at $D$, then at $D-1$. The resulting coordinates are
$$
 V_0=U_0,\qquad V_1=DU_0-XU_1,\qquad
 V_2=D(D-1)U_0-2(D-1)XU_1+X^2U_2 .
$$
Both $U_r$ and $V_r$ have evaluated degree at most $D-r$. Per monomial
take the following two sets of formal polynomials in the original support.
$$
 \begin{array}{ll}
 X^b e & 0\le b<I_e,\\
 X^b Z^c V_0^s V_1^i V_2^j & 0\le b<mA-Dt+I_e.
 \end{array}
$$
Both evaluate to degree below $mA$. At index $I_e$ the second set has
only the term $(-1)^i X^{b+I_e}e$. These diagonal powers are disjoint
from the first set. Descending in index proves linear independence over
the ground field, giving $mAN-DJ+2I$ columns. All are polynomial at
every finite site, including zero.

Equivalently, for a square full-rank evaluation sample over
$\mathbb F_p(X)$ one can use $X^{-r}V_r$ in place of $U_r$.
The triangular substitution multiplies the determinant by a sign and
bounds its degree by $DJ-2I$. Finite-site estimates use the original
columns. We use the polynomial construction above so there is no need
to work with poles at finite sites.

The [local chart rank](mca-mixed-orders.md) $R$ allows arbitrary
polynomial coefficients in $X$ and hence applies unchanged. No strict
factor is extracted from these new columns. A surplus gives a nonzero
order-two equation of contact at least $m$ at every site. Its evaluated
degree forces identity on every marked witness, and the equation is
proper on the regular third-order graph where $Z,U_0,U_1,U_2$ are free.
The counts are
$$
\begin{aligned}
 N&=13930687367032568913737364960,\\
 J&=13190764386582505474368750073876276,\\
 R&=4792633028576738227731922168177939,\\
 I&=4932188433192433263435231934574976,\\
 mAN-DJ-nR+2I&=32686510112718775502023549321780>0.
\end{aligned}
$$
For an independent count of $I$, fix $0\le x\le W$. Sum $x+j$ over
$0\le j\le\min(x,L,W-x,\lfloor(3L-x)/2\rfloor)$ and multiply by
$\sum_{t=x}^{\min(V,3V-2m-2x)}(H+1-t)$. The surplus with only $I$
added is negative. At $A-1$, $V$ is unchanged and the corrected surplus
falls to $-16684138330326363920982814402678220$.

### Optimality for a fixed support

In fact the two families span the entire space on this support with
polynomial coefficients in $X$ and evaluated degree below $mA$ for
**every** label and degree-$\le D$ message. Write a form in the $V$
coordinates over the Laurent polynomial ring. The inverse substitution
also lowers index, so the support still suffices. With Laurent coefficients
$C_e$, the maximum evaluated degree of a nonzero form is
$$
              \max_{C_e\ne0}(\deg_X C_e+Dt-I_e).
$$
Indeed the top coefficients of $V_0,V_1,V_2$ in degrees $D,D-1,D-2$
are $P_D,P_{D-1},2P_{D-2}$ for a message with coefficients $P_i$.
The leading terms at the maximum give distinct monomials in these
independent parameters and $Z$. The individual degrees are below $p$
and $2$ is a unit. The sum is nonzero at some choice of field values.

At the greatest index present in the original form, the Laurent
coefficient of each monomial is the original coefficient times
$(-1)^i X^{-I_e}$. Thus the original coefficient has degree strictly
below $mA-Dt+2I_e$. Cancel all powers at this index with the two
families and repeat at lower index. This proves spanning. Further
improvement must use different support, local savings or information
about the actual witnesses if one keeps the same degree cutoff.

## 2. A mixed degree bound with one graph equation per component

Let $f$ be an assigned irreducible order-three factor of actual triple
$g$ in the total, jet and index degrees of the pooled proof. Let $Q$
be a proper auxiliary of upper triple $u$. We use this section only
for the Bridge removals with $f$ fitting $(a,d,w)$, where
$1195\le a\le1819$, $d=85$ and $w=29$ or $35$. Write
$$
 J_5(l)=D_gD_u P_5(l)/20,\quad
 216P_5(a,d,w)=360(2ad-d^2)w^3-330aw^4+85w^5.
$$
Use $Z,U_0,\ldots,U_3$ and a new coordinate $R_4$ of triple $(1,1,4)$.
A fourth cap bounds its exponent separately. Define
$$
 T=(a-1,d-1,w-2,1),\quad E=(a,d,w+1,1),\quad
 \mathcal I(l,r)=\int_0^r J_5(l-y(1,1,4))\,dy .
$$
The price including both exceptional boundaries is
$$
            (k+4)^3 D_E\mathcal I(T)+2B_2 J_5(a,d,w+2),             \tag{1}
$$
where $\theta=kn/A$ and $B_2=3\theta^2+2\theta+1$. Directions $g,u$
have no fourth entry. The first must be actual, the second need only
be an upper bound.

### The cylinder before cutting

Work over $K=\mathbb F_p(X)$. Mark monomial spaces of caps $6m'T+6n'E$
by bidegree $(m',n')$ and multiply with the markers. The algebra is
generated in bidegrees $(1,0),(0,1)$. To pack into $m'$ boxes of caps
$6T$ and $n'$ of caps $6E$, place the $R_4$ letters six per box with
at most one partial box. Residual indices are divisible by six except
possibly one, which is even. Fill with threes first, using the exceptional
box last. At most one residual index is now odd, so twos fit. Fill ones,
then zeroth jets and scalars. Before zeroth jets, total capacity dominates
jet capacity which dominates the index capacity needed to place the
remaining positive-index letters. This also proves the packing needed
for terminal equations below.

Quotient in each bidegree by the sum of multiples of $f,Q$ from spaces
shifted down by $(g,0),(u,0)$ respectively. These form an ideal by
addition of caps. The overlap consists precisely of multiples of $fQ$
from the doubly shifted space. Indeed $fB=QC$ gives $C=fH'$ by
coprimality. The bound on $C$ and additivity of the actual maxima
of $f$ force $H'$ to fit the double shift. The converse follows from
the upper caps on $Q$.

The two differences of monomial counts have leading homogeneous part
$$
                  6^4\mathcal I(m'T+n'E)/3! .
$$
For each fixed $R_4$ exponent subtract its triple and apply the
[five-variable moment count](mca-hilbert-cuts.md#2-hilbert-differences).
Its leading term is $J_5/3!$ with error $O((m'+n')^2)$ uniformly,
since the shifted triples stay in the strict chamber with linearly
growing margins. Summing through $6(m'+n')$ gives the integral with
error $O((m'+n')^3)$.

### Why a mixed coefficient bounds the sum of graph degrees

The quotient surjects onto restrictions to the reduced union of affine
cylinders over $f=Q=0$. Every nonempty component has dimension four.
We need the coefficient of $m'^3n'$ separately, so a bound for values
along a single ray would not suffice.

For the kernel of this surjection, present the finite bigraded module
over the polynomial ring on the two blocks of generators and take an
initial submodule. This preserves every bidegree dimension. In each
free summand partition surviving monomials by fixing each exponent
below a common cutoff or letting it vary above or at the cutoff. Take
the cutoff larger than every exponent of the monomial generators of
the initial submodule. Membership is constant on each such piece.
A piece surviving for both degrees large contributes a product of two
shifted binomial polynomials with positive top coefficient. Thus the
eventual polynomial has nonnegative coefficients in its top degree,
at most four here. This proves the required coefficientwise upper bound.

The top part on the union is the sum of the top parts on its components.
Restriction injects into the direct sum. Conversely, for each component
take a polynomial zero on all others and nonzero on it, padded to a
common fixed bidegree. Multiplying component restrictions by their
respective polynomials and adding embeds the shifted direct sum into
the ring on the union. The shifts leave the top part unchanged.

On each cylinder independently choose a graph equation $G$ fitting $E$,
linear in $R_4$ with generically nonzero leading coefficient. Write
$H_C(m',n')$ for that cylinder's Hilbert polynomial. Multiplication by
$G^6$ is injective, so the quotient by it has eventual dimension
$H_C(m',n')-H_C(m',n'-1)$. For fixed sufficiently large $n'$ the cubic
coefficient in $m'$ is exactly $[m'^3n']H_C$.

This difference pays for six copies of the coordinate ring of the
graph in degree $m'$ of the $6T$ embedding. Lift a basis of graph
restrictions to bidegree $(m',0)$, multiply by $G^i$ for $0\le i<6$
and pad the second degree with constants. In a dependence modulo $G^6$
pass to the $R_4$ line over the function field of the base component.
Cancel the smallest occurring power of $G$ and evaluate at its root.
This contradicts independence of the chosen basis. Taking leading
coefficients therefore gives
$$
 6\sum_C\deg_{6T}(\operatorname{graph}_C)
 \le 3!\,[m'^3n']\big(6^4\mathcal I(m'T+n'E)/3!\big)
 =6^4 D_E\mathcal I(T).
$$
Throughout we take closures of affine graphs. No graph equation common
to all components is required.

### Compatibility, terminal equations and boundaries

Use the [individual chain](mca-quarter-minor.md#3-degree-accounting-by-individual-chains)
and [higher variations](mca-higher-variation.md#2-one-degree-bound-on-the-singular-and-order-two-pieces)
on the base intersection. The active chain member $F$ of order $j$ vanishes
generically and $s=F_{U_j}$ is generically nonzero, after paying for
scalar roots in the original reserve. Remove the zero set of $s$ and
that of a chosen minimum-order generically nonzero jet partial of $f$.
Use the old base embedding $(a,d,w+2)$ for these two proper hyperplane
sections. The two-difference bound there and the lower-dimensional
descent give the second term of (1).

In the active variables let
$$
 D_0=\partial_X+\sum_{i<j} U_{i+1}\partial_{U_i}+V'\partial_{U_j},
 \qquad \delta=D_0-\frac{D_0^2F}{s}\partial_{V'},
$$
where $D_0$ holds $V'$ fixed. The derivation $\delta$ preserves the
equations $F=D_0F=0$. At $j=3$ take $V'=R_4$, $G=D_0F$. The latter
fits $E$. For $j<3$ take the dummy graph $G=R_4$ and substitute
$V'=U_{j+1}$ after forming the active formulas. In that case impose
$D_0F=0$ as a compatibility test after substitution. It need not vanish
on the whole base. Recover every remaining retained higher jet by its
active formula. On $s\ne0$ this identifies the compatible locus with
its image in the active chart.

The successive jets $Y_{j+1+i}=M_i/s^i$ satisfy
$$
 M_0=V',\qquad
 M_{i+1}=sD_0M_i-(D_0^2F)\partial_{V'}M_i-iM_iD_0s .
$$
Give $V'$ triple $(1,1,j+1)$. If $F$ has index $w_F$, each step adds
at most $(a-1,d-1,w_F+1-j)$. For $j<3$ the chain has already taken
a third-jet partial, so $w_F\le w-3$. At $j=3$, $D_0^2F$ has $R_4$
degree at most two and $D_0s$ at most one, so each step adds at most
one to that exponent. The initial letter fits $T$, as does the
increment. Hence the terminal tests $Y_k,\ldots,Y_{k+j}$ fit $(k+4)T$.

Also impose all jet partials of $f$ below its generic multiplicity on
the component and their total derivatives through $j$, taken before
substituting the active formulas. Jets through six suffice. With
denominator $s^6$ per letter, also padding scalars and units, the
numerators fit $7T$ per letter. Since $7a<k$ these and all compatibility
tests fit $(k+4)T$. The two removed boundaries ensure that at a retained
witness the multiplicity equals the generic one. Thus the radical and
persistence arguments of higher variations apply with the original
strict $f$, regardless of which chain member defined the graph. At
fixed scalar the lower-partial and terminal rows through $j-1$ iterates
have rank $j$ in the active chart for $j>0$. For $j=0$ the chart
already has dimension one. The additional iterate handles persistence.

Consequently the [three-cut argument](mca-hilbert-cuts.md#3-the-final-cuts)
uses sections of degree $(k+4)/6$, an integer, in the $6T$ embedding.
On a common curve with varying scalar the powers through $6(a-1)$
give degree at least $6(a-1)$. One remaining cut pays for the
$n-A+1$ labels since $(a-1)(k+4)\ge n-A+1$. A constant scalar costs
one. Combining the graph degree bound with three cuts proves (1).

## 3. Final comparison

At the new $A$ the ordinary profiles in [the pooled proof](mca-pooled-degrees.md)
have the following minimum dimensions after all applicable losses.

| Round | Minimum |
|---|---:|
| Primary | 20595264522994 |
| Bridge | 24029142395072 |
| Early | 13009120983325828 |
| Middle | 91487845476972005939896 |
| Last | 8343139590188354266603687218 |
| Replacement | 11491243524900 |

The minimum signed floor is 29655. With the order-two profile of §1 and
a single ceiling on the common prefix, every ordinary alternative costs
at most $144284559326448903530667467322159471855$.

When $(h,7,3)$ survives, put $a=1826-h$. All other triples together
fit $(a,85,35)$. Apply (1) to the removed factors of index at least
30 with body $(a,85,35)$ and auxiliary $(1950,92,38)$. For the remaining
Bridge discards use $(a,85,29)$ and $(2250,114,46)$. The survivor is
already accounted for in both bodies. Keep the original singular exit
payment on the full exit product, including the survivor. Here are the
vectors of prices on the actual triples in units of $10^{30}$, rounded
up after adding any applicable exit fee.

| Payment | $h=7$ | $h=631$ |
|---|---|---|
| Replacement | $(1068,26722,160806)$ | $(1068,19319,117425)$ |
| Remaining Bridge | $(845,20163,149789)$ | $(845,14266,107668)$ |
| Exit alone | $(81,2039,15487)$ | same |
| Early including exit | $(348,9679,70086)$ | same |
| Middle including exit | $(311,14626,89127)$ | same |
| Order two | $(107,2576,8130)$ | same |

The unrounded first vector dominates every other unrounded vector
coordinatewise at both endpoints. Its first entry and that of the
second vector are independent of $a$. The other entries are affine
since $P_5$ is linear in the height, and in $D_E$ the height component
of $E$ multiplies a derivative already independent of height.
Consequently dominance holds throughout. The dot product of the
unrounded first vector with $(a,85,35)$ remains affine.

Add the reserve of $10^{30}$ for the low orders, exit on $(h,7,3)$
and the regular survivor payment
$$
 \frac{(k+4)^3}{8}
 [54(H+hL)+10(h-6)(V+6L)+35(2h-7)W].
$$
The total before rounding is affine. Using rounded vectors only
at the endpoints bounds it there by
$$
 154033575581378004501610916985224810008,\qquad
 152287547077760629980094208794030552344 .
$$
Both fit the minimum budget $154095187621958656428822154526901524485$.
This proves the stated lower bound.

## Verification boundary

~~~sh
python3 -B scripts/probes/probe_mca_infinity_determinant.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaInfinityDeterminant.lean
~~~

The [verifier](../../../scripts/probes/probe_mca_infinity_determinant.py)
replays all the profiles, counts the order-two surplus in two ways and
checks (1) against actual six-variable lattice counts. For the last
check it takes three forward differences in $m'$ and one in $n'$ at
two offsets and divides by $6^4$. The analytic calculation integrates
a quadratic exactly and includes the moving endpoint. These finite
checks test the formulas. The proof of their general validity is above.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaInfinityDeterminant.lean)
covers the polynomial degree drop at every order, the explicit second
jet, numerical differences and the final budget implication given the
written bounds. The geometry, local rank and counting inputs and the
full MCA theorem have not been checked end to end in Lean.
