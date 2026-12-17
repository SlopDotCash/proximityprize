# A separant ladder for shortened lists without a dimension restriction

Let $N=2^{29}+1$, $g=12583044$ and
$B=\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
In characteristic zero or characteristic at least the BLS scalar prime,
fix any $N+e$ distinct sites and one received word. Each row bounds the
number of distinct polynomials of degree at most $e$ with at least
$g+e$ hits, for all $0\le e\le E$.

| $E$ | List size at most | Margin below $B$ |
|---:|---:|---:|
| 1065000 | 153118201364697665036503806074548884253 | 976986257260991392318348452352640232 |
| 1065050 | 154070372226735076212573363704267477394 | 24815395223580216248790822634047091 |
| 1066275 | 154003026513784929254058764935142527816 | 92161108173727174763389591758996669 |

The [shortening and padding argument](shortened-five.md#shortening-and-padding)
reduces each row to its endpoint. At original length $2^{30}$, degree
at most $2^{29}-1$ and **549,453,955 agreements**, the table applies
to any positive finite interleaving width after transcendental packing.
Subtract one listed polynomial and divide all differences by a common
polynomial. The residual degree is the maximum degree of the nonzero
differences minus the divisor degree. Singletons need no reduction.
An over-budget list must have residual degree above the largest $E$
shown, with no affine dimension assumption. This is a written bound
with an [arithmetic verifier](../../../scripts/probes/probe_shortened_ladder.py).
It leaves the unrestricted first failure open.

## Interpolation with a last-exponent cap

Use the [fifth-order spaces](shortened-five.md#interpolation) over
$K=F(X)$, where $F$ is the packed field and the Hasse jets $Y_0,\ldots,Y_5$
have weights $0,\ldots,5$. At the endpoint set $k=E+1$. Use the following
primary multiplicity $m$, weight $W$, total degree $V$ and last exponent
cap $c$. The next columns give the monomial count $Z$, sum $T$ of
degrees, enlarged local rank bound $A$ and surplus
$S=m(E+g)Z-ET-(N+E)A$.

| $E$ | $m$ | $W$ | $V$ | $c$ | $Z$ | $T$ | $A$ | $S$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1065000|66|255|840|23|61747301264|28938627079922|46102447408|372401059729152|
|1065050|67|255|851|22|62063279287|29433527233973|47223930063|417991406842207|
|1066275|71|257|902|20|66991475330|33520067112157|54243424838|384226387538451|

There are two further profiles $(m,b,v)=(78,290,995),(540,1980,6702)$
without last caps. Here $b,v$ denote weight and total degree. All
surpluses are positive, so in particular the primary supplies a nonzero
equation on the whole list. Formal coefficient widths $m(E+g)-Et$ at
degree $t$ are lower bounds even when negative.

To adapt the [mixed determinants](shortened-five.md#mixed-determinants-and-the-local-rank)
at order $s=5$, fix the last derivative exponent $e_s$ and write
$c'=c-e_s$. For a requested gain $a$ start at $r=a$. At index $i$ put
$$
 d=s+1-i,\quad n_i=\min\{n\ge0:(d-1)n+\min(n,c')\ge r\},
 \quad r\gets(r-n_i-e_i)_+ .
$$
Require $n_1\le l$ for value exponent $l$ and
$\sum_i(n_i+i e_i)\le b$. The $n_i$ decrease weakly since the
capacity at $n_i$ drops by $n_i$ at the next step. In particular
$n_s\le c'$. Use heads of heights $h_t=\#\{i:n_i\ge t\}$ for
$t=1,\ldots,n_1$. Only the first $c'$ heads may reach index $s$.
Limit the others to $s-1$. In each determinant the top row has
strictly larger maximum index than all others, so at most one
new $Y_s$ occurs per permitted head.

A head takes letters of indices at most its height. Its capacity is
$s-h_t$ for a permitted head and $s-1-h_t$ otherwise. For letters
of index at least $i$ the total eligible capacity is
$$
 (s-i)n_i-\sum_{j>i}n_j-(n_i-c')_+ .
$$
Matching largest letters first, the unmatched count is the maximum
of zero and all excesses of tail counts over those capacities.
The gain, the sum of head heights plus matched letters, is therefore
at least $a$ by the recurrence and $a\le\sum_i(n_i+e_i)$.
The determinant order and triangularity proof is unchanged.

For $d>1$ the minimum is
$\max(\lceil r/d\rceil,\lceil(r-c')/(d-1)\rceil)$.
For $d=1$ take $r$ when $r\le c'$ and count zero choices otherwise.
The minimum and the residual after subtracting it are nondecreasing
where feasible, and the residual is at most $\lfloor r(d-1)/d\rfloor$.
The suffix count thus uses the same geometric-series recurrence with
the new minimum and exactly one choice for the fixed last exponent,
whose weight has already been removed. Each gain $a$ saves
$(m+1-a-n_1)_+$ orders per eligible derivative tuple, since
$v\ge b+m-1$. The verifier compares this calculation against
[band compression](all-order-taylor.md) at small orders five and six.

## A section that includes singular targets

First count the zeros of the primary leading coefficient separately.
Off that closed set, take the squarefree product of the factors
involving $z=Y_5$ over $K$. Use primitive representatives over $F[X]$.
For any nonempty remaining product write $d,w$ for its jet degree and
weight, $\Delta$ for its maximum of $X$-degree plus $E$ times jet
degree termwise, and $g_a$ for its free contact at site $a$.

At each target solving the product there is a first nonzero last
derivative of order $1\le r\le h=\min(c,\lfloor w/5\rfloor)$, since
the leading coefficient remains nonzero and the degree is below
the characteristic. Differentiating the free substitution $r$ times
in its last variable gives $U^r$ times the substituted last derivative.
At a hit the latter has order at least $g_a-r$. The evaluated polynomial
has degree at most $\Delta-rE$, so on any $E+g$ hits $I$,
$$
 \sum_{a\in I}g_a\le\Delta+rg\le\Delta+hg.
$$
For a count restricted to regular targets take $h=1$.

Use [telescoping cancellation](shortened-five.md#canceling-local-ranks-and-deleting-factors)
with step cutoff $m(E+g)-i(\Delta+hg)$, thresholds $(m-i g_a)_+$
and caps reduced by $i$ times all the corresponding degrees, including
the last exponent when capped. Multiplication by the product still
injects the next local images. The extra global width per reduced
monomial is at most $hg$ by Gauss's lemma and additivity. Hence
$$
 S>hg\sum_{i\ge1}Z(v-id,b-iw)
$$
suffices for an auxiliary equation vanishing on all selected targets
and omitting some irreducible factor. Here $Z$ in the sum drops the
last cap for an upper bound. For nonnegative reduced caps $(u,q)$
sum $u+1-x$ over derivative tuples of length $x$ through weight
$q$ when $u\ge q$. Otherwise use $u+1$ per tuple. Testing with
$d=0$ is valid by support inclusion. Charge the proper intersection
of the omitted factor with the auxiliary equation and delete that
factor. This counts even targets shared by several factors in the
all-target test. Every smaller product inherits the leading open.

## Graph degrees for the ordinary caps

Use the [filtered degree and incidence conventions](shortened-five.md#degrees-graphs-and-incidence)
and put
$$
 V_j(D,G)=\left((j+1)D-G\sum_{i=1}^j1/i\right)G^j/j!.
$$
For a deletion with omitted factor of weight $a$, put $D=V$,
$G=a+1$. Only when the primary profile gives the auxiliary equation
also impose the last cap $c+1$ per level. The ambient degree $U$
is at most $V_5(D,G)$. With this extra cap and $G\ge5(c+2)$,
subtract $V_5(D-c-1,G-5(c+1))$ by translating the removed simplex
by $c+1$ in the fifth exponent. Ignore smaller savings otherwise.

The base intersection has cycle degree at most
$uU$, $u=\max(v/D,b/G)$ for the selected support. Both equations
respect the optional last cap and the omitted factor fits level one.
For a rational level $p/q$ take the $q$th power of the section
and divide the resulting lengths by $q$. Indeed successive powers
of a nonzerodivisor give $q$ copies of its quotient in the filtration
of the quotient by its $q$th power. Keep the original equations at
integer levels at most $\lceil u\rceil\le1000$ for differentiation.

Use a chart equation $H$, either the factor itself or a predecessor
obtained by last differentiation. Write
$$
 \mathcal P=\partial_X+\sum_{i<5}(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal P H,\quad C_i=\partial_z^iH,\quad S=C_1,\quad
 \mathcal A=S\mathcal P-R\partial_z.
$$
For $q=\deg_z H$, on the ambient open $S\ne0$ adjoin
$t_j=C_{j+1}R^j/S$ at cost $j$ levels for $1\le j<q$, with $t_q=0$.
All $C_i$ for $i\ge1$ and $R$ fit level one. On a base component of
dimension $b'$ the [arbitrary-base ladder](separant-ladder.md#arbitrary-base-varieties)
multiplies degree by at most
$$
 \sum_{j=0}^{\min(b',q-1)}1/j! . \tag{1}
$$
For the six slots use the sixtieth-power cover instead of twelfth
powers. The last cap adds a coordinate constraint. Nonzero absolute
minors of the caps and coordinate constraints divide 60 since the
only possibilities beyond one are weights and differences of weights
through five. Thus the scaled vertices are integral and the graded
algebra is finite over its degree-one subalgebra by the same cone
argument. The free residue basis has size $60^6$. The proof by
deforming the $C_i$ independently in level one, reducing the largest
fraction index and summing over the weighted simplex now gives (1).
The same reasoning applies in five slots for the leading coefficient.

On this ambient graph
$$
 \begin{aligned}
 \mathcal A S &= S(\mathcal P S-t_1),\\
 \mathcal A t_j&=(\mathcal P C_{j+1})R^j+
 j C_{j+1}R^{j-1}\mathcal P R-t_{j+1}
 -j t_j R_z-t_j(\mathcal P S-t_1).
 \end{aligned}
$$
Thus $\mathcal A$ raises levels by at most one. In particular
$\mathcal P R$ may have weight $G+1$ and last exponent $c+2$,
but $C_{j+1}$ saves $5(j+1)$ in weight and $j+1$ in last exponent
from $a,c$. On the base $\mathcal P$ increases these two gradings
by at most one, absorbed by $S$. For Taylor coefficients $c_i$
take $N_h=S^h c_{5+h}$ starting at $N_0=z$. The recurrence
$$
 (6+h)N_{h+1}=\mathcal A N_h-h(\mathcal P S-t_1)N_h
$$
gives level at most $h+1$. The first $k$ coefficients and the tail
$c_k$ thus clear at level $k$, and the input slots recover the graph.
The identities hold without imposing $H=0$. Vanishing of $H$ at
the targets gives agreement of $\mathcal A/S$ with differentiation.

## Component prices

Put $C=43$, $L=k+4900$, $M=k+224900$. Use the
[proper cut and invariant slice estimates](shortened-five.md#reducing-the-cost-of-proper-cuts).
They require level increase at most two, defining levels at most
1000 for an initial fourfold and the level-one slice
$(Y_0-\lambda)^D$. These hold on the ladder, which is isomorphic
to the base on the open and retains generic lengths. The verifier
checks the length thresholds at each $k$. The bound
$6000V^6M^5<P_{\rm BLS}$ covers the maintained cycles and image
degrees, since the graph factors are below six. For a proper
intersection in six slots charge per base degree
$$
 A_0=\frac{65}{24}L^4,\qquad
 A_1=A_0+\frac83(Ck)^3+3(Ck)^2+2Ck+1.
$$
Use $A_0$ for regular targets by (1) in dimension four. For all
targets use $A_1$. Stratify by increasing order of the first
generically nonzero last derivative starting at one, as in the
[singular calculation](shortened-five.md#the-leading-coefficient-and-singular-locus).
The open of that derivative excludes later strata. Its predecessor
vanishes on the targets. Keep the original intersection ideal
on the ambient graph, without imposing the predecessor on the
possibly nonreduced scheme. Count the entire boundary by a proper
level-one cut on each reduced component before excluding its support
from later strata. On the boundary reselect the predecessor and
use direct incidence, with multiplier at most $8/3$ by (1) in
dimension three and at most $i+1$ in lower dimension $i$. Repeat
on each remaining boundary. The leading open ensures termination.
The same $A_1$ works for a squarefree product intersected with its
last partial, with no exponent cap and $G=w+1$.

For the leading-coefficient exception retain the fifth-order calculation
with $J=\sum_{i=0}^3(i+1)(Ck)^i$. Its allowance is
$$
 \left\lceil V_4(V,W+1)(A_*+J)+V_3(V,W+1)J\right\rceil .
$$
Take $A_*=5L^4$ in the first two rows. In the third use $A_*=A_0$
on the regular fourth-order graph by (1), replacing index five by
four in the preceding recurrence and using caps $(V,W+1)$.

## Tighter caps for the third row

Only for the third row, change deletions using the primary support
for the auxiliary equation and omitted weight
$a\ge200$. Use the following triples of caps, in order total jet
degree, derivative weight and degree in $z=Y_5$.
$$
 P=(V,a-4,c),\qquad P_i=(V,a-5i,c-i),\qquad Q=(V,a+1,c+1).
$$
Here $V=902$, $c=20$, $W=257$. For any chosen predecessor $H$ with
$q=\deg_z H\le c$, set $C_i=\partial_z^iH$, $S=C_1$,
$R=\mathcal P H$ as above. The $C_i$ have caps
$P_i$ and $R$ has caps $Q$. In particular **$R$ can exceed level one**.
The following argument is needed in place of a direct appeal to the ordinary ladder bound.

### Graph lemma

On any integral base of dimension $b$ and filtered degree $e_0$ for
$P$, meeting $S\ne0$, the graph of $t_j=C_{j+1}R^j/S$, $1\le j<q$,
with cost $j$ per $t_j$, has filtered degree at most
$$
 e_0\sum_{j=0}^{\min(b,q-1)}1/j!.
$$

Use the substitution $Y_i=U_i^{60}$ in the six coordinates, retaining
the entire finite free covered ring $A$ including any nilpotents.
Scale every triple of caps by 60 in this ring. Write $F(B)$ for the
image of the monomial space with caps $60B$. As in (1), residues of
the exponents modulo 60 give
$\dim F(lP)=60^6 e_0 l^b/b!+O(l^{b-1})$ with the eventual constant
interpretation for $b=0$. Indeed the independent choices of six residues give
a free basis of size $60^6$, sandwiching by copies at levels $l$ and
$l-O(1)$. The level algebra
$\mathcal R=\bigoplus_{l\ge0} F(lP)T^l\subset A[T]$
is finite over the algebra generated by its vertex monomials of
degree one. All vertices after scaling are integral. The cone monoid
is finitely generated and a power of each monomial is a product of
vertex monomials, by rational convex combination. Pass to the image
in $A[T]$. Thus the Hilbert function is eventually polynomial.

Independently deform $C_i$ for $1\le i\le q$ to generic polynomials
of caps $60P_i$, keeping $R$ fixed. All ranks below are computed
over a field extended by independent parameters. We need the following
coefficient estimate for every $0\le j<q$ and all sufficiently large $l$.
$$
 \dim\left(F(lP)\big/\sum_{i=1}^j C_i F(lP-P_i)\right)
 \ \le\ 60^6 e_0 l^{b-j}/(b-j)!+O(l^{b-j-1})
 \quad (j\le b).
$$
For $j=b$ the right side is an eventual constant bound, and for
$j>b$ the quotient is eventually zero.

**Why no extra dimension remains at infinity.** Form the graded ideal
$I$ with the indicated sums of multiples as pieces, multiplied by $T^l$.
We claim $I$ agrees with its saturation by $T$ in all large degrees.
The polytope for $P$ has $V>a-4>5c>0$. Each vertex has $z$ exponent
0 or $c$, at most one positive slot among slots 1 through 4 consuming
all remaining weight, or none, and value exponent either zero or
filling out the total degree. Indeed the degree cap is slack on
positive slots and the weight bound alone cannot bind $z$ before
its own cap when the other slots vanish. The identical choices give
a vertex for each $P_i$ since $V>a-5i>5(c-i)\ge0$. In particular,
every inequality active at the first vertex is active at its partner.
Write $v,v_i$ for these vertices after scaling by 60.

On the degree-zero chart inverting $f=U^v T$, use the ring
$D=(\mathcal R[f^{-1}])_0$ and $\tau=T/f$. Initially $\tau$ is a
nonzerodivisor by the inclusion in $A[T]$ and localization. On this
chart the $i$th ideal is generated by $g_i=C_i/U^{v_i}$. In fact one
can represent this as $C_i U^{nv-v_i}T^n/f^n$ for large $n$.
The exponent $nv-v_i$ obeys the shifted caps and is nonnegative
by the active-inequality property. Conversely, multiply any allowed
multiplier monomial by $U^{v_i}$ to see the quotient belongs to $D$.
The generator has an independent parameter multiplying 1, from
the vertex $v_i$. Thus successively $g_i$ is a nonzerodivisor modulo
the preceding $g$'s and $\tau$, since before extending scalars it
is monic linear in a new parameter. Consequently $\tau$ stays a
nonzerodivisor modulo the $g$'s. Indeed $\tau x=g_i y$ implies
$y\in(\tau)$ by reduction, and one cancels $\tau$.
This holds in the whole localized graded ring because $f$ is a
degree-one unit. The finitely generated $T$-torsion in $\mathcal R/I$
therefore vanishes on all vertex charts. A power of each vertex
monomial annihilates it, so module finiteness gives zero in large
degrees. This proves the claim.

After inverting $T$ the quotient is just the Laurent extension of
$A/(C_1,\ldots,C_j)$. Thus at large $l$ the displayed coefficient
dimension equals the dimension of the affine filtered image on that
quotient. Each generic $C_i$ is a nonzerodivisor on the preceding
affine quotient by its independent constant coefficient and fits
level one since $P_i\le P$. Its filtered Hilbert function is bounded
by the first backward difference of the preceding function, by
injective multiplication. These functions are eventually polynomial
as images of $\mathcal R$. Successive differences give the claimed
leading bound, with eventual zero after dimension zero.

**Applying the coefficient estimate.** For a graph level $l$ take
fraction monomials of cost $r\le l$ with coefficients in
$F((l-r+K)P)$, where the fixed offset $K$ covers all eventual
statements and all residue representatives. Before deformation the
space contains $60^6$ independent copies of the original graph space.
Clearing $S^l$ places this calculation in a fixed finite-dimensional
part of $A$. Multiplication by $S$ is injective before deformation by
freeness over the base domain and afterwards by the independent constant
coefficient. Taking ranks of columns shows that deformation can only
increase the dimension.

For a monomial of largest index $j$, reduce its coefficient modulo
the sum in the coefficient estimate using
$$
 C_1 t_j=C_{j+1}R^j,\qquad
 C_i t_j=C_{j+1}R^{j-i+1}t_{i-1}\quad(2\le i\le j).
$$
Indeed for $1\le i\le j$ the exact identities of cap vectors are
$$
 P_{j+1}+(j-i+1)Q+(i-1)P=P_i+jP .
$$
Consequently these reductions keep the assigned coefficient caps
and decrease the fraction exponent vector in reverse-index lexicographic
order, without increasing fraction cost. No uniqueness is required.
The constant monomial uses $j=0$. Terms with $j>b$ reduce away
even if $r=l$. For each $j\le b$ sum the bound with argument $l-r+K$
over $r=\sum_{i=1}^j i m_i$, $m_j>0$ when $j>0$. The leading term
is $60^6 e_0 l^b/(b!j!)$ by integrating the polynomial over the
weighted simplex, or by the pole at one of
$\prod_{i=1}^j(1-x^i)^{-1}(1-x)^{-(b-j+1)}$.
Divide by $60^6$. This proves the graph lemma.

### Differential levels and accounting

On the ambient open graph $\mathcal A=S\mathcal P-R\partial_z$
raises caps by at most $P$ on base polynomials. Multiplication by
$S$ absorbs the possible increase of one in weight and last exponent
under $\mathcal P$. In $R\partial_z$ one loses five in weight
and one in last exponent. The ladder identities yield
$$
 \mathcal A t_j=(\mathcal P C_{j+1})R^j+
 j C_{j+1}R^{j-1}\mathcal P R-t_{j+1}
 -j t_jR_z-t_j(\mathcal P S-t_1).
$$
Use $t_q=0$. The first two terms have caps at most
$P_{j+1}+jQ+(0,1,1)=(j+1)P$.
Both $R_z$ and $\mathcal P S$ fit $P$.
Thus $\mathcal A$ raises level by at most one on the graph.
Since $\mathcal A S=S(\mathcal P S-t_1)$,
$N_h=S^h c_{5+h}$ starts at $z$ and satisfies
$(6+h)N_{h+1}=\mathcal A N_h-h(\mathcal P S-t_1)N_h$.
This gives level $h+1$ and suffices for all the common-denominator
and tail estimates through $k$. The invariant slice still has
$(Y_0-\lambda)^V$ in level one. At targets the predecessor equation
vanishes, ensuring the trajectory condition as in the original proof.

The omitted factor fits rational level $a/(a-4)$ and the auxiliary
fits $W/(a-4)$ because both have degree at most $V$ and last
exponent at most $c$. Their intersection has cycle degree at most
$$
 \frac{aW}{(a-4)^2}
 \left[V_5(V,a-4)-V_5(V-c,a-4-5c)\right].
$$
Indeed the volume subtracted is the translate by $c$ in the last
exponent, and the rational section argument applies twice.
Keep the original equations at levels at most two on this chart.
The first nonzero last derivative and all later ones still fit level
one, so a boundary costs a single level. Apply the graph lemma
componentwise with generic lengths unchanged on the open graph.
The same lemma applies to each reselected predecessor on each
boundary component, since the cap bounds still hold. Use $A_0$ and
$A_1$ above with this new cycle bound. All
other deletions, the separate singular option, and the lower-dimensional
boundary estimates keep the old bounds. In particular neither a change
of filtration on an existing graph nor an assumption that all strata
share a single predecessor is needed.

## Remaining products and the total

At each weight failing the last profile's regular test at degree zero,
test every degree $1,\ldots,V$. Let $d_w$ be the largest failing degree
or zero if none fails. This avoids assuming monotonicity of the
upper estimate where degree drops below weight. In all three rows
only weights 5 through 17 have positive $d_w$.

When $d_w>0$ use $D=\max(w+1,d_w)$ and $G=w+1$. The remaining
squarefree product is a level-one equation with reduced regular graph.
Apply (1) to its base in dimension five, where $R$ fits level one.
The regular graph is invariant. Use the dimension-five estimate of
[the differential argument](shortened-five.md#reducing-the-cost-of-proper-cuts)
to obtain the terminal allowance
$$
 T(w)=\left\lceil V_5(D,G)
 \left(\sum_{j=0}^{\min(5,\lfloor w/5\rfloor-1)}1/j!\right)
 \max(kM^4,k^4 C^5/D)\right\rceil .
$$
Set $T(w)=0$ otherwise. This uses only the arbitrary-base ladder
estimate. The last support $(540,1980,6702)$ is important for
these small terminal weights.

Let $D_{i,b}(a)$ be the ceiling of the applicable base intersection
bound for profile $i$ and factor weight $a$, multiplied by $A_b$
before rounding. Compute regular and all-target prices $P_0,P_1$,
both zero for $w<5$. For the regular price choose the first profile
$i$ passing the regular degree-zero test, or the last if none passes.
Use
$$
 P_0(w)=\max\left(T(w),\max_{5\le a\le w}
       (D_{i,0}(a)+P_0(w-a))\right).
$$
Indeed a regular root on a retained factor stays regular after
deletion. If no profile passes at degree zero, the last profile
either passes at the actual degree or the terminal bound applies.

For $P_1(w)$ one option is to count the singular intersection
separately and use $P_0(w)$ on the rest. This costs
$$
 \lceil V_5(V,w+1)A_1\rceil+P_0(w).
$$
For each profile $i$ passing the all-target test at degree zero
another option is
$$
 \max_{5\le a\le w}(D_{i,1}(a)+P_1(w-a)).
$$
Take the minimum over these options. Each is an upper bound by
induction on exact remaining weight. The opening ceilings are
the leading allowance plus $\max_{w\le W} P_1(w)$.

| $E$ | Leading allowance | Maximum all-target price |
|---:|---:|---:|
|1065000|4554153581542116756283260529414358813|148564047783155548280220545545134525440|
|1065050|4623318786633458963630531275366975261|149447053440101617248942832428900502133|
|1066275|2901243173244979193853767539516303695|151101783340539950060204997395626224121|

Run from the repository root with assertions enabled.

    python3 -B scripts/probes/probe_shortened_ladder.py

The verifier uses [the shared rank routines](../../../scripts/probes/probe_shortened_five.py).
It checks the small capped ranks against an independent computation,
the interpolation surpluses, the inequalities for the section prices,
the compatible vertex constraints and reduction identities for the
third row, and the weight recurrences. The geometric estimates and
the specialization argument are written proofs. No optimality of
these endpoints is asserted.
