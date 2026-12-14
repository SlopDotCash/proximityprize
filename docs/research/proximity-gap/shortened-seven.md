# A seventh-order bound for shortened lists of bounded affine dimension

Put $N=2^{29}+1$ and
$B=\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Use characteristic zero or characteristic at least the BLS scalar prime.
Fix $N+e$ distinct sites, any received word and an affine flat of
dimension at most $R$ in the polynomials of degree at most $e$.
For $0\le e\le E$ in either column below, the number of members
with at least $e+g$ hits is at most
$$
 149434088182005743450470237499834562951 < B.
$$

| $R$ | $E$ at $g=12583044$ | $E$ at $g=12571044$ | $m$ | $W$ | $V$ |
|---:|---:|---:|---:|---:|---:|
|25|1345331|1342904|280|1368|2885|
|32|1336804|1334393|224|1104|2320|
|40|1328410|1326012|192|917|2008|
|50|1319025|1316651|160|774|1686|
|64|1307471|1305094|136|645|1435|
|80|1295186|1292826|120|547|1282|
|100|1281958|1279608|104|468|1117|

At length $2^{30}$ and degree bound $D=2^{29}-1$ these columns
correspond to **549,453,955** and **549,441,955** agreements.
Pack any finite positive interleaving by powers of one transcendental,
taking dimension over the extended field. For a nonsingleton list
subtract a fixed member, let $d$ be the maximum degree of the
differences and divide them by a common polynomial of degree $h$.
Use residual degree $e=d-h$. Remove all divisor roots on the grid
and puncture further to $N+e$ sites, possible since $h\le D-e$.
Transform the received values in the same way. This loses at most
$D-e$ hits. Division is injective and linear on the span of differences.
As in [shortening and padding](shortened-five.md#shortening-and-padding),
multiplying by the locator of $E-e$ new sites and prescribing zero
there preserves dimension and reduces the proof to the endpoint $E$.

Together with the [dimension-24 theorem](weighted-plane-lists.md),
an over-budget list at either original agreement count needs packed
affine dimension at least 25. Through dimension 100 its residual
degree must exceed the entry for the first row covering that dimension.
This is a written bound with an [arithmetic verifier](../../../scripts/probes/probe_shortened_seven.py).
Larger residual degrees and the unrestricted threshold remain open.

## Two interpolation supports

Write $F$ for the packed field and $K=F(X)$. Take $s=7$ with
Hasse jets $Y_i$ of weight $i$ for $0\le i\le s$. Use the primary
profile $(m,W,V)$ in the table and an auxiliary profile obtained
by multiplying each entry by $5/4$ and taking floors. For either
profile $(m,b,v)$ impose degree cap $v$ and weight cap $b$.
Let $Z(v,b)$ count jet monomials, $T$ sum their degrees and $A$
bound the enlarged local rank. The [interpolation argument](shortened-five.md#interpolation)
uses widths $(m(E+g)-Et)_+$ at jet degree $t$. Its sufficient surplus is
$$
 \Sigma=m(E+g)Z(v,b)-ET-(N+E)A.
$$
Both profiles satisfy $v\ge b+m-1$. Use the
[mixed determinant proof](shortened-five.md#mixed-determinants-and-the-local-rank)
with seven positive slots. In particular a gain $a$ starts with
$r=a$, takes $n_i=\max(0,\lceil r/(8-i)\rceil)$ and updates
$r\gets r-n_i-e_i$ for derivative exponents $e_i$. Count the $a$-th
saving for value exponents $\lceil a/7\rceil$ through $m-a$ when
$\sum(i e_i+n_i)\le b$. The verifier computes $A$ by this recurrence.
Both surpluses are positive, giving a nonzero primary equation $Q$
on every target. In every row the displayed $E$ is the largest
integer with positive primary $\Sigma$, since $T+A>mZ(V,W)$ there.
This tests the stated lower bound on surplus, which drops positive parts.

## Reconstructing the flat on a regular graph

Enlarge the flat to dimension $R$ and write its elements as
$f=f_*+\sum_{\nu=1}^R a_\nu b_\nu$ with distinct basis degrees.
By the [Wronskian calculation](taylor-span-rank.md#short-reconstruction),
the first $R$ Hasse coefficients at $X$ recover the $a_\nu$ by an
affine map over $K$. Indeed the leading determinant coefficient
is the product of the leading coefficients times the Vandermonde
in the degrees divided by $\prod_{i<R}i!$. All degrees are below
the characteristic in positive characteristic.

For an equation $H$ in slots through $1\le j\le7$ with caps
$(V,G-1)$, $V\ge G\ge j+1$, write
$$
 z=Y_j,\quad S=H_z,\quad
 \mathcal P=\partial_X+\sum_{i<j}(i+1)Y_{i+1}\partial_{Y_i},\quad
 A_0=\mathcal P H.
$$
On $S\ne0$ adjoin $t=-A_0/S$. On this ambient graph use
$$
 \mathcal V=S\mathcal P-A_0\partial_z+
 (-\mathcal P A_0-t(A_0)_z-t\mathcal P S-t^2 S_z)\partial_t,
 \qquad \mathcal D=\mathcal V/S.
$$
The derivation preserves the graph equation. At target jets $H$
vanishes identically over $K$, so $t$ is the derivative of the
last jet and evaluation intertwines $\mathcal D$ with differentiation.

At level $r$ require degree at most $rV$, weight at most $rG$
and $t$-exponent at most $r$. **Count $t$ in all three caps**,
with degree one and weight $j+1$. Then $St+A_0$ fits level one
and $\mathcal V$ raises level by at most one. On base variables
the increase is at most $(V-1,G-j)$, and coefficient differentiation
only multiplies by $S$. The polynomial $\mathcal Vt$ has caps
$(V,G+1,2)$, replacing a factor of caps $(1,j+1,1)$. These
bounds extend by the product rule.

Set $c_i=Y_i$ through $j$ and continue with
$(i+1)c_{i+1}=\mathcal D c_i$. We have
$\mathcal V S=S(\mathcal P S+tS_z)$ on the graph. Thus
$N_h=S^{h-1}c_{j+h}$ has level at most $h$ for $h\ge1$ by
$$
 N_1=t/(j+1),\qquad
 (j+h+1)N_{h+1}=\mathcal V N_h-(h-1)(\mathcal P S+tS_z)N_h.
$$
Put $L=R-1-j$ and $J=43L$, depending on $j$.
All first $R$ coefficients clear by $S^{L-1}$ at level $L$.
The Wronskian inverse gives a polynomial $f(Z)$ retaining those
jets and recovering the graph coordinates. Its tail test
$c_R=f^{[R]}(X)$ clears at level $L+1$ and holds at every target.

## Degree and incidence

Use [filtered degree and proper sections](shortened-five.md#degrees-graphs-and-incidence)
with the three simultaneous caps above. The exponent cone is
rational polyhedral, so the graded algebra is finitely generated
and the same Hilbert growth argument applies. All variables fit
level one. A proper section of level $u$ multiplies degree by at
most $u$, retaining generic lengths on open complete intersections.
The base ambient degree is
$$
 V_j(V,G)=\left((j+1)V-G\sum_{i=1}^j 1/i\right)G^j/j!.
$$
For a dimension-$b$ base of degree $e_0$, dropping $t$ from the
first two caps bounds the cylinder Hilbert function by $r+1$
times the base function. Cutting by $St+A_0$ at level one gives
graph degree at most $(b+1)e_0$ and preserves lengths on $S\ne0$.

Direct incidence on a reduced graph component of dimension $b$
and degree $e_0$ costs $e_0J^b$. In positive dimension at most
$E$ sites are identically fixed hits because $E+1$ evaluations
recover $f$, hence the graph point. Each remaining hit is a proper
level-$L$ cut. With $a$ fixed hits the incidence ratio satisfies
$(N+E-a)/(g+E-a)\le N/g<43$. Sum over sites and induct, starting
with degree in dimension zero.

## Two common proper sections

For a dimension-$b$ open complete intersection on the graph with
defining levels at most $1\le U\le6$, charge per unit cycle degree
$$
 F_j(b,U)=
 \begin{cases}
 J^b & b<3,\\
 \dfrac{2L+1}{2L-U+1}J^{b-1} & b\ge3.
 \end{cases}
$$
To prove the second line consider a current component of dimension
$d$, reduced degree $e_0$ and generic length $\ell$. On a
non-invariant minimal prime some iterate of $\mathcal V$ of order
at most $\ell$ on a defining equation cuts properly. Indeed, in
the localized ring take $y$ in the prime with $\mathcal V y$
outside. Then $y^\ell$ is in the defining ideal and
$\mathcal V^\ell(y^\ell)$ reduces to $\ell!(\mathcal V y)^\ell$
modulo the prime. Apply the product rule. Thus at defining levels
at most $A_1$, a cut costs at most $A_1+\ell$. On invariant primes
take the tail cut if generically nonzero. These functions vanish
on all current targets by differentiation and reconstruction.

On an invariant component with identically zero tail, differentiate
the first $R$ identities
$c_i=f_*^{[i]}(X)+\sum a_\nu b_\nu^{[i]}(X)$.
Cancellation, including at $i=R-1$ by the tail equation, gives
$\sum(\mathcal D a_\nu)b_\nu^{[i]}(X)=0$ for all $i<R$.
Hence $\mathcal D a_\nu=0$ for all $\nu$. Use the
[invariant slice](differential-cuts.md#invariant-components)
in the full polynomial coefficient space. Pulling back forms
with cleared denominators bounds the projective image degree by
$e_0L^d$. Its dimension is $d$ by recovery. The homogeneous ideal
and its infinity section are stable under coefficient differentiation
fixing the variables, hence so are top primes at infinity by the
length argument. No such prime contains the evaluation form
$\sum x_iX^i$ since repeated differentiation would put all $x_i$
there. Thus the generic hyperplane $\sum x_iX^i=\lambda u$, with
homogenizing coordinate $u$, retains the full degree on the affine
part. Evaluation is transcendental over $K$ by homogenizing any
putative relation and restricting to infinity. Localizing in
evaluation preserves the injection into the source slice
$Y_0=\lambda$. This slice costs at most $e_0/V$ since
$(Y_0-\lambda)^V$ has level one and multiplies lengths by $V$.
Pullback in dimension $d-1$ bounds image degree by
$e_0 L^{d-1}/V$. Linear incidence in coefficient space therefore
costs at most $e_0 J^{d-1}43/V\le e_0 J^{d-1}$.

Remove such invariant supports after counting them, including their
intersections. At large lengths pay individually on the reduced
component for one proper cut and direct incidence. For smaller
lengths use one common linear combination of the available cuts
avoiding every remaining minimal prime. This is possible over the
infinite field $K$. Open restriction and proper cutting preserve
the complete intersection. The following accounting applies for
$b\ge3$.

1. Initially, if $\ell\ge 2L-U+1$, a derivative cut on the reduced
   support followed by direct incidence costs per unit cycle degree
   at most $(U+\ell)J^{b-1}/\ell\le F_j(b,U)$. For all remaining
   components take the first common cut at level $2L$, which also
   fits the tail.
2. Put $q=\lceil4L/41\rceil$. At dimension $b-1$ charge lengths
   $\ell\ge q$ individually. Including the first cut, the cost fits
   $J^{b-1}$ per original degree by $2L(2L+q)\le Jq$. Other
   components take a second common cut at level $2L+q-1$.
3. At dimension $b-2\ge1$, take a single proper derivative or tail
   on each remaining reduced support. Its cost per length is at most
   $(2L+q-1+\ell)/\ell\le 2L+q$. Direct incidence on the section
   fits by $2L(2L+q-1)(2L+q)\le J^2$.

Invariant tail-zero charges fit at each stage since each preceding
common level is at most $J$. The verifier checks both inequalities
for the levels used. The bound $10^4\cdot3000^8\cdot500^2\cdot100^7
<P_{\rm BLS}$ covers all lengths used in differentiation, including
at infinity. It allows the base ambient degree, initial section and
graph factors, two common cuts and the coefficient image bound.
The final individual cuts go directly to incidence.

## Leading coefficients and singular jets

Start with $Q$ at order seven. At each order $j\ge1$ count zeros
of the leading coefficient in $Y_j$ recursively in the earlier
slots. This includes factors omitting $Y_j$. If there is no last
dependence just descend. At order zero there are at most $V$ roots
over $K$. Away from leading zeros use the squarefree product $H$
of all factors involving $Y_j$. Set $A_j=V_j(V,W+1)$. Regular
targets for $1\le j<7$ cost at most $(j+1)A_j F_j(j,1)$ by
the hypersurface and graph bounds.

Since degrees are below the characteristic when positive, $H,H_z$
are coprime. Their intersection if nonempty has dimension $j-1$
and cycle degree at most $A_j$. Use the
[singular strata](shortened-five.md#the-leading-coefficient-and-singular-locus)
in increasing order of the first generically nonzero positive
last derivative $h\ge2$. On $\partial_z^h H\ne0$ later strata
are absent. Exclude earlier closed supports after counting their
boundaries. Use $\partial_z^{h-1}H$ as the chart equation. Its
vanishing at targets suffices, so add only the graph relation to
the original complete intersection and retain the lengths. On
each current reduced component, the omitted boundary is a proper
level-one cut. Rechoose the first nonzero derivative, use direct
incidence and repeat on the next boundary. The leading open ensures
that some derivative works throughout. The resulting singular
charge at every positive order is at most
$$
 A_j\left(j F_j(j-1,1)+\sum_{i=0}^{j-2}(i+1)J^i\right).
$$
Call the sum of all lower-order charges including order zero
$\mathrm{lead}$, and the singular charge at seven $\mathrm{sing}$.

## Removing regular factors

Each remaining target solves exactly one last-dependent factor
regularly. For a product of remaining factors of weight $w$, apply
the [local rank cancellation](shortened-five.md#canceling-local-ranks-and-deleting-factors)
at order seven. The last free derivative is now in $Z_7$, so the
same contact bound holds with gap $g$. Dropping the degree reduction
from the monomial counts gives the sufficient test
$$
 \Sigma>g\sum_{i\ge1}Z(v,b-iw)
$$
with negative weight caps empty. The subtraction uses exact
intermediate ranks, with the mixed bound only at the first step.
The test supplies an auxiliary equation omitting some remaining
irreducible factor. For each profile find the first passing weight
by monotonicity, taking the larger of its thresholds for the two
gaps. Let $c_w,p_w$ be these common thresholds for the auxiliary
and primary profiles respectively.

| $R$ | 25 | 32 | 40 | 50 | 64 | 80 | 100 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $c_w$ | 155 | 126 | 105 | 90 | 76 | 65 | 56 |
| $p_w$ | 1047 | 852 | 749 | 627 | 519 | 472 | 386 |

Use the primary for $w\ge p_w$ and the auxiliary for
$c_w\le w<p_w$. For an omitted factor of weight $a$, choose an
integer $\lceil v/V\rceil\le u\le6$ and set
$G'=\max(a+1,\lceil b/u\rceil)$. The proper intersection has
levels one and at most $u$ in caps $(V,G')$. Its regular graph
therefore costs at most
$$
 D_w(a)=\left\lceil\min_u 7u V_7(V,G')F_7(6,u)\right\rceil.
$$
Below $c_w$ charge the whole product by its regular graph. Induct
on exact remaining weight with
$$
 P(w)=
 \begin{cases}
 0 & w<7,\\
 \lceil8 V_7(V,c_w)F_7(7,1)\rceil & 7\le w<c_w,\\
 \max_{7\le a\le w}(D_w(a)+P(w-a)) & w\ge c_w.
 \end{cases}
$$
The bound is $\lceil\mathrm{lead}+\mathrm{sing}+\max_{w\le W}P(w)\rceil$.
The maximum across rows occurs at $R=100$. There the singular
order-seven charge alone rounds up to
96589472993133573739319723910706166481. The total leaves
4661099439952912978351917027066961534 below $B$.

Run from the repository root with assertions enabled.

    python3 -B scripts/probes/probe_shortened_seven.py

The verifier uses the [shared rank routines](../../../scripts/probes/probe_shortened_five.py)
and independently enumerates the gain conditions at all nine pairs
of weight caps $7,13,21$ and multiplicities $5,10,16$. For each
of the fourteen endpoints it checks positive surplus and failure
of the primary surplus test one degree higher. This last check
limits the fixed interpolation profiles and gives no failing list.
