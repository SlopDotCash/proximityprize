# Interval envelopes with a retained final factor

Put $n=2^{30}$, $k=2^{26}$, $D=k-1$, and
\[
 P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513,
 \qquad B=154095187621958656428822154526901524485.
\]
At **$A=213711673$ agreements**, every such instance is safe through
**860,030,151 errors**, and its first failure is at least **860,030,152**.
This adds **48,327 safe errors** to the preceding four-grade bound
859,981,824 (and 72,327 to the earlier interval bound). The theorem is uniform over every prime $p\ge P_{\rm BLS}$,
every injective length-$n$ grid over $\mathbb F_p$, every positive finite
interleaving width, and every pair of received words. It bounds Grand MCA
bad labels by $B\le\lfloor p/2^{128}\rfloor$ at the stated agreement count.

This is a **computer-assisted mathematical proof**, using the written
interpolation, strict-factor, rank and persistence arguments cited below.
There is no end-to-end Lean formalization. The executable certificate uses
only exact integers and rational numbers. It is neither an exact first-failure
threshold nor a solution of the full prize.

The prior in-tree interval proof gives 859,957,824 safe errors. The [four-grade
quadratic graph calculation](pp26-sixteenth.md) at 213,760,000 agreements gives 859,981,824.
The present improvement combines four changes: separate auxiliary spaces for
individual removal strips; signed inequalities whose valid weighted-degree
intervals overlap; a smaller primary chosen against the total degree charge;
and partial summation with the actual final factor retained in every earlier
round. Sections 1–2 include the four-grade graph argument so no untracked
mathematical dependency is needed.

## 1. Setup and the new grading

Use the scalar projection, one polynomial witness per bad label, original
nonjoint supports, \(A\) marked hits, and strict factor assignment of
[third quotient, §§1–2](mca-third-quotient.md). Work over
\(K=\mathbb F_p(X)\), keeping the site variable in the coefficient field.
All differential operations below use ordinary jets; divided jets give
the same cap spaces since the factorials are units.

For a monomial \(Z^c U_0^s U_1^i U_2^j U_3^\ell\), let
\[
 t=s+i+j+\ell,\qquad I=i+2j+3\ell,\qquad z=j+2\ell.
\]
The four grades used for the **direct graph count** are
\((c+t,t,I,z)\). The earlier interpolation already used \(z\), but its
final quadratic count discarded it. Maxima for each grade add on
products of nonzero polynomials, by multiplying highest parts.

Suppose a regular irreducible assigned factor \(f\) has index seven
and degree two in \(U_3\). Its actual \(z\)-maximum is exactly four:
a term containing \(U_3^2\) gives the lower bound, while
\(2(j+2\ell)\le I+\ell\le9\) gives the upper bound by integrality.
Write its actual four maxima as \(g=(h,d,7,4)\). We only need the new
count for \(d=20\) and \(430\le h\le456\).

Set
\[
 S=f_3,\quad C=f_{33},\quad
 \mathcal P=\partial_X+U_1\partial_0+U_2\partial_1+U_3\partial_2,
 \quad R=\mathcal P f,\quad
 \partial=\mathcal P-(R/S)\partial_3.
\]
We work on \(f=0,S\ne0\). Here \(C_3=0\). Adjoin \(T\) with
\(ST+CR=0\); this is an isomorphic graph on that open, and needs no
assumption that \(C\) is nonzero at a particular point. Put
\[
 u=(1,1,3,2),\quad s_*=g-u=(h-1,d-1,4,2),\quad
 L=(h-1,d-1,5,3).
\]
Give \(T\) grade \(L\). The shift \(\mathcal P\) adds at most
\((0,0,1,1)\). Thus \(S\) fits \(s_*\), both terms of the graph equation
fit \(s_*+L\), and \(\partial S=\mathcal P S+T\) fits \(L\).

For \(\mathcal A=S\partial\), differentiation of the graph relation
and cancellation of \(S\) give
\[
 \mathcal A T=-(\mathcal P C)R-C\mathcal P R
               -T R_3-T(\mathcal P S+T).                 \tag{1}
\]
Every term fits \(2L\), in **all four grades**. For example the first
two terms have grade at most
\((2h-2,2d-2,10,6)=2L\). On each original letter, \(\mathcal A\)
increases its grade by at most \(L\). The product rule extends this to
all polynomials in the graph coordinates.

For \(N_i=S^i\partial^{3+i}U_0\),
\[
 N_0=U_3,\qquad
 N_{i+1}=\mathcal A N_i-i(\mathcal P S+T)N_i.
\]
Consequently \(N_i\) fits \(u+iL\). Since \(u\le L\), the four
terminal equations at orders \(k,k+1,k+2,k+3\) fit the embedding by
all monomials through \((k+1)L\). This verifies the derivative step
for the new cap, rather than assuming the old recurrence preserves it.

## 2. Volume and the graph equation's cost

Let \(M(H,V,W,U)\) count monomials in the five original variables
with these four caps. In the chamber
\(H>V>W>0\), \(W/2<U<2W/3\), write \(P=120\operatorname{vol}\)
for the five-dimensional volume of their real polytope. Define
\[
 b=W-\frac32U,\qquad
 F_0=VH-\frac12V^2-\frac13HW+\frac1{18}W^2.
\]
Then
\[
 P(H,V,W,U)=
 \frac{360(2HV-V^2)W^3-330HW^4+85W^5}{216}
 -\frac{40F_0b^3-10(H-W/3)b^4+2b^5}{3}.              \tag{2}
\]

Here is a direct integration. Without the last cap the first term is
the previous \(P_5\). In the deleted corner put \(r=j+2\ell\).
For \(U<r<2W/3\), one has
\(2r-W\le\ell\le r/2\) and \(0\le i\le W-2r+\ell\).
Integrating the zeroth and scalar exponents first gives
\(F(q)=(V-q)(H-(V+q)/2)\), where \(q=i+r-\ell\).
Put \(x=W-3r/2\). The remaining integral for the deleted volume is
\[
 \frac23\int_0^b
 \left(\frac{F_0x^2}{2}-\frac{(H-W/3)x^3}{6}
                  +\frac{x^4}{24}\right)dx.
\]
Multiplication by 120 gives exactly the subtracted expression in (2).
The body \(L=(h-1,d-1,5,3)\) is strictly in this chamber.

Write \(D_v\) for directional differentiation in the four cap
coordinates. Quotienting by \(f\) gives the exact dimension
\(H_f(v)=M(v)-M(v-g)\). In graph degree \(r\), before imposing its
relation, the \(T\)-layers are \(T^a H_f((r-a)L)\).
Subtract the subspaces
\[
 T^{a-1}(ST+CR)\,H_f((r-a)L-s_*),\qquad 1\le a\le r.
\]
Their leading coefficients are multiplication by \(S\), injective
modulo \(f\). They are independent by their highest \(T\)-powers.
Thus the image dimension is at most
\[
 H_f(rL)+\sum_{a=0}^{r-1}
              \big(H_f(aL)-H_f(aL-s_*)\big).             \tag{3}
\]
The same holds at \(r=m(k+1)\) for products of \(m\) coordinates
of the stated embedding. It yields degree at most
\[
 \boxed{(k+1)^4\left(\frac{D_gP(L)}5+
                           \frac{D_gD_{s_*}P(L)}{20}\right).}       \tag{4}
\]
In particular, the second term is retained: ignoring the graph equation's
cost would give an invalid improvement.

### Lattice terms in the two differences

The use of the leading volume in (3) needs more than an undifferenced
\(O(r^4)\) lattice estimate. An exact sum that verifies the relevant
coefficients is as follows. For \(H\ge V\ge W\), put
\[
 F(v)=(H+1-V)\binom{V-v+3}{3}+\binom{V-v+3}{4},
\]
with binomials zero below their usual range. At fixed \(r=j+2\ell\),
put \(a=\max(0,2r-W)\) and \(b=\lfloor r/2\rfloor\).
In this chamber the layer count is
\[
 F(r-b)-F(r-a+1)-(b-a+1)
              [F(W-r+1)-F(W-r+2)].                      \tag{5}
\]
Sum (5) over \(0\le r\le U\). This comes from summing the allowed
first-jet exponents and subtracting their tail above \(W-2j-3\ell\).

Splitting the finite sums at \(2r=W\) and by parity gives the same
leading polynomial (2). The degree-four coefficient has no residue
dependence. At degree three the only potentially periodic codimension-two
face is \(j=0,j+2\ell=U\); its residue is \(U\bmod2\).
Indeed all other pairs of facet normals span a primitive rank-two
sublattice; the exceptional pair has index two. Nonprimitive faces of
higher codimension contribute only degree at most two. Equivalently,
these assertions follow by expanding the binomials in (5) separately
on the two parities.

Both shifts used here have even last coordinate: \(g_4=4\) and
\((s_*)_4=2\). Thus the exceptional residue is unchanged in all four
terms of the second difference. Its degree-three leading term cancels.
The ordinary degree-four term also loses two degrees under two shifts.
It follows that
\[
 H_f(rL)=\frac{D_gP(L)}{120}r^4+O(r^3),\qquad
 H_f(rL)-H_f(rL-s_*)=
            \frac{D_gD_{s_*}P(L)}{120}r^3+O(r^2).
\]
Summing and multiplying by \(4!\) proves (4). The verifier independently
recovers these coefficients from exact lattice sums for every one of
the 27 heights and all six residue classes modulo six; it checks ten
successive values in each regression. These finite checks validate the
implementation, while the finite-sum and residue argument above justifies
the asymptotic step.

### From degree to bad labels

Apply [the regular rank and persistence argument](mca-third-quotient.md#rank-three-and-the-last-curve)
on this isomorphic graph. The first three terminal hyperplanes cut
properly near each selected point with scalar fixed. The fourth either
cuts the remaining curve properly or leaves an affine polynomial family.
The original nonjoint supports bound that family's bad scalars by
\(n-A+1\). A curve with varying scalar has degree at least the number
\((k+1)(h-1)\) of independent scalar powers supplied by the embedding;
this exceeds \(n-A+1\) here. A curve with constant scalar costs one
label. Hence the ceiling of (4) bounds all assigned labels on the factor.
The argument treats the entire regular quadratic case in the stated
height and degree range, without a genericity assumption on its coefficients.

## 3. Exact intervals for signed comparisons

Use the five caps $(H,V,W,L_3,U)$ on
$(c+t,t,i+2j+3\ell,\ell,j+2\ell)$ from
[the interval proof](mca-sixteenth-interval.md). Let $N,J$ denote the
population and the sum of total jet degree. A current primitive squarefree
product has actual grades $(h,d,w,a,z)$ and weighted site degree $\delta$.
These grades add under multiplication. In particular $h\ge d$,
$w\le3d$ and $2a\le z\le\lfloor(w+a)/2\rfloor$.
For $w=8,a=2$, check both $z=4$ and $z=5$.

All signed comparisons here have $a=2$. Write
$C'=C-(h,d,w,2,z)$, with primed populations for $C'$. Write $q_0$ for
an initial local order and $i>0$ for its slope. For each integer $g\ge0$,
set $q_g=(q_0-ig)_+$ and
\[
 K_g=R(q_g;\widehat C)-R(q_g-g;\widehat C'),
\]
where the hat omits only the $V$ cap. The exact enlarged local rank $R$
is the interval rank of [Taylor intervals](taylor-intervals.md), including
all constraints on its gain. Nonpositive orders have rank zero. Put
$K=\max_g K_g$ and $E=N-N'$. The sufficient inequality is
\[
 F(A,\delta)=E[(q_0-i)A+iD-i\delta]+N'\delta-D(J-J')-nK>0.       \tag{6}
\]
This is precisely the signed quotient determinant argument with contact
excess $A-D$. The source, the multiples and the local rank all use the
same interval cap; nothing drops terms from an old rank formula.
For the index-nine comparisons the interval cap is omitted on both sides,
implemented by a redundant $U=W$ with subtraction zero.

For fixed source caps and actual $d$, (6) is affine in $\delta$.
For fixed $g,d,\delta$, the individual margin using $K_g$ is affine in $h$
in the checked chamber $H-h_{\max}\ge\max(V,q_0+W)$. The margin using
$K=\max_g K_g$ is the minimum of these affine functions, hence concave.
Checking both height endpoints suffices. The verifier checks **every**
integer $g$ through $\lceil q_0/i\rceil$.
Every integer $d$ is tested separately. The site cutoff
$(q_0-i)A+iD-i\delta$ is also checked positive at the upper endpoint.

Each certificate row supplies its own $V$ and a closed integer interval
of valid $\delta$. Taking their union is legitimate: for each actual
factor and degree one chooses an applicable row and obtains a proper
section. This is not an interpolation between numerical samples. The
verifier proves positivity at both endpoints of every declared interval,
then checks that their integer union has no gap. The larger local spaces
at small scalar height and the different slopes are charged at their
actual auxiliary caps in Section 5.

The unions cover:

* index eight, both interval degrees, $3\le d\le18$, all heights
  $3\le h\le1350$, from $\max(4D+3,dD)$ through $19D$;
* index nine, $3\le d\le12$, all these heights, from
  $\max(8D,dD)$ through $13D$, without an interval restriction;
* index seven, $d\le20$, heights $457$–$469$, $470$–$499$ and
  $500$–$620$ separately, from $\max(4D+3,dD)$ through $24D$;
* index seven, $21\le d\le23$, heights $360$–$620$, from $dD$
  through $24D$.

Every source height and site cutoff is below $P_{\rm BLS}$, and
$7\cdot6063<k$ and $k+3<P_{\rm BLS}$. These are the characteristic
and embedding conditions of the inherited strict-factor chain.

The literal finite data are `SIGNED_BODIES`, `SIGNED_INTERVAL_CAP` and
`SIGNED_INTERVALS` in the verifier. These lists are the certificate;
optimization heuristics are not an assumption in its replay.

## 4. Uniform cuts and complete coverage

For every uniform row take $V=\lfloor(mA-1)/D\rfloor$ and verify
\[
 \Sigma=mAN-DJ-nR(m;C)>0.
\]
For each listed removal corner $(x,y,w,t,a,\eta)$ verify
\[
 \Sigma>\eta\sum_{j\ge1}N\left(H-jx,
 \min\left(V-jy,\left\lfloor
 {mA-1-jtD-(j-1)\eta\over D}\right\rfloor\right),
 W-jw,L_3-ja,U-2ja\right).                              \tag{7}
\]
Omitted $a,\eta$ mean $1,A-D$. This is the division argument in
[mca-sixteenth-interval.md](mca-sixteenth-interval.md): the true interval
shift is at least $2a$, so the displayed sum overcounts the lost dimension.
The reduced excess $\eta=4D/3$ is used only below $8D+3$ on single
assigned factors. Two assigned regular factors have total weighted
site degree at least $2(4D+3)>8D+2$, so no product is misclassified.

The first three successive product bounds are
\[
 G_0=(6063,238,88),\qquad G_1=(2200,85,22),\qquad G_2=(1350,42,10).
\]
The literal source caps and all corners are `UNIFORM` in the verifier.
The primary is $(m,W,H,L_3,U)=(75,88,6063,20,41)$; Early is
$(141,166,9200,39,79)$. Middle height uses
$(5000,5960,340000,1390,2822)$ and Middle degree/index uses
$(5000,5770,1750000,1460,2856)$. All remaining rows are checked by
(7), including the doubled multiplicity in the index-nine quadratic cut.
The height and degree/index removals may use different auxiliary spaces;
their sections are contained in their coordinatewise maximum for charging.
The primary retains the interval restriction from the first interpolation.

At index ten, use the quadratic-last-degree corner above $8D$, the
linear corner above $8D$, and the reduced-excess singleton corner below
that value. The reduced-excess cutoff is $8D+2$, so the join has no gap.
At index nine use the reduced-excess corner below $8D$, the cubic-last-degree
corner above $8D$, or the signed comparisons through $13D$ followed by the
quadratic corner. At index eight with last degree at least two use the
signed comparisons through $19D$, then its uniform corner.
Delete one missed factor and recompute. Each deletion lowers the index
by at least three. This stage is therefore used at most once.

A retained index-eight or index-nine factor linear in the last jet is
already a singleton. Other possible pairs after the deletion have indices
$(3,3)$ or $(3,4)$ and are paid separately. For singleton index nine,
the new uniform cutoff is $17D$, with a short auxiliary for $h\ge550$
from $16D$. This replaces the tight single uniform test at $16D$ and
leaves the smaller direct box $d=16,h\le549$.

The remaining singleton cuts and the signed index-seven intervals are
then applied. The coverage loop examines every integer shape
$3\le w\le10$, $1\le a\le\lfloor w/3\rfloor$,
$\lceil w/3\rceil\le d\le42$, $d\le h\le1350$.
For each shape it unions applicable weighted-degree intervals starting
at $\max(dD,4D+3)$ through $P_{\rm BLS}$, which exceeds the primary
weighted cutoff. A gap requires a direct price. Short singleton cuts are
excluded while a product can still require the preceding deletion.
The sole extended graph range is $w=7,a=2,d=20,430\le h\le456$;
other direct prices are the inherited linear or quadratic graph bounds.
Pairs receive the separate pair bound, never the irreducible graph count.

## 5. Partial summation with the same survivor in every round

For a base triple $l$ before adding two index units and section caps $u$,
let the nonnegative unit-price vector $v(l,u)$ satisfy
\[
 v(l,u)\cdot r={4k^3\over20}D_rD_uP_5(l+(0,0,2)).        \tag{8}
\]
Each actual removed irreducible factor uses its own derivative chain,
as proved in [quarter minor, Section 3](mca-quarter-minor.md#3-degree-accounting-by-individual-chains).
The proper auxiliary is not differentiated. Thus the first direction
in (8) is its actual grade triple, while the embedding need only contain
that individual factor and its chain. The three unit coefficients are
checked positive. All embeddings satisfy the required chamber,
$7l_1<k$ and $kl_1\ge n-A+1$; degenerate residual bounds are enlarged
only for the embedding, not for the available grade resources.

Here is the general accounting lemma used in this proof. Suppose rounds
$j=0,\ldots,r$ remove disjoint sets of factors with summed nonnegative
triples $x_j$. If a final factor with actual triple $s$ survives all rounds,
additivity gives the nested resource bounds
\[
 \sum_{j=i}^r x_j\le C_i:=G_i-s.
\]
Choose any valid nonnegative price vector $v_i$ for each round. Define,
coordinatewise, $M_i=\max(v_0,\ldots,v_i)$ and $M_{-1}=0$. Then
\[
 \boxed{\sum_i v_i\cdot x_i
 \le \sum_i(M_i-M_{i-1})\cdot C_i.}                    \tag{9}
\]
Indeed, first replace $v_i$ by $M_i$, then sum by parts and use the tail
inequalities. Every coefficient $M_i-M_{i-1}$ is nonnegative. Formula
(9) is sharp for independent coordinate resources with the componentwise
monotone capacities $C_0\ge C_1\ge\cdots\ge C_r\ge C_{r+1}=0$ used here.
Allocate each layer $C_i-C_{i+1}$ to a round attaining the corresponding prefix maximum.
The executable small-instance regression checks this equality exhaustively.
The proof uses only the upper inequality; it does not assume that all
three coordinate optima can be realized by polynomial factors.

Apply (9) to Early, Middle and, when possible, the single later removal,
using the residual grade bounds in (8). Retain the **actual**
$s=(h,d,w)$ in every round. For a raw residual bound $(H,V,W)$,
replace $V$ by $\min(V,H)$ and $W$ by $\min(W,3V)$: every factor has
$d\le h$ and $w\le3d$, and these inequalities persist under sums.
If the new index bound is below three, the tail is empty and all its
resources are zero. This step follows from the minimum index of a
regular third-order factor; it is not a continuous relaxation of an
integer nonempty tail. The exceptional and lower-order bill remains the
full original bill at $G_0+(0,0,2)$.

There are three restrictions on the preceding removal:

* If $w\ge8$, another regular factor would force index at least eleven,
  exceeding $G_2$; hence there is no preceding removal.
* If $w=7$, a preceding removal could only have entered at index ten,
  with last degree at least two. It uses the uniform index-ten cut.
* If $w=6$, a preceding product has index nine or ten. The enlarged
  index-eight signed spaces are unavailable in this branch.

For each possible preceding signed comparison retain its **entry
product bound** $(h_{\max},d,w)$ as well as its section caps. The third
tail resource is this entry bound minus $s$, rather than $G_2-s$.
The first two remain $G_0-s,G_1-s$. Comparisons with the same entry
bound may enlarge their section caps coordinatewise. Maximize the
resulting valid charge over the finitely many possible entries. For
example, an index-eight entry followed by an index-five survivor
leaves at most three units of index for its discarded factor, even
though $G_2$ alone would leave five. An entry of total degree thirteen
also leaves only $13-d$ units of jet degree. These restrictions pay
for the two enlarged signed spaces.

There is also an independent bound for the sole preceding removal:
pay its complete entry-product price and reserve $s$ only in the first
two rounds. Take the smaller of this and (9) within each entry case,
then the maximum over entry cases. The code keeps these alternatives
separate. It never combines a final index-seven factor with an earlier
index-eight signed cut that could not coexist with it.

For a final auxiliary cut rather than a direct graph price, sum the
first two rounds by (9) without a reservation and add the relevant
single-removal bound. A last index-seven signed section only follows
the uniform index-ten removal. A final uniform section is smaller and
can follow any preceding removal. A surviving pair has total index at
least six, so its preceding removal has index nine or ten. These cases
also include termination without a surviving direct factor.

## 6. Verification and scope

Run from the repository root, with Python 3.10 or newer:

```sh
python3 -B scripts/probes/probe_pp26_clips.py
```

The enlarged index-eight cut gives the largest total,
$154092013946179703373405765669907689694$, leaving exactly
$3173675778953055416388856993834791$ labels below $B$.
The cut itself costs $138382544009857212953436922149831966720$.
The other charges in this total are the first two removal rounds and
a conservative full allowance for a last uniform cut.

The largest direct survivor still has $(h,d,w,a)=(456,20,7,2)$ and
direct graph charge $146087047927280367093104016598355535704$.
The complete totals are checked in the executable output.

| Alternative | Total upper bound on labels |
|---|---:|
| One preceding removal and a final uniform cut | 154092013946179703373405765669907689694 |
| Final index-seven signed cut | 127847663191748550526502193680971559134 |
| Remaining pair | 67424840106871024681514686562523247838 |
| Largest direct survivor, with earlier charges | 153963152009326512756372681572446037615 |

There are 23 signed source bodies and 119 closed-interval certificates.
The coverage loop checks 801,151 integer shapes; 251,029 require a direct
price. The graph coefficient regression checks 324 height/residue/order
combinations. Independent alternative sums agree on all 373 source
populations/moments and 28,190 strip/graph populations. The larger
index-eight source is paid at height $23,000,000,000$, including its
full graph-cut cost. At actual degree thirteen, the
critical two intervals are
$[872415219,920887664]$ and $[920887664,1275068397]$;
they share their integer endpoint. Their respective caps are
\[
(q_0,W,L_3,H,i,U,V)=
(115222,102936,23550,20000000000,3664,46370,311646)
\]
and
\[
(346836,311208,70650,23000000000,10812,140160,941568).
\]
Both cover the full height range $3\le h\le1350$ at index eight and
actual interval degree four. The final refinement increases the local
order and jet caps while keeping the scalar height under the cut budget.
The checks include independent small monomial populations, first moments
and local ranks; four-grade graph lattice coefficients on every residue
class modulo six; every local order of every signed comparison; all
uniform division debits; closed integer interval coverage; all singleton
shapes and the pair case; and independent alternative counts of all
source and strip populations used.

The mathematical proof consists of Sections 1–5 together with the cited
written interpolation and rank/persistence results. The arithmetic replay
is exact computational evidence for its finite inequalities. The
three-round scalar forms of (9), including the retained survivor,
are kernel-checked in
[PrizeClips.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeClips.lean).
Their `#print axioms` output is exactly `propext`, `Classical.choice`,
`Quot.sound`. These declarations do not assert the geometric hypotheses
or the MCA theorem. No new Lean axiom, admission or unchecked numerical
primitive is introduced. The exact production first failure remains open; the existing smooth-domain upper bound
1,000,341,505 for $P_{\rm BLS}\le p<2^{256}$ is unchanged.

### Failed enlargements and the remaining limitation

A single shared jet-degree cap leaves the signed comparisons near the old
agreement count. Optimizing that cap separately still leaves a short uncovered
weighted-degree interval at index eight and degree thirteen. The two larger
spaces close that interval with exact endpoints, rather than an assumed
continuous interpolation of favorable samples.

Charging those larger spaces against all ten entry-index units fails: even
reserving the final factor's index can combine an index-eight source with a
larger product that never used it. Retaining the actual entry degree and index
in the third tail inequality removes that overcharge. An attempted increase
of the short height cutoff from 620 to 630 also leaves quadratic factors at
heights 621–629 outside the signed coverage; the final certificate keeps 620.

The agreement integer is a certified point of a finite family of auxiliary
spaces, not a proof of optimality of interpolation or of this framework.
Further numerical changes must recheck both the interval union and the
cost of the enlarged sections. The limiting direct quadratic and the
finite-dimensional signed comparisons remain separate constraints.
