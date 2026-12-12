# Simultaneous graph degree at quarter rate

For $n=2^{30}$ and $k=2^{28}$ take any injective grid over a prime
field of order $p\ge P_{\rm BLS}$ as in [coupled incidence](coupled-incidence.md).
At every positive interleaving width, at most $\lfloor p/2^{128}\rfloor$
codewords have at least **474,549,309** joint agreements with any
received word. This covers **599,192,515** errors and puts the first
failure at **599,192,516 or higher**, a gain of 151 over the stronger
[isolated-trajectory profile](isolated-quarter.md). This is a
computer-assisted written proof. On multiplicative cosets with
$p<2^{256}$ as well, the [cubic construction](new-quotient.md) gives
$$
                599192516\le e_{\rm first}\le794820609 .
$$
The exact first failure and an end-to-end Lean proof remain open.

The change is concentrated at one quadratic product. We retain several
degree limits simultaneously when counting the four Taylor sections.
The leading coefficient of one difference depends on the residue
class of its index, so the calculation uses every residue class.

## Interpolation

Use the [primary interpolation](isolated-quarter.md#primary-interpolation),
scalar packing, five supports, primary multiplicity $\ell=33$ and
power parameter $b=51$ of the preceding proof. Put
$$
 A=474549309,\quad D=k-1,\quad B=kn/A,\quad\gamma=A-D+4 .
$$
For monomials in the Hasse jet coordinates $Y_0,\ldots,Y_4$ let $t$
be total degree, $x$ degree in positive slots $Y_1,\ldots,Y_4$ and
$h$ weight with slot weights $0,\ldots,4$. For a product $G$ write
$(d,w,q,\mu)$ for its maxima of $t,h,\deg_{Y_4},t+4x$. The primary
cutoff $L=2310A-32(A-D)$ satisfies
$$
 L=1089613260462,\qquad L-4058D=302184072,\qquad
 L(Z_4-1)-DP_4-nR_4=11501681788008405208499.
$$
Here $Z_4,P_4,R_4$ are the primary jet count, total-degree moment
and unrestricted local rank. The characteristic bounds are unchanged
since $L$ decreases. The initial squarefree product has degree caps
$(122,68)$ in total and weight.

Use the [deletion rules](isolated-quarter.md#interpolation-and-deletion-rules)
and all ordinary terminal caps there. At $(d,w,q)=(18,11,2)$ raise
the threshold for the isolated auxiliary to $\mu_0=37$. For
$\mu\ge37$ run the graded quotient chain on this support with
allowance $\gamma$. Keep $\mu\le36$ as an extra terminal case.
After the ordinary deletions apply the [kernel split](isolated-quarter.md#separating-the-two-classes-of-solutions)
to the surviving product. The initial singular charge includes all
intersections of factors, so a remaining trajectory solves a unique
factor regularly. A nonzero linearized kernel gives allowance four
through every subsequent deletion, since removing unsolved factors
preserves that kernel. A zero kernel gives four transverse Taylor
sections by [saturated contact](saturated-contact.md). Their combined
cost is at most $T(k+4)^4$ for graph degree bound $T$.

### A correction for negative coefficient widths

For an auxiliary with local order $m$ and weight cap $W$, the signed
initial surplus uses width $mA-Dt+h$ while the true width is its
positive part. Write $Z_t$ for the number of allowed jet monomials
of total degree exactly $t$. Since $h\le W$ we may add
$$
             \mathcal R(A)=\sum_{Dt>mA+W}(Dt-mA-W)Z_t
$$
to the signed surplus. Compute $Z_t$ by subtracting two successive
[clipped prefixes](clipped-rank.md#quotients). This only changes the
initial dimension bound. The quotient losses already take positive
parts. We use the correction only on the isolated support
$(m,W,v,c,C)=(200000,194200,353600,32000,966000)$.

As a control, at $A=474549490$ and $\mu_0=32$ the signed margin
$-52900852423254950075411747079$ increases by
$365563950965825524398493646130$ and becomes positive.
At the present $A$ and $\mu_0=37$ the addition is
$368538083827027384877251246130$. The verifier recomputes the
following minima for all 22 tests.

| Phase | Tests | Minimum margin |
|---|---:|---:|
| Early ordinary | 2 | 6391060367388238454 |
| Middle | 2 | 7926244382188710648731 |
| Late | 16 | 42020497254168876784805967 |
| Isolated quadratic | 1 | 97697380922432476931516389645 |
| Deficient trajectories | 1 | 72915810093780265224 |

## Several gradings on the same graph

Only $(18,11,2)$ needs a different graph bound. For $\mu\le31$ the
[fifth-power calculation](isolated-quarter.md#converting-the-grading-to-ordinary-degree)
gives $T\le391744/15$. For larger $\mu$ we work directly on the
original coordinates. Choose a list of positive integers $b_j$ and
use the gradings $t+(b_j-1)x$ together with weight $h$. Write
$\lambda_j$ for the actual degrees of $G$ in these gradings.
The degree vectors used below are
$$
 e=((\lambda_j-1)_j,8),\qquad
 g=((\lambda_j)_j,11),\qquad
 \sigma=((\lambda_j-b_j)_j,7).
$$
For $32\le\mu\le35$ take $(b_j)=(1,5)$ and
$(\lambda_j)=(18,\mu)$. For $\mu=36$ take $(b_j)=(1,3,5)$ and
$(\lambda_j)=(18,\nu,36)$ with $\nu=\deg_{t+2x}G$. We have
$22\le\nu\le26$. Indeed, a monomial attaining $t+4x=36$ has
$x\le7$ since $t\ge x$. On any term with $x\le4$ we have
$t+2x\le18+8$, and with $x\ge5$ we have $t+2x\le36-10$.

Write $z=Y_4$, $S=G_z$, $C_2=G_{zz}$,
$\mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i}$
and $R_*=\mathcal P G$. On the [regular graph](separant-caps.md#1-the-regular-graph)
adjoin $u$ of degree vector $e$ with $Su+C_2R_*=0$.
Use the caps $le$ at level $l$. The vector $g$ is the actual
degree of the hypersurface equation, whereas $\sigma$ is an
upper bound for $S$. In grading $b_j$, $\mathcal P$ raises degree
by at most $b_j-1$, and $C_2,R_*$ have degrees at most
$\lambda_j-2b_j,\lambda_j+b_j-1$, respectively. Their weights
are at most three and twelve. Thus $C_2R_*$ fits $e+\sigma$.

The operator $\mathcal A=S\mathcal P-R_*\partial_z$ increases
degrees on the five original variables by at most $e$. On the
graph generator it satisfies
$$
 \mathcal A u=-(\mathcal P C_2)R_*-C_2\mathcal P R_*
              -u(R_*)_z-u(\mathcal P S+u).
$$
Each term fits $2e$, so the same increment holds simultaneously
on graph polynomials. For $N_i=S^ic_{4+i}$ the recurrence
$$
 N_0=z,\qquad (5+i)N_{i+1}=\mathcal A N_i-i(\mathcal P S+u)N_i
$$
therefore gives caps $((b_j)_j,4)+ie$. The four numerators starting
at $c_k$ fit level $k+4$. On $S\ne0$ the graph is isomorphic to
the original regular chart, and the cleared equations retain their
independent gradients at the target points.

For a cap vector $a$, let $M(a)$ count allowed monomials on the
five original coordinates, zero if any cap is negative. Put
$H(a)=M(a)-M(a-g)$. Additivity of each degree gives exactly this
dimension on the hypersurface. Multiplication by $S$ is injective
modulo $G$ since the product is squarefree, each factor involves
$z$ and the characteristic exceeds the degrees. In the level-$l$
space, multiply $Su+C_2R_*$ by $u^{l-i-1}$ times the space of
caps $ie-\sigma$ on the hypersurface, for $0\le i<l$. The lower
term fits, and independence of leading coefficients in each power
of $u$ gives the [graph estimate](separant-caps.md#2-degree-of-the-graph)
$$
 H_{\rm graph}(l)\le H(le)+
          \sum_{i=0}^{l-1}\big(H(ie)-H(ie-\sigma)\big).        \tag{1}
$$
The [filtered section argument](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
applies to these simultaneous integral caps. We bound $T$ by
$4!$ times the leading coefficient on the right of (1).

## Exact extraction of the graph degree

For caps $a=((a_j)_j,W)$ and fixed positive-slot degree $x$, the
number of choices for the exponent of $Y_0$ is
$(1+\min_j(a_j-b_jx))_+$. The positive slots of degree $x$
have weight at most $W$ in
$$
 P(x,W)=\sum_{J\subseteq\{1,2,3\}}(-1)^{|J|}
       F\left(W-(1+|J|)x-\sum_{j\in J}j\right)
$$
ways, where $F(y)$ is the coefficient of $z^y$ in
$$
             \frac1{(1-z)^2(1-z^2)(1-z^3)}
$$
and is zero for negative $y$. Indeed after subtracting one unit
of weight from each positive slot, the partition rectangle has
height three and width $x$. Its Gaussian-binomial numerator is
$\prod_{j=1}^3(1-z^{x+j})$ and the weight slack contributes one
additional factor $(1-z)^{-1}$. Thus
$$
               M(a)=\sum_{x\ge0}(1+\min_j(a_j-b_jx))_+P(x,W).
$$

For increasing $b_j$ the successive width changes occur at
$\lfloor(a_{j+1}-a_j)/(b_{j+1}-b_j)\rfloor+1$ when these
breakpoints are ordered. Start at zero and truncate at the exclusive
end $1+\min_j\lfloor a_j/b_j\rfloor$. The verifier proves the
necessary ordering on the progressions below. On any interval with
active line $a_j-b_jx$, sum each term for $J$ using a difference
of two tails. Write $b=1+|J|$, $c=\sum_{j'\in J}j'$, and let
$F_{b,m}(y)$ be the coefficients after multiplying the generating
function of $F$ by $(1-z^b)^{-m}$, again zero at negative arguments.
The tail from $x=l$ before applying the sign is
$$
 (1+a_j-b_jl)F_{b,1}(W-c-bl)-b_j F_{b,2}(W-c-bl-b).
$$
This follows by summing the constant and linear terms in $x-l$.
The second tail cancels all contributions beyond the active interval.

### Why six samples on each progression suffice

The poles of the two tail series are roots of unity of orders
dividing twelve, with multiplicities at most five and six
respectively. Partial fractions give exact polynomials of degrees
at most four and five on each residue class of nonnegative
arguments modulo twelve. The first tail coefficient is multiplied
by an affine factor. Hence each ambient count has degree at most
five along any progression on which the endpoints move affinely
and the tail arguments retain their signs and residues.

The verifier uses step $s=240$ throughout. For every initial index
$i=240,\ldots,479$ and each $\epsilon,\delta\in\{0,1\}$ it checks
the following conditions for $a=ie-\epsilon\sigma-\delta g$
and increment $se$.

* The last line attains the earliest exclusive end both initially
  and in the increments. The increments of the caps are divisible
  by their corresponding slopes.
* The breakpoints are ordered initially and have integral,
  nonnegative, nondecreasing increments at most the end increment.
  A breakpoint initially beyond the end moves by the end increment.
  Thus all clipped endpoints move by fixed amounts forever.
* Every tail argument has increment divisible by twelve. A positive
  increment starts at a nonnegative argument, and a negative one
  starts at a negative argument. A zero increment needs no sign test.

These checks cover every sufficiently large index. On each progression
evaluate $H(ie)$ and $H(ie)-H(ie-\sigma)$ at six consecutive steps.
Constant fourth differences in the first sequence rule out a
degree-five term. Constant third differences in the second rule out
both degrees four and five. This is exact by the polynomial degree
bound. Dividing the differences by $s^4$ and $s^3$ gives the respective
normalized coefficients $X_i,Y_i$, including the factorials.

The $X_i$ all coincide. The $Y_i$ can vary, as the verifier checks
at $\mu=32$. Each residue class contributes $l^4/(4s)+O(l^3)$ to
the sum of index cubes below $l$. Therefore (1) gives
$$
                       T\le X_{240}+\frac1s\sum_{i=240}^{479}Y_i .
$$
The computation also compares the tail calculation with direct
summation over $x$ for each choice of degrees and shifts at the first
two starting indices.

| $\mu$ | Grading by $t,t+4x,h$ | $\nu$ at $\mu=36$ | Grading by $t,t+2x,t+4x,h$ |
|---:|---:|---:|---:|
| 32 | $372400781/15000$ | 22 | $132323/6$ |
| 33 | $2470755751/96000$ | 23 | $1148831/48$ |
| 34 | $33101213/1250$ | 24 | $51029/2$ |
| 35 | $2599509137/96000$ | 25 | $213285/8$ |
| 36 | $220405/8$ | 26 | $54665/2$ |

The last row of the second column is a control. Use the fourth
column for all products with $\mu=36$. Taking the maximum over
those five values, the first four rows of the second column and
the fifth-power bound for $\mu\le31$ gives **$T\le54665/2$**.

## Conditional charges

Use the [previous total charge](isolated-quarter.md#total-charge)
with $r$ the weight of the initial product, $(d,w,q)$ the degree
triple at the rank split, and $T$ the graph multiplier, zero for
the empty product. All graph bounds outside $(18,11,2)$ stay the
same. Three refinements apply.

1. If $r=w$, the initial and terminal products coincide. Each deletion
   would consume at least four units of weight. Omit every deletion
   charge before the split but keep $B^3J_*(43,14;884,488)$ for
   the deficient class, using the [cylinder bound](separant-caps.md#4-charging-deletions-on-a-cylinder).
2. For $(d,w,q,r)=(18,11,2,11)$ the initial singular estimate can
   use the actual product pair. Its separant has caps $(17,7)$.
   Use the [conditional singular bound](conditional-eighth.md#singular-points-on-the-exceptional-product)
   with
   $$
    \Phi_4(17,7;(18,11),(17,7))\sum_{i=0}^3(2B)^i.
   $$
   Here $17\ge7\ge1$ and $36\cdot17\ge25\cdot7$ permit the
   nonnegative-coefficient comparison. This charge still covers
   all initial intersections.
3. At that same cell divide away the full exceptional common powers
   off the initial product as before. The residual degree caps are
   $(v',W')=(4058-33d,2264-33r)=(3464,1901)$. Use the
   [codimension-two estimate](codimension-two-jets.md#counting-the-sections)
   directly with [pinned incidence](pinned-incidence.md#how-to-apply-the-lemma).
   In the notation of that estimate take $J=10v'+51W'$,
   $U=2J/33$, $V=\lfloor2v'/33\rfloor$ and $P_j=(n/A)^j$.
   The cofactor inequality holds since $33^3\le54(33-3)^2$,
   and the slot weight increment $51$ exceeds the base weight ten.
   Thus the pinned formula bounds the outside population with these
   residual caps. The comparison with $C_{\rm off}(v',W')/2$ is an
   additional numerical check.

The verifier enumerates 457 terminal triples, including the empty
case, and every $w\le r\le68$ except $0<r-w<4$. The 26,339 joint
cases have the following maxima by last degree.

| $(d,w,q,r)$ | Ceiling of the complete charge |
|---|---:|
| $(0,0,0,0)$ | 30336552497729870232889650030632646634 |
| $(12,14,1,14)$ | 134985092876006697091391057537787205890 |
| $(18,11,2,11)$ | 153905676512556189378199024966377974145 |
| $(9,12,3,12)$ | 127361824486482180448436890774040869952 |

At the maximizing cell the outside, singular, deficient-deletion
and four-section charges have respective ceilings

| Contribution | Ceiling |
|---|---:|
| Outside | 11980595206054376698987669531473258532 |
| Singular | 18280697959667351258113400144228 |
| Deficient deletions | 6600680901456839772189208043371386 |
| Four Taylor sections | 141918462344902396172087908113461200000 |

Rounding only after summing the exact fractions leaves
$189511109402467050623129560523550340$ below the minimum budget
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/joint_quarter.py)
from the repository root with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/joint_quarter.py
~~~

It regenerates ranks, moments, quotient margins, graph degrees and
charge maxima. At $A-1$ the isolated margin including the width
correction is $-31607333211569376956041773686$. This only records
the limit of that sufficient test.
