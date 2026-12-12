# Which quotient degrees can survive a change in the set of observations?

Continue with the BLS grid and budget in
[the sampling theorem](mca-sampling-capacity.md). Each chosen
$f_i$ must witness badness on its own full agreement set $S_i$.
Assume
$$
        |S_i|\ge132m,\qquad M>B,\qquad
        \left|\bigcap_i S_i\right|\le m .                          \tag{1}
$$
Here $n=256m=2^{30}$ and $k=128m$. The new hypothesis concerns only
the number of **common agreements**. It does not bound the degree of a
common divisor, which can have arbitrary roots outside the grid.

**Theorem.** Under (1) the index $d$ of the intrinsic message-ratio
field is a power of two at most $2m$. Let $g$ be the order of the
group of grid-preserving rotations and inversions fixing that field
pointwise. Then $d/g\le2$. In fact $g=d$ unless
$2^{14}\le d\le m/2$.

Thus the ratio field is cyclic or dihedral in the sense of the sampling
theorem, or is obtained by composing one of those quotients with a
degree-two map. In particular, if $d>m/2$, the only possible degrees
are **$m$ and $2m$**, and there is no degree-two ambiguity.
The [weighted derivative argument](mca-weighted-jets.md) below this
range removes the degree-two ambiguity there as well, so together
the two arguments give $g=d$ throughout (1).

The proof is written mathematics with an
[arithmetic check](../../../scripts/probes/probe_mca_conditioning.py)
and a [BLS involution check](../../../scripts/probes/probe_mca_response_involutions.py).
The branching inequalities are separated from the interpolation and
geometry in [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaConditioning.lean).
The result leaves $d=1$ open, as well as families with many common
agreements. Neither the sampling result nor this refinement chooses
a good subfamily of an arbitrary population.

## Why conditioning helps

If a cell carries a quarter of a full fiber, its value costs a full
interpolation condition to specify. On the other hand, a message that
misses the cell has lost just a quarter fiber from the space of available
observations. These effects enter the interpolation inequality with
different signs. On fixing the outcome, **both outcomes improve the
inequality**, by different squares. The analytic problem is to compare
those two gains with the two possible losses of population.

Use (1) of the sampling theorem,
$$
       f_i=F+t_iV+H Q^{r_*} q_i(P/Q),\qquad\deg q_i\le r_*.
$$
Write $h=|\bigcap_i S_i|$. On a common agreement the two anchors
determine $F,V$ there, so all residuals vanish. Conversely a grid zero
of $H$ either agrees identically with $u+tv$ or supplies at most one
exceptional label. Thus $h\le\deg_{\rm hom} H$ and
$$
 r_*\le r_0=\left\lceil\frac{k-h}{d}\right\rceil-1.
$$
Discard those exceptional labels and the accidental response collisions
of the sampling proof, fewer than $2^{60}$ in total. Delete every grid
zero of $H$ and form the response classes of the remaining sites, with
weights $w_j$ equal to their sizes divided by $d$. The class coordinates
are $Y_j$ and an affine function of $t$. No two hits at different
classes can have the same $Y_j$. Write
$$
 D=d/m,\quad s=256/D,\quad C=s/2,\quad
 A_0=(132m-h)/d,\qquad S_0=\sum_j w_j .
$$
Each label has hit weight at least $A_0$. We have
$$
 0<w_j\le1,\qquad A_0\ge \max(131/D,r_0+C/32),\qquad
 S_0-A_0\le31C/32.                                                   \tag{2}
$$

Condition on some outcomes, with $a$ hits of total weight $T$.
The remaining parameters are
$$
 r=r_0-a,\qquad A=A_0-T,\qquad S=\sum_{\text{undecided}}w_j.
$$
Then $S-A\le31C/32$ and $A\ge r+C/32$. Each forced hit allows the
substitution $q_i(Y)=u_0+t_i v_0+(Y-y)\widetilde q_i(Y)$.
All other responses at different coordinates remain affine in $t$.
Those with the same coordinate can never be hit. We may keep them
as undecided cells in the accounting and omit them during interpolation.
After $r_*+1$ hits the affine line bound applies. Before that point,
the current outer polynomials have degree at most $r_*-a\le r$.

## How to count a population with good interpolation scores

For weights $0\le z_j\le1$ on the current cells, define the score
$$
       2\sum_{j\ {\rm hit}} z_j-\sum_j z_j^2.
$$
Dropping cells which cannot be hit only increases it. We need two
versions of the same estimate. In this table $J_0$ bounds $\sum z_j^2$
and $Z_0$ bounds $\sum z_j$. A score of at least $r+\delta$ is required
for every label in the population being counted.

| Use | $Z_0$ | $J_0$ | $\delta$ | $\eta$ | $J_{\max}$ |
|---|---:|---:|---:|---:|---:|
| After conditioning | 410 | 328 | 1.1 | .34 | 340 |
| Small degrees, $s\ge512$ | $s$ | $.524s$ | $(135/256-.524)s$ | $.001s$ | $.55s$ |

Set $L=2048$ and $D_t=2^{20}$. In both cases the population is bounded
by $8\mathcal B(r)$, where
$$
       \mathcal B(r)=2^{29}L+(64(2r+1)+2)D_t L+D_t.                 \tag{3}
$$

### Rounding and interpolation

Independently round $Lz_j$ to an adjacent integer $s_j$, preserving
its expectation. Put $J=\sum(s_j^2+s_j)/L^2$. The expectation of $J$
exceeds $\sum z_j^2$ by at most $2Z_0/L$ since
$\operatorname{Var}(s_j)\le Lz_j$. For any fixed label, the variance
of $2\sum_{\rm hit}s_j/L-J$ and the variance of $J$ are at most
$V_0=4Z_0/L$. Indeed changing a rounded integer by one changes either
summand by at most $2/L$. Set
$$
 b=\delta-2Z_0/L-\eta,\qquad e=J_{\max}-J_0-2Z_0/L .
$$
Both are positive. By the one-sided variance inequality for the score
and Chebyshev for $J$, the probability of a rounded score at least
$r+\eta$ and $J\le J_{\max}$ is at least
$$
                  b^2/(b^2+V_0)-V_0/e^2>1/8.
$$
In the second row the bound increases with $s$, so test $s=512$.
By averaging, one choice of the integers works for at least an eighth
of the labels simultaneously.

Take $W=\lceil L(r+J+\eta)/2\rceil$. Seek a polynomial in $Y,Z,t$
with monomials
$$
              Y^i Z^j t^a,\qquad j<L,\quad i+rj<W,\quad j+a\le D_t.
$$
At a response $(Y_j,u_j+tv_j)$ impose multiplicity $s_j$ in the first
two coordinates identically in $t$. Expansion in the two differences
costs at most $(D_t+1)\binom{s_j+1}2$ constraints. On the other hand
there are at least
$$
 \sum_{j=0}^{L-1}(D_t+1-j)(W-rj)
 \ \ge\ L(D_t+1-(L-1)/2)(W-r(L-1)/2)
$$
monomials by positive correlation of decreasing sequences. Negative
terms in the sum are harmless lower bounds. There is a strict surplus
since $\eta(2(D_t+1)-(L-1))>(L-1)J_{\max}$. A nonzero interpolant
$B(Y,Z,t)$ therefore exists. For every retained label,
$B(Y,q_i(Y),t_i)$ has degree below $W$ and at least $W$ roots counted
with multiplicity, so vanishes identically. Here $q_i$ denotes the
current shortened polynomial.

### Counting polynomial sections

Factor $B$ over $K(Y)$ in the variables $t,Z$. A factor in $t$ alone
costs at most its degree. For any irreducible factor $P$ of bidegree
$(a,l)$ with $l>0$, the separant $P_Z$ is nonzero. Its intersection
with $P$ costs at most $2al$ points by Bézout on
$\mathbf P^1\times\mathbf P^1$. Each remaining section is determined
by its point $(t_i,q_i(Y))$ over $K(Y)$. Define
$$
 \mathcal D=\partial_Y-(P_Y/P_Z)\partial_Z,\qquad
 Q_y=\sum_{j=0}^r\frac{(y-Y)^j}{j!}\mathcal D^j Z .
$$
At a polynomial section, implicit differentiation and finite Taylor
expansion give $Q_y=q_i(y)$. All factorials are invertible. Using
the original multiplier and reversing the shortening substitutions
gives a test for each physical agreement by an affine expression in
$t,Q_y$. The formula also works where the original multiplier or a
shortening factor vanishes, since no division by either is needed.

The denominator of $\mathcal D^j Z$ for $j\ge1$ can be taken to be
$P_Z^{2j-1}$ with numerator bidegree at most $(2j-1)(a,l)$, by
differentiating the quotient. After clearing denominators the test
has bidegree at most $(2r+1)(a,l)$ when $a>0$. A test not vanishing
identically on $P$ therefore costs at most $2(2r+1)al$ sections.
If fewer than $k$ tests vanish identically, the nonidentity
incidence multiplier is at most 32 as in the sampling proof. Otherwise
every section in the factor agrees on $k$ fixed sites and the affine
line bound applies. When $a=0$ any section gives a fixed root in
$K(Y)$, hence again an affine message line. Summing over factors
uses $\sum a\le D_t$, $\sum l\le L$ and $\sum al\le D_t L$.
This proves (3), including the discarded vertical factors.


## The first consequence at small degrees

For $D\le1/2$ take $z_j=w_j$ before conditioning. If
$E=\sum w_j^2\le .524s$, then the score exceeds $r_0$ by at least
$(135/256-.524)s$. Indeed
$2A_0-r_0\ge(136m-h)/d$. The second row of the interpolation estimate
then gives fewer than $2^{72}$ labels, including the exceptions.

Write $q=g/d$. The [collision proof](mca-sampling-capacity.md#the-collision-bound)
with an arbitrary admissible rectangle of side $j$ gives
$$
 \frac{E}{s}\le q+(1-q)\left(\frac2{j+2}+
              (j^2+2j-1)\frac{D(1-q)}{256}\right).                 \tag{4}
$$
Three applications give a bound below .524.

| Restriction | Maximum $D$ | Side $j$ |
|---|---:|---:|
| $q\le1/4$ | $1/2$ | 7 |
| $q=1/3$ | $3/8$ | 8 |
| $q=1/2$ | $1/512$ | 52 |

The deck order $g$ is dyadic, so $d=3g\le m/2$ implies $d\le3m/8$.
The third row covers $d\le8192$. The descended coordinate degrees
are at least $n/d$, and $2jnd<p$ in each case. This proves the
small-degree claim, including the lower limit $16384$ for $g=d/2$.

## The middle interval

Let $1/2<D<8/5$ and suppose $g<d$. Use $z_j=4w_j/5$. The deficit
$$
 P=r-\tfrac85 A+\tfrac{16}{25}\sum_{\rm undecided}w_j^2
$$
is an upper bound on $r$ minus any current label's score. We always
have $r\le255$, $\sum z_j<410$ and $\sum z_j^2<328$.

### The initial bound

Except at the three entries in the next table, $P<7$ initially.
Indeed put $u=g/m$. From (2) and (4) with $j=5$,
$$
 D^2(P-7)\le
 (3/5-7)D^2-\tfrac{413}{5}D+
 \tfrac{16}{25}\left(256u+\tfrac{512}{7}(D-u)+34(D-u)^2\right).
$$
The right side is convex in each variable separately. Check the corners
for $0\le u\le1/8$, $1/2\le D\le8/5$ and for $u=1/4$,
$1\le D\le8/5$. Divisibility leaves exactly the three exceptions.

For these let $U$ bound $\sum_j(2w_j-1)_+$. If an independent
component occurs, the [specialization argument](mca-fiber-compression.md#how-much-of-the-grid-can-lie-in-nearly-full-fibers)
gives the same bound on this sum as on the expression
$$
 \frac{512}{D(j+2)}+(j^2+2j-1)\frac{D-u}{D}
$$
by applying the rectangle to a single independent component of degree
at most $d-g$. Splitting fibers and deleting sites cannot increase
the positive-part sum. If all components are dependent, each fiber
on the grid has size at most $g\le d/2$, so this sum is zero.

| $D$ | $u$ | Source of $U$ | $U$ | $r_0$ |
|---:|---:|---|---:|---|
| $3/4$ | $1/4$ | $j=6$ | $350/3$ | 169 or 170 |
| $3/2$ | $1/2$ | $j=5$ | $500/7$ | 84 or 85 |
| $1$ | $1/2$ | involutions below | 34 | 126 or 127 |

Use $E\le (g/d)s+(1-g/d)U$ with the displayed bounds.
For the first two rows this is (4) with exactly the specified
rectangle. In the last row use $w^2\le(w+(2w-1)_+)/2$.
Substituting $A_0\ge\max(131/D,r_0+C/32)$ now gives
$P<12.13$ in all three rows.

### A deterministic decision rule

Use $(c,\alpha)=(.05,8)$ in the ordinary cases and $(.16,5.5)$
in the three exceptional cases. Pick any undecided cell of weight
$w\ge c$. On a miss the deficit decreases by $b_0=(4w/5)^2$.
On a hit it decreases by $b_1=(1-4w/5)^2$. Keep the other cells
undecided, including those we know will be impossible to hit.
Throughout the permitted range,
$$
                    2^{-\alpha b_0}+2^{-\alpha b_1}\le1.             \tag{5}
$$
For a check, set $x=4w/5$ and use the symmetry about $1/2$. On the
left half the derivative is nonpositive if
$\log((1-x)/x)\le \alpha\log(2)(1-2x)$.
The ratio of the logarithm to $1-2x$ increases as $x$ decreases,
by the power series for $\operatorname{arctanh}$. It thus suffices
to test this inequality and (5) at $4c/5$.

At least one outcome keeps a fraction $2^{-\alpha b_i}$ or greater
of the labels. Follow it until the affine line bound applies,
$P\le-1.1$, or all undecided cells have weight below $c$.
In the last case the quadratic term is at most $.64cS$.
For an ordinary case, (2) gives
$$
 P\le(-.6+.64c)r+(.64c-.05)C\le-1.44 .
$$
In an exceptional case, $2T\le a+U$ from the forced hits, so
$$
 A\ge r+C/32+\max(0,(r_0-r-U)/2).
$$
Consequently
$$
 P\le-.4976r+.0524C-.7488\max(0,r_0-r-U)
   \le .0524C-.4976(r_0-U)<-1.1
$$
by the last table. Thus the first interpolation estimate or the
affine line bound applies in every terminal case.

The last decision can overshoot by at most $(1-4c/5)^2$.
The loss in bits is at most
$$
 \alpha\max(0,P_{\rm initial}+1.1+(1-4c/5)^2)<77.
$$
Hence the total population is at most
$2^{60}+2^{77}\cdot8\mathcal B(255)<B$. This contradiction proves
$g=d$ in the middle interval. The sampling theorem handles $D\ge8/5$.

## Why the quadratic exception is different

In the $d=m$, $g=m/2$ case the map is a degree-two function of the
cyclic or dihedral quotient by the grid deck group. A separable
degree-two rational map identifies pairs under a single Möbius
involution. After scaling, its input grid is $\mu_{512}$ or one of
$$
       \{\zeta^i+\zeta^{o-i}:i\in\mathbb Z/1024\},\qquad o=0,1
$$
for a primitive $1024$th root $\zeta$. These two choices cover all
reflection parameters, by rescaling the input by a grid element.
Negation lifts to a rotation of the original grid. On the cyclic
quotient $y\mapsto c/y$ with $c\in\mu_{512}$ also lifts. All these
possibilities would enlarge the deck group, so exclude them.

Each remaining transposition can contribute at most one to the
positive-part sum. An unpaired orbit has weight at most $1/2$ and
contributes nothing. Here is the finite check that at most 34
transpositions are possible. A nonnegation involution can exchange
at most one antipodal pair, since two such pairs would give agreement
with negation at four points. Drop those pairs from consideration.

Fix an exchanged pair $a,b$. Conjugation by
$\rho(x)=(x-a)/(x-b)$ makes the involution $z\mapsto\lambda/z$.
Thus every other exchanged pair $x,y$ has the same
$\rho(x)\rho(y)$. The checker only tests equality after projecting
onto the subgroup of order $2^{32}$. This relaxation can create
spurious collisions. Every true collision survives. The character
log is taken after raising to $(p-1)/2^{32}$, in the generator
$7^{(p-1)/2^{32}}$. The identity
$$
 (\zeta^i+\zeta^{o-i})-(\zeta^j+\zeta^{o-j})
       =\zeta^i(1-\zeta^{j-i})(1-\zeta^{o-i-j})
$$
reduces the table to chord logarithms. All additions of logarithms
are modulo $2^{32}$.

On each trace grid partition the unordered nonantipodal pairs by their
lexicographic position modulo 11. Test each possible first pair in a
part against all later pairs in the same part disjoint from it.
No projected value occurs more than twice among these later pairs.
Thus the first pair and at most two others can occur in each part,
giving at most $1+3\cdot11=34$. On the cyclic grid, rotate one
endpoint of an anchor to 1. Exclude other pairs with $xy=ab$,
since these force the liftable reciprocal map. The projected
multiplicity is at most three, giving at most five transpositions.
The number of tested products is 65,936,368 on the cyclic grid and
774,049,963 and 767,990,793 on the two trace grids. The argument only
uses these upper bounds on multiplicity. It needs no claim that all
character collisions lift to equal products in the field.

The dyadic conclusion now follows from $g\mid d$ and $d/g\le2$.
This is a restriction on the field of ratios. It supplies no lower
bound on its index. In particular a proof using this theorem to
recover the known construction would still need to exclude genuinely
birational populations, as well as control the remaining group cases.
