# Taylor interpolation with a cut on the positive derivative factors

The coefficient of a jet monomial of total degree $t$ gets less room
in $X$ as $t$ grows. A monomial with $x$ factors from $Y_1,\ldots,Y_4$
contains $Y_0^{t-x}$, so after recentering the test its image already
vanishes to order $t-x$. At fixed $t$, large $x$ can be expensive.
This suggests discarding a corner where both $t$ and $x$ are large.
[Simultaneous rank](simultaneous-rank.md) bounds the savings by a sum
of lower bounds. Here we count what remains directly, then carry the
same support constraint through every division by a common factor.

## The support and its rank

Use the interpolation setup of [coupled incidence](coupled-incidence.md).
Write a monomial as $Y_0^{t-x}Y_1^iY_2^jY_3^aY_4^r$ with
$x=i+j+a+r$ and $h=i+2j+3a+4r$. Start with $t\le v$, $h\le W$,
$r\le c$. Impose any finite collection of cuts
$$
 \alpha t+\beta x\le C,\qquad
 \alpha\ge0,\quad\beta>0,\quad C\ge\alpha v
$$
with integer parameters. The last condition retains $x=0$ throughout.
Let $X_t$ be the minimum of $t$ and all the bounds
$\lfloor(C-\alpha t)/\beta\rfloor$.

At one site, first allow all coefficient powers through the truncation
order and translate both coordinates to zero. Translation of $Y_0$
only lowers $t$ at fixed $x,h,r$, so this is an invertible change of the
enlarged source. The translated map is graded by homogeneous jet degree.
In degree $t$ the source factors as $Y_0^{t-X_t}$ times the entire
homogeneous source of degree $X_t$ with caps $W,c$. This common factor
maps to $T^{t-X_t}U_0^{t-X_t}$. Taking $\rho(b,z,W,c)$ to be the
[unrestricted homogeneous Taylor rank](all-order-taylor.md#5-from-a-single-band-to-the-full-local-rank)
at multiplicity $b$ and degree $z$, zero for $b\le0$, we obtain
$$
 R=\sum_{t=0}^v \rho(m-t+X_t,X_t,W,c).
$$
This is exact for the enlarged source under the characteristic
hypotheses there. Thus $nR$ bounds the rank after imposing the actual
coefficient cutoffs at all $n$ sites.

For the [Brion count](brion-bands.md#two-polytopes) the band parameter
$M=(m-t+X_t)+y-X_t=m+y-t$ is unchanged. In each of the two polytopes
the bound on the uncompressed coordinate $x_1$ becomes $x_1\le X_t$.
In coordinates $(M,y,r,a,j,x_1)$ retain $x_1\le t$ and add the rows
$$
 (-\alpha,\alpha,0,0,0,\beta)\cdot(M,y,r,a,j,x_1)\le C-\alpha m.
$$
These rows precede the exclusions in the second polytope. When
$m-t+X_t\le0$ one must still use both signed contributions. In the
two-projection proof of the band formula the inputs in $\ker A$ have
nonnegative coefficient exponent, so no output survives a nonpositive
truncation. Thus $B|_{\ker A}=0$ and
$\operatorname{rank}(A|_{\ker B})=\operatorname{rank}A-\operatorname{rank}B$.
In particular the positive-band correction exactly cancels the signed
base there, even when the two terms are individually nonzero. This
uses only the projection identity, which is valid at every integral
threshold.

## The other counts

Write $F(z,H)$ for the number of partitions into at most $z$ parts of
sizes one through four, of weight strictly below $H$ with at most $c$
fours. Use zero for $z<0$ or $H\le0$. Set
$P(z,H)=\sum_{b=1}^{H-1}F(z,b)$. Before the cap on fours, the generating
function by weight is the Gaussian binomial
$$
 \prod_{j=1}^4 (1-u^{z+j})/(1-u^j)
$$
by conjugating partitions in the rectangle. Expanding its numerator
uses sixteen signed table lookups for either prefix. Removing $c+1$
fours subtracts the uncapped version at $(z-c-1,H-4(c+1))$. Put
$z_t=F(X_t,W+1)$ and $p_t=P(X_t,W+1)$. The jet count and moments are
$$
 Z=\sum_t z_t,\qquad P_{\rm deg}=\sum_t t z_t,\qquad
 U=\sum_t(Wz_t-p_t).
$$
Each partition of weight $h\le W$ contributes $W-h$ to $p_t$.
The signed base contribution to $R$ at $t<m+W$ is
$$
 P(X_t,\min(m+W-t,W)+1)+(m-t)_+ z_t-p_t+P(X_t,t-m+1).
$$
This is the same sum of the two prefixes in the ordinary Taylor count
with degree $X_t$ and multiplicity $m-t+X_t$. At $t\ge m+W$ it is
zero. Add the difference of the two polytope counts to the sum of
these base contributions.

## Quotients

For a fixed product $G$ of jet degree $d$, weight $w$ and last degree
$q$, write $\mu$ for the maximum of $\alpha t+\beta x$ on its
monomials. This degree is additive on nonzero products because the
highest graded pieces multiply in a domain. Also $\mu\ge\alpha d$.
At step $i$ one can therefore use the cut with bound $C-i\mu$ in both
sources of the [quotient comparison](simultaneous-rank.md#5-compatibility-with-interpolation-and-quotient-cancellation).
Division puts every relevant quotient in the next enlarged source.
The kernel comparison depends on the difference between two coefficient
widths on that same support. Each monomial contributes a nonnegative
amount. Consequently one can enlarge the support for this difference
to the cut
$$
 \alpha(t+id)+\beta x\le C.
$$

More explicitly, write $\Delta=\Delta_*(G)$ for the specialization
degree with each $Y_j$ of weight $D-j$, where $D=k-1$. Suppose
$\Delta+w\ge Dd+e$, $e\ge0$. This holds with $e=0$ by taking any
term of jet degree $d$. Use the ordinary or contact-branch upper bound
$\gamma\ge0$ on the additional order as in [shared contact](shared-contact.md).
At step $i$ the actual untruncated width is
$mA-i(\Delta+\gamma)-Dt+h$. Since $h\le W-iw$ and
$u\mapsto(u+\gamma)_+-u_+$ is nondecreasing, an upper bound on the
loss at step $i\ge1$ is the sum of
$$
 (u+\gamma)_+-u_+,\qquad u=mA+W-i(Dd+e+\gamma)-Dt
$$
over the enlarged support with caps $v-id,W-iw,c-iq$ and the new cut.
For fixed $e,\gamma$ this can only decrease if $d,w,q$ increase.
The ordinary test takes $e=0$, $\gamma=A-D+4$. The initial surplus
uses $mAZ-DP_{\rm deg}+U-nR$. The degree bounds used to charge the
resulting equation may still use the original caps $v,W$.

For a single cut, the uncut prefix in $t$ ends at
$\lfloor(C-i\alpha d)/(\alpha+\beta)\rfloor$. In the remaining range,
going down by $\beta$ raises the bound on $x$ by $\alpha$. Each term
of the expanded numerator above then moves by a constant step
$j\alpha$ with $0\le j\le4$. One table of progression sums per positive
step suffices. Constant terms are multiplied by the length. This also
handles $\alpha=0$. Compute the full-width prefix with this count and
take successive differences for every partially charged degree. This
last step allows $\gamma\ge D$.

## Reproduction

Run `python3 -B scripts/probes/fourth_order_lists/clipped_rank.py`.
The [counter](../../../scripts/probes/fourth_order_lists/clipped_rank.py)
checks 55 ranks and moments against direct enumeration and elimination
modulo 65537, including intersecting and redundant cuts. It checks
120 quotient losses and their prefixes against individual monomials.
The [half and quarter rates](clipped-terminal.md) use a single
additional cut on each support. The rank and quotient derivations here
are written arguments.

## A nonnegative formula for the same rank

Fix $t$, put $X=X_t$, and apply the
[all-order construction](all-order-taylor.md#2-computing-the-compressed-set)
at degree $X$. Let $E_M$ be the compressed exponent set from the band
of weights between $M$ and $W$. Write $q(e)=\sum j e_j$ and
$J(e)=\max\{M:e\in E_M\}$ for $e\in E_0$. Compressing a fibre to
an initial interval preserves inclusion. Hence these sets are nested.
It also preserves cardinality, so the tail-sum coordinates of the
original partitions give
$$
 \#\{J\ge M\}=\#E_M=\#\{q\ge M\}.
$$
In particular $\sum J=\sum q$. For the block $y=M+t-m$, the signed
projection count is the difference of the numbers of weights below
$M$ and below $y$, plus the correction $\#\{J\ge M,q<y\}$. By
substituting the tail identity the block rank becomes
$$
 \#\{J<M,\ q\ge y\}.
$$
For $M\le0$ this is zero. For $M>W$ use $E_M=\varnothing$.
At each $e$, the contributing integers are precisely
$J(e)<M\le m+q(e)-t$. Thus the homogeneous rank is
$$
 \boxed{\displaystyle\sum_{e\in E_0}(m+q(e)-t-J(e))_+.}
$$
The threshold $t+J(e)-q(e)$ is at least $t-X$. Indeed the recurrence
for membership in $E_M$ accepts $M=q(e)-|e|$ with every auxiliary
cost zero, since $W-M\ge |e|$ and $M=A_1$. At order one use $M=0$.
This proves vanishing term by term when $m+X\le t$. As a small
check at order four, $m=1,t=2,X=1,W=2,c=0$ gives base $-1$ and
correction $+1$ at $M=1,y=2$.

[TaylorBandSum.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorBandSum.lean)
proves the projection identity from equal tail counts, the sum over
all blocks and the empty case from the threshold bound. Obtaining
the pivots from Taylor substitution remains a written proof.
