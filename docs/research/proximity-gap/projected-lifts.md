# Successive lifts of the diagonal tensors

This answers [#4779](https://github.com/SlopDotCash/proximityprize/issues/4779).
The projected bound and stopping rule hold. For the dyadic product family at
message dimension two the conjectured formula holds at every depth. Independent
shortenings preserve a rank loss if the **later** tensors stay in the original
spaces. Imposing the same cuts on later tensors can give a false bound.

At the BLS half-rate predecessor the whole graded sum, using the existing
written intrinsic-degree bounds, gives the following necessary condition on
smooth grids for an over-budget list at combined affine dimension 134:
**the message dimension lies between 61 and 73**. This last deduction needs
no assumption that the numerical losses in the product examples persist.
The interior cases and larger sums remain open.

These are written arguments. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ProjectedLifts.lean)
proves the finite rank statements for an obstruction, a restriction and a
filtration. The [exact probe](../../../scripts/probes/probe_projected_lifts.py)
replays the matrices and budget arithmetic.

## The filtration, including arbitrary marks

On an injective grid of size $n$ take distinct polynomials $f_i$ of degree
below $k$ with at least $A\ge k$ agreements with $y$. Mark any $A$ hits for
each, and let $L_i$ be monic of degree $e=n-A$ with roots the complement.
Translate by a message, including in $y$. Let $U,V$ be the spans of the new
messages and unchanged locators, or any enclosing subspaces within these
degree bounds. Write $m=\dim V$. Use the invariant tensors
$C_a=(U^{\otimes a})^{\mathfrak S_a}\otimes V$ with orbit coordinates.
The maps $\delta_a$ evaluate one message slot and the locator at the same
grid site, with $\delta_0=0$. The maps $H_a$ evaluate the locator there
and multiply by $y$ at that site. Put $W_a=\ker\delta_a$.

Write $P_a^b$ for the possible first terms of sequences $T_a,\ldots,T_{a+b}$
with $T_a\in W_a$ and $\delta_{j+1}T_{j+1}=H_jT_j$.
Let $A_a$ be the coefficient vectors killing the tensors in degrees below
$a$. For $c\in A_a$ put
$$
 T_j(c)=\sum_i c_i f_i^{\otimes j}\otimes L_i .
$$
The recurrence holds in all degrees since $f_i L_i=yL_i$ on the grid.
This uses only the chosen marks. The map $A_a\to P_a^b$ has kernel $A_{a+1}$.

Every tensor in $W_a$ vanishes identically on each polynomial diagonal,
since the diagonal degree is at most $k-1+e<n$. For $a\ge m$ fix the first
$m$ slots at independent indeterminates. Evaluation of $V$ there is
injective, since the determinant of independent polynomials evaluated at
independent variables is nonzero by coefficient expansion. Thus $W_a=0$.
The filtration eventually vanishes since polynomials in the message
coordinates separate a finite set of distinct points, and a functional can
read the common leading coefficient of the locators. Hence $A_m=0$ and
$$
                  M\le\sum_{a=0}^{m-1}\dim P_a^{b_a}
$$
for **any** nonnegative depths. One can use a different nonzero locator
normalization for each label by rescaling the coefficients. Positive finite
width works by packing coordinates against distinct powers of an indeterminate
over the rational function field. Equality of packed symbols is coefficientwise,
and the locator span is unchanged. This need not preserve the original
dimension of the message space.

For $b=1$ the loss is the rank of $W_a\to\operatorname{coker}\delta_{a+1}$
induced by $H_a$. For general $b$ replace the next map by the stacked tail
map with first row $\delta_{a+1}$ and successive rows
$\delta_{j+1}T_{j+1}-H_jT_j$, and inject $H_a$ into its first output block.
The obstruction is linear in the centre for one step. In particular the
zero-loss centres are the kernel of
$$
 y\longmapsto\bigoplus_{a<m}
   \big(W_a\xrightarrow{H_a(y)}\operatorname{coker}\delta_{a+1}\big).
$$
This kernel contains $U$ by inserting the same message into the new slot
and summing over all positions. Precisely, a diagonal-zero symmetric
tensor extends by the sum over choices of the original slots, multiplying
the remaining slots by that message. Only choices leaving the evaluated
slot new survive on the diagonal. This works at every depth without any
factorial division. The same expansion with all lower tensors translates
a whole sequence by a message and has inverse translation by its negative.

## Stopping and local lengths

Let $L_t$ denote the space of sequences in degrees $0,\ldots,t$.
Filtering by initial zero terms gives
$\dim L_t=\sum_{a=0}^t\dim P_a^{t-a}$. Thus it bounds $M$ for $t\ge m-1$.
Truncation from $L_{t+1}$ is injective there since the kernel is $W_{t+1}$.
If dimensions agree at **$t\ge m$**, each sequence has a unique next
term. Extend, then contract one message slot with a basis functional and
drop degree by one. This gives an endomorphism of $L_t$ by symmetry and
the recurrence. Two such endomorphisms commute through degree $t-1$ since
both orders use the same extension through $t+1$. They therefore commute
everywhere by injectivity of $L_t\to L_{t-1}$. Iterating the shifts and
taking degree zero defines symmetric tensors in every degree. They agree
with the given terms, and the recurrence follows by applying the
degree-one equation to the shifted sequences. This proves exact stopping.
Zero $W_m$ does not force a lifted $T_m$ to vanish.

For a second explanation use coordinates $t$ on $U$, and form the module
over $F[t]$ with generators $V^*$ and relations
$(f_t(x)-y(x))\lambda_x$ as in [the locator presentation](locator-label-degree.md).
Its vector-space dual consists exactly of the infinite sequences, by
pairing each monomial with the corresponding orbit coordinate. The same
leading reduction $W_m=0$ proves finite dimension. Localize at a maximal
ideal. Missed evaluations vanish there. The remaining dual space is
$V_f^*$, where $V_f$ consists of members of $V$ vanishing at every miss.
If nonzero, a locator has at most $e$ zeros, so there are $h\ge A$ hits.
Interpolation at $k$ of them recovers the message over $F$, and its
coordinates in $U$ likewise descend by linear independence.

Translate now by this solution $f$. The surviving presentation has only
homogeneous linear relations $g_t(x)\lambda_x$ at hits, with $g_t\in U$.
Cancel the fixed product on the $n-h$ misses from the locator space,
leaving $V'_f$ of degree at most $h-A$. The evaluation at each hit changes
by a nonzero scalar. Thus the exact local length is
$$
       \sum_{a=0}^{\dim V'_f-1}\dim W_a(U,V'_f)
$$
on that hit grid. Indeed the graded dual gives these kernels term by
term, and positive-degree variables act nilpotently by the degree cutoff,
so localization at the origin changes nothing. The original finite
module is the direct sum of these local parts by the Chinese remainder
theorem applied to its Artinian coefficient ring modulo the annihilator.
For $h=A$ with the complementary locator present the length is one.
For full message and locator spaces it is $\binom{k+h-A}k$ by the
[diagonal factor count](locator-label-degree.md#exact-finite-presentation-and-a-stopping-rule).
For a smaller locator span even an excess hit need not increase the length.
If every solution has exactly $A$ hits and its locator is present,
stabilization therefore counts all solutions in $U$, including any beyond
the originally selected list.

## All depths for the product family at dimension two

Take the $n$th roots of unity, $n\ge8$ dyadic with distinct roots in the
field, $k=2$, $A=3$, $e=n-3$, $y(T)=T^2-T^{-1}$. Start with
$U=\langle1,X\rangle$ and
$V=\langle1+T^e,T,\ldots,T^{e-1}\rangle$. Every product-one triple
$S$ supplies
$$
 f_S(X)=X^2-(1+\prod_{x\in S}(X-x))/X.
$$
The numerator vanishes at zero. These linear messages agree exactly on
their triples, and conversely clearing the denominator forces such a
triple. The complementary locators have constant and top coefficients one.
Simultaneous scaling of a triple acts on its product by a cube, and cubing
permutes the group, giving $\binom n3/n$ messages.

For every depth $b$, $\dim P_0^b=e$. For $1\le a<e$ we claim
$$
             \dim P_a^b=(e-1-a-\min(2b,2a-1))_+ .
$$
Write $D(X,T)=X-T$, $R(X,T)=XT-T^{-1}$. Their diagonal values are zero
and $y(T)$. Denote by $[D^iR^j]$ the sum over all choices of $i$ distinct
slots for $D$ among $i+j$, using $R$ elsewhere. Restricting one slot to
the diagonal gives $y[D^iR^{j-1}]$ for $j>0$, and zero otherwise.

The initial tensor is $[D^a]G_0(T)$ by diagonal divisibility and
multilinearity. Its constant and top coefficients in $T$ occupy different
message monomials, so both must vanish. Thus $G_0$ has support in
$[1,e-a-1]$. We prove inductively that through lift $j<a$ the terms have
the form
$$
 T_{a+j}=\sum_{q=0}^j [D^{a+q}R^{j-q}]G_q(T),\qquad
 \operatorname{supp}G_q\subseteq[j-q+1,e-a-j-1].
$$
The interval at each stage applies to the parameters then present.

For the next step, writing $j$ for the **new** depth, take the previous
parameters with one more $R$ in each bracket. The old bounds
$[j-q,e-a-j]$ ensure no negative exponent and degree at most $e$.
The previous tensor had exponents strictly between zero and $e$, so its
product with $y$ has exponents from zero through $e+1<n$. Thus any other
lift differs by a polynomial tensor vanishing on the diagonals (not merely
on the grid), namely $[D^{a+j}]G_j$ with support in $[0,e-a-j]$.
Here and throughout an inverted interval means zero.

The coefficient of $T^0$ from summand $q$ is the coefficient of
$T^{j-q}$ in $G_q$ times $(-1)^{j-q}$ and the sum of squarefree
message monomials of weight $a+q$. The coefficient of $T^e$ uses
$T^{e-a-j}$ in $G_q$, sign $(-1)^{a+q}$, and weight $j-q$.
For $j<a$ all these weights are distinct, so the tied endpoints must
vanish separately. This proves the induction, including sufficiency by
taking all later parameters zero. At $j=a$ exactly the two weights for
$q=0$ coincide. The signs agree, giving the single equality between the
endpoint coefficients of $G_0$ in $[a,e-2a]$. Since $3\nmid e$, this
interval cannot be a singleton, and the surviving dimension is $(e-3a)_+$.

Finally
$\sum_{a\ge0}(e-3a)_+=(n-1)(n-2)/6$
by summing the progression in the two nonzero residue classes modulo
three. This equals the actual population. Depths can only decrease
each summand, and degree zero is at most $e$. The filtration lower
bound therefore forces equality in every term at all greater depths
and also in degree zero at every depth. In particular the actual
locator span is all of $V$ by the degree-zero image. The messages have
affine dimension two since a pencil of distinct messages would have
at most $e+1$ labels by shared-label separation, less than the population.

## Independent shortenings

Keep the ambient projected space $P_a^b$. For independent generic point
cuts to $U_i,V_j$ use
$$
      E_a(i,j)=W_a(U_i,V_j)\cap P_a^b
$$
at a common depth $b$. If the ambient obstruction has rank $\rho$,
the inherited loss is at least
$\max(0,\rho-\dim W_a(U,V)+\dim W_a(U_i,V_j))$ by restriction of a
linear map. More usefully, the entire recurrence survives:
$$
 \dim E_a(i,j)\le\dim E_a(i-1,j)+\dim E_{a-1}(i,j-1)\qquad(a>0).
$$
Evaluate one message slot at a fresh generic point. By symmetry the
kernel imposes the point on every message slot. The image imposes that
point as a locator zero by diagonal vanishing. Evaluating the same slot
in **each** term of an ambient continuation preserves all the recurrence
equations by symmetry. This proves inclusion in the second child even
though the continuation need not lie in the shortened spaces. At
$a=1$ the first image term is simply in $P_0^b$.

There is a concrete failure of imposing shortened tails already for
$n=8,k=4$ on the product family over 97. Cut messages by $f(0)=0$,
keeping $V$. The leading dimensions are $(3,3,1)$, compared to
$(3,5,3)$ before cutting. The ambient depth-one loss in degree one
is one, so at least two leading dimensions survive in the cut by
intersection. Requiring the next tensor to use only the cut space
instead gives **zero**. The probe checks both matrices. This failure
also holds for a generic cut over the algebraic closure. Indeed the
unshortened locator space has dimension three and the products at
the cut are divisible by the cut factor, leaving degree at most five
after division. Thus the shortened $W_1$ has dimension at least three.
The zero projected dimension in degree one persists generically:
the full two-block nullity at the displayed cut is one, and the tail
alone has dimension at least one at every cut. To see the last claim,
after dividing out the common linear factors in the two message slots
one has the fixed space of degree at most two in each, and the same
locator space. Hence the tail kernel is unchanged. The full nullity
can only decrease generically by the minor test.

## A whole-sum test at combined dimension 134

Set $n=2^{30}$, $D=2^{29}-1$, $A=549453955$, $e=n-A$, $g=A-D$,
$B=154095187621958656428822154526901524485$. Suppose an over-budget
list on a smooth BLS half-rate grid has, for some marking, message
and monic locator affine dimensions $r,s$ with $r+s=134$. Pack any
positive width first. A drop in dimension contradicts the
[ceiling through 133](combined-133-ceiling.md). Put $m=s+1=135-r$.

Here we use **written inputs** from [field rigidity](pp26-fieldrigidity.md),
[the degree counts](shift-growth-budget.md) and
[short pencil growth](short-pencil-growth.md). In this regime
$55\le r,s\le79$ and the two base-point-free series on the common
parameter have intrinsic degrees at least $r-1+7$ and $s+13$.
The BLS prime exceeds $100n^2$ as required. We only need the ambient
leading ranks as upper bounds on the projected spaces. In particular
we never treat the loss on a fully shortened tail as an inherited one.

We test $55\le r\le61$ and $73\le r\le79$. For every such split,
$C=\lfloor A/g\rfloor=43\le r$, $l=\lfloor(m-1)/2\rfloor$,
$e<lA$, $e<2lg$ and
$$
                      \binom{136}r < B(r+1-C).
$$
The [general fibre inequality](pp26-fiberrank.md#a-general-quantitative-statement)
therefore excludes every nonconstant rational pencil growing $V$
by at most two. Its numerator is $\binom{r+m+1}r$, hence 136 in this
calculation. This step uses the general inequality, not the table for
combined dimension 133.

Write $R(i,j)=\dim U_i V_j$. The [generic-root argument](secant-rank.md#two-pencil-estimates)
gives $R(2,j)\ge j+\min(j,8)$ and $R(i,2)\ge i+\min(i,14)$.
After the respective $r-2$ and $m-2$ cuts, at least eight and fourteen
residual roots remain on a generic section. These numbers are below
the respective hyperplane independence limits $r-1,m-1$. The cuts
on the other space are independent. The argument applies to the
normalized series since substitution in the common parameter and
multiplying by fixed factors preserve all product ranks.

For clarity, the [rank-one descent](pp26-curvature.md#3-rank-one-descent-and-the-sharp-concavity-profiles)
applies here as follows. Integer concavity of successive increments
in either index and strict rank growth give $R(3,3)\ge8$ and
$R(3,4)\ge10$ by the pencil bounds. If $R(3,3)=8$, the unique
syzygy direction for a fixed $U_3$ and generic $V_3$ is independent
of every locator cut. Indeed removing one cut gives at most two
syzygies, and evaluating at that independent point has kernel of
dimension one and positive rank. It has rank one, so all minors vanish
as rational functions. Hence the direction already existed before
the cut. Intersecting the coefficient fields omitting each cut yields
a common primitive polynomial vector. Its scalar multiples in $V^3$
have dimension $m-2$, losing one at each of the $m-3$ cuts and ending
with dimension one. Two independent coordinates give a rational
pencil growing $V$ by at most two, excluded above. Thus $R(3,3)=9$.

The [secant profile](pp26-secantgain.md#3-a-rank-formula-and-its-path-count)
now gives, for $i,j\ge3$,
$$
 R(i,j)\ge i+j+\min(i+j-3,i+4,12).
$$
Indeed after subtracting $i+j$ the integers increase by at least one
until reaching the final value in a row or column. The value at
$(r,3)$ is at least 12 and at $(3,3)$ it is three. The endpoints at
$(2,m)$ and $(r,m)$ are at least six and twelve. Propagate first along
columns 3 and $m$, then along each row. This derivation uses no
upper restriction on the pencil increments.

Take $w(0,i,j)=j$ and $w(a,i,j)=0$ for $a>0$ with $i=1$ or $a\ge j$.
For degree one subtract the displayed rank floors from $ij$.
At $i=2$ use $w(a,2,j)=(j-7-a)_+$ for all $a>0$: contracting one
slot of the pencil is injective, and the image in the locator slot
lies in a space of dimension at most $(j-8)_+$ by the degree-one
bound. Contract the remaining $a-1$ slots at fresh independent points.
Each contraction is still injective since a one-dimensional message
space has zero diagonal kernel in positive degree. The final locator
must also vanish at all $a-1$ points, giving the stated bound. In all
other cells take $w(a,i-1,j)+w(a-1,i,j-1)$.

The exact sum $\sum_{a<m} w(a,r,m)$ has maximum
**142993518122329018319054729389638646656** among $r=55,\ldots,60$
and $74,\ldots,79$, strictly below $B$. At 61 and 73 it is respectively
172941987679300806030091886943140277741 and
167388141545173493648428728972896597817, above $B$.
Thus **$61\le r\le73$** is necessary. This bound uses the graded
recurrence and existing structural results. It does not establish a
positive uniform lift loss at the remaining splits.

## Reproduction

~~~sh
python3 -B scripts/probes/probe_projected_lifts.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ProjectedLifts.lean
~~~

The short run with the flag --quick omits the larger sparse matrices.
The full run uses Fourier coefficients modulo $X^n-1$ and sparse elimination.
Independently, the eight-site tests construct the list by enumerating
product-one supports, interpolating, translating and reducing the actual
message and locator bases. Dense elimination uses grid values. Each
projected dimension subtracts the nullity with the first term forced to
zero. At 97, 65537, P1, P2 and BLS the eight-site dimensions are
$(5,3,2,1,0)\to(5,2,0,0,0)$ at $k=2$ and $(3,5,3)\to(3,4,0)$
at $k=4$, unchanged at depth two. The checks include basis shears
and a two-row packing preserving the chosen symbols. On
[thirteen septics](thirteen-septics.md), padding mask 3596 by bit
zero, degree two only drops from 68 to 64 over 97 and 65537.
The four-site all-zero example has length three for a single message
with one excess hit.

| $(n,k)$ at 65537 | Sum at successive depths starting with zero | First tested whole-sequence equality with the list |
|---|---|---|
| 8,2 | 11, 7, 7 | 7 at 4 |
| 8,4 | 11, 7, 7 | 7 at 3 |
| 16,2 | 79, 59, 45, 37, 35, 35 | 35 at 12 |
| 16,4 | 781, 512, 390 | 328 at 10 falls to 273 at 11 |
| 32,2 | 407, 355, 309, 269, 235, 207, 185, 169, 159, 155 | 155 at 28 |

The probe checks a plateau at $t=m$ in each example, independently
of equality with the list. No plateau at a single projected degree
is used as a stopping criterion.
