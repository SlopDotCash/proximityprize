# Two independent Taylor equations at a regular MCA solution

For length $n=2^{30}$ over any prime field $p\ge P_{\rm BLS}$ and any
injective grid, the following bounds hold at tolerance $2^{-128}$.
They apply at every positive width by interleaving stability.

| Rate | Agreement $A$ | First failure at least | Gain over [the graph bound](mca-prolonged-jets.md) |
|---|---:|---:|---:|
| $1/2$ | 732,861,074 | **340,880,751** | 341,478 |
| $1/4$ | 489,163,161 | **584,578,664** | 778,363 |
| $1/8$ | 327,025,759 | **746,716,066** | 963,886 |
| $1/16$ | 219,658,490 | **854,083,335** | 937,556 |

This is a written proof with an [integer verifier](../../../scripts/probes/probe_mca_prolonged_jets.py).
Lean checks the [polynomial linearization lemmas](../../../ArkLib/Research/ProximityGap/Frontier/McaJetTangent.lean)
from the local divisibility hypotheses, including the simple-site count.
The extraction of those hypotheses, graph geometry and final counts
are written. This proves safety, with no claim about failure one step later.

## The idea

The previous argument cuts a three-dimensional space repeatedly by
requiring agreement at one more site. It pays $kn/A$ each time, allowing
for the fraction of witnesses lost. A polynomial message also satisfies
three universal equations. Its derivatives of orders $k,k+1,k+2$
vanish. These cost at most $k$ each on the graph and retain every witness.
The obstacle is that these equations might vanish on an entire component.

The interpolation step itself supplies an independence test. Linearize
the equation with respect to the message, with the scalar held fixed.
Any perturbation that vanishes at a given agreement site preserves the
contact order there. Commuting the linearized operator twice with
multiplication by the local parameter transfers **all** the contact
powers to the product of its leading coefficient and a putative
polynomial solution of the linearization. This product has too small a
degree. Consequently the first two Taylor equations have independent
differentials at each regular witness. If the third does vanish on a
remaining curve, the same calculation pins at least $k$ sites throughout
that curve. Interpolation then gives just one affine message pair.

This uses the uniform message weight of every jet, the support
factorization and the graph together. Giving each derivative credit
for its smaller degree would weaken the step that pins $k$ sites.
The argument below proves this particular combination directly. It
makes no general priority claim about the use of linearized differential
equations or commutators.

## 1. Selecting a factor with strict degree slack

Use the interpolation and graph of [the preceding note](mca-prolonged-jets.md),
over $K=\mathbb F_p(X)$, with its new numerical profiles given in the
verifier under TRANSVERSE. Take one bad polynomial $P$ per distinct
scalar $z$, with a chosen set $I$ of $A$ agreements on which there is
no joint explanation. Write $L_x(Z)=u_0(x)+Zu_1(x)$.

For a polynomial $g(X,Z,U_0,U_1,U_2)$ let $d(g)$ be its weighted degree
with weights $1,0,k-1,k-1,k-1$. Let $m_x(g)$ be its order in $T$ after
$$
 (X,U_0,U_1,U_2)=(x+T,L_x(Z)+TV-T^2B/2+T^3E,V,B).
$$
The substitution is injective after allowing $T^{-1}$. Both quantities
are additive on products by the integral domain property.

Factor the first interpolant $F_1$ over $\mathbb F_p[X,Z,U_0,U_1,U_2]$.
Its degree is strictly below $mA$ and it has order at least $m$ at each
site. Some irreducible factor $g$ has
$$
                 d(g)<\sum_{x\in I}m_x(g).
                 \tag{1}
$$
A factor depending only on $X$ cannot have this property. The factor
vanishes identically upon substituting $(z,P,P',P'')$ by the same
multiplicity argument as for $F_1$. All factors depending on the jets
remain irreducible over $K$ by primitivity. Pure scalar equations over
$K$ are counted separately.

Take the squarefree product of the factors of $F_1$ dividing **every**
interpolant over $K$. Group these by actual order as in the
[common-factor proof](sponsor-mca-interpolation-progress.md#4-paying-for-singularities).
All coordinate degree caps hold with the minimum bounds. If the selected
factor is outside this product, take the squarefree product $E_1$ of all
such outside factors, omitting $X$-content. It is coprime to some
$K$-linear combination of all the interpolants, by finite avoidance on
the space of combinations. The corresponding witnesses lie on their
intersection, of dimension at most two. The residual bound of the graph
proof applies to this intersection with $E_1$ as starting equation.
This allocation works even when the multiplicities of a common factor
differ across interpolants.

The only new count is for a selected order-two factor of the common
product at a witness regular for the entire order-two product $G$.
Here exactly one factor vanishes at the witness and the separant of
that factor is nonzero. Multiplication by the remaining factors just
scales its linearization by a nonzero element of $K$ at this witness.

## 2. The fixed-scalar linearization

Write $a,b,S$ for $g_{U_0},g_{U_1},g_{U_2}$ evaluated at the witness,
so $S\ne0$. Put
$$
             \mathcal L(Q)=aQ+bQ'+SQ''.
$$
For $x\in I$, let $t=X-x$ and $m_x=m_x(g)$. For every polynomial $U$,
$$
                       t^{m_x}\mid\mathcal L(tU).
                       \tag{2}
$$
Indeed $P+\epsilon tU$ continues to agree at $x$. The contact
substitution applies over the polynomial ring in $\epsilon$, by
expanding the perturbed polynomial backwards at $x$. Take its linear
coefficient in $\epsilon$. These identities also hold after extending
the constant field.

For any $Q$ one has
$$
   \mathcal L(t^2 Q)-2t\mathcal L(tQ)+t^2\mathcal L(Q)=2SQ.
$$
If $\mathcal L(Q)=0$, the left side is divisible by $t^{m_x}$.
A nonzero $Q$ of degree below $k$ would therefore satisfy
$$
 \sum_{x\in I}m_x \le \deg S+\deg Q
                \le d(g)-(k-1)+(k-1)=d(g),
$$
contradicting (1). Notice that the weight used when differentiating
in $U_2$ is exactly $k-1$.

We will also need the local version. The commutator with $Q=t$
shows $t^{m_x}\mid tS$. Call a site simple if $m_x>0$ and the order
of $S$ there is $m_x-1$. Since $\deg S\le d(g)-(k-1)$, at least $k$
sites are simple. Taking $Q=1$ gives
$$
                       2S\equiv t^2a\bmod t^{m_x}.
$$
Hence at each simple site $m_x\ge3$ and $a$ has order exactly $m_x-3$.

## 3. Rank of the first two equations

On the regular graph, $Z,U_0,U_1$ are local coordinates. Indeed $G=0$
has invertible partial derivative in $U_2$, and its first total derivative
has invertible partial derivative in the extra coordinate $R$. Write
$Y_j$ for the rational expression for the $j$th derivative of the
message on this graph, starting with $Y_0=U_0,Y_1=U_1$. These functions
come from the derivation of the graph proof. In particular
$Y_{j+1}$ is the total derivative of $Y_j$.

At an actual witness the two partial derivatives of $Y_j$ in the
initial values $U_0,U_1$ at fixed $Z$ form a row $r_j$ over $K$.
By differentiating the implicit equation and using the chain rule,
$$
  r_0=(1,0),\qquad
  r_{j+1}=r_j'+r_j M,\qquad
  M=\begin{pmatrix}0&1\\-a/S&-b/S\end{pmatrix}.
$$
The prime on $r_j$ differentiates the evaluated row as a rational
function of $X$. The first term differentiates the coefficients of the
variation and the second differentiates the two initial values. This
also follows by linearizing the first-order system
$(U_0,U_1)'=(U_1,U_2)$ along the witness. The scaling of the
linearization in section 1 cancels in the two ratios.

Suppose $r_k,r_{k+1}$ were dependent. If $r_k=0$ all later rows vanish.
Otherwise the span of $r_k$ is stable under $r\mapsto r'+rM$ by the
product rule. In either case choose $0\ne v\in K^2$ with $r_jv=0$
for all $j\ge k$. In an independent variable $Y$ form
$$
              Q(Y)=\sum_{j<k}(r_jv)(Y-X)^j/j! .
$$
Its initial value and derivative are $v$. It solves
$a(Y)Q+b(Y)Q'+S(Y)Q''=0$ over $K[Y]$. To see this, the row identity
$a r_0+b r_1+S r_2=0$ can be differentiated repeatedly by the row
operator. Its product rule gives exactly the vanishing of every
derivative at $Y=X$ of the displayed scalar equation after multiplying
the rows by $v$. The polynomial on the left has degree at most
$d(g)<mA<p$, so these vanishings give the identity. Section 2 over
extended constants rules out this nonzero $Q$. This proves rank two.

## 4. If the last equation vanishes along a curve

Use the graph embedding with degree bound $4D_g$ from the preceding
note. The equations $Y_j=0$ for $j=k,k+1,k+2$ have cleared degree at
most $k$ in that embedding, since the base degree is at most $j-3$
and the degree in $R$ at most $j-2$. Restrict to the open set of
nonzero separant and full rank in section 3. The first two equations
cut out smooth curves of total degree at most $4D_g k^2$ there. This
uses ordinary Bézout on the closures, discarding components outside
the open set at each step. The rank test ensures both cuts are proper
at the selected points.

On a curve where $Y_{k+2}$ is not identically zero, the third cut
counts at most $k$ times its degree. Consider a remaining irreducible
curve through a selected point. Work over $K$ before extending
scalars. The total derivation descends to its function field.
Indeed it preserves the first two equations modulo the ideal of
the curve since their derivatives are $Y_{k+1},Y_{k+2}$. Locally
these equations generate the ideal in the graph by the full-rank
Jacobian criterion. Equivalently, in the local ring at the generic
point the quotient by the two equations is a field, by smoothness
and dimension zero there. This argument does not require extending
$d/dX$ to an inseparable algebraic closure.

Now $Y_j=0$ for all $j\ge k$ on the curve. Set
$$
               P_*(Y)=\sum_{j<k}Y_j(Y-X)^j/j!.
$$
Then $g(Y,Z,P_*,P_*',P_*'')$ vanishes identically. In fact the
chosen factor $g$ vanishes in the function field, since the other
factors are nonzero at the selected point. Applying the derivation to
this identity gives all derivatives at $Y=X$ of the claim, with $Z$
held constant. Its degree is at most $d(g)<p$. To make the differentiation precise, let $\delta$ be the descended
derivation, with $\delta Y=0$. The Taylor sum telescopes to
$\delta P_*=Y_k(Y-X)^{k-1}/(k-1)!=0$. The coefficients of
$g(Y,Z,P_*,P_*',P_*'')$ are thus constant for $\delta$, so differentiating
its value at $Y=X$ gives exactly the next ordinary derivative there.
The Taylor polynomial specializes to the original message at the selected point.

For each of its simple sites $x$, consider the coefficient of
$(Y-x)^{m_x-3}$ in $g(Y,Z,P_*,P_*',P_*'')$, first treating all the
message coefficients as independent variables. It is divisible as
a polynomial by $P_*(x)-L_x(Z)$ since it vanishes after eliminating
the constant term by this linear equation. Moreover the other factor
is nonzero at the selected witness. Differentiation in the constant
term there gives exactly the nonzero coefficient of order $m_x-3$
in $a$, by section 2. Thus $P_*(x)=L_x(Z)$ everywhere on the curve.
There are at least $k$ such sites, so all the actual messages on
this component belong to a single affine message pair.

If the pair explains both rows jointly on $c$ sites, each bad scalar
uses at least $\max(1,A-c)$ other sites and these are disjoint
between scalars. This gives at most $n-A+1$ bad scalars. If $Z$
is constant the count is at most one. Otherwise the curve has degree
at least $H$ by the scalar hyperplane argument of the graph proof,
and $n-A+1\le Hk$ in the verifier. In either case the bound is at
most $k$ times the degree, as for a proper third cut.

## 5. Net result

Put $\theta=kn/A$ and keep the graph proof's notation for minimum and
maximum degrees. Replacing only the regular order-two term gives
$$
 4D_g k^3 + 4H+(v+4)D_-(2\theta)^2+
 H_1+(v+1)D_+(2\theta)^2 .
$$
Every other part of the count, including the singular points, uses the
earlier estimates. The verifier checks the fifteen positive surpluses
and each exact rational comparison to the BLS budget. The new proof
makes the leading term independent of the agreement fraction at a
fixed degree profile. It still leaves a gap to the known failing counts.

## 6. Examples at the degree boundary

The [polynomial control](../../../scripts/probes/probe_mca_jet_tangent.py)
checks 24 examples of the following type and the corresponding 24
examples with one degree less slack. The formulas give the proof.

Use all $n=A$ sites, let $V$ be their monic vanisher, and let $C$ be
a monic factor on $k$ of them, with $4\le k<n$. Define
$$
             \mathcal L(U)=V^3(U/C)''.
$$
Its coefficients on $U,U',U''$ are $(V/C)^3$ times
$2(C')^2-CC'', -2CC', C^2$ respectively. In particular the leading
coefficient has degree $3n-k$, and the message-weighted degree is
$3n-1$. Whenever $U$ vanishes at a site, $U/C$ is regular there.
Consequently the variation has at least three orders of contact.
The same is true in the independent contact substitution since at a
simple root $x$ of $C$ one can write $C=(X-x)D$ with $D(x)\ne0$.
The principal part of $(U/C)''$ comes only from differentiating
$U/(X-x)$, whose first two derivatives are regular under that
substitution. Equivalently substitute the jet into the displayed
three coefficients and reduce modulo $(X-x)^3$.

Take the received line $zX^k$ and the equation
$\mathcal L(U-zX^k)=0$. The scalar term has degree below $3n$
because applying two derivatives also lowers the degree by two.
The zero scalar is bad on the entire grid, as $X^k$ has no
representative below degree $k$. Yet the message family
$P_z=z(X^k-C)$ solves the equation for all $z$. Each nonzero $z$
in this family agrees on exactly the $k$ simple sites. In particular
the last Taylor equation need not cut the curve properly. The
fixed-scalar solutions $C,XC$ have independent initial value and
derivative since the Wronskian is $C^2$. Their coefficients at
orders $k,k+1$ form an invertible matrix at any center off the grid.

Now use a factor $C$ of degree $k-1$ in the same operator and keep
weight $k-1$. Contact is unchanged. The degree becomes exactly $3n$.
There is a nonzero solution $C$ of degree below $k$, and both its
order-$k$ and order-$(k+1)$ coefficients are zero. Thus neither the
strict inequality nor the separate curve case can simply be removed.
