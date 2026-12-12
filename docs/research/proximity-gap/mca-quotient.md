# Interpolate modulo the factors that still carry MCA witnesses

Fix $n=2^{30}$, a prime $p$ at least the BLS scalar prime, an injective
grid of length $n$ over $\mathbb F_p$ and a positive interleaving width.
At tolerance $2^{-128}$ the first failing integer error count satisfies
the following lower bounds.

| Rate | Agreements $A$ | First failure at least | Gain over [component descent](mca-component-descent.md) |
|---|---:|---:|---:|
| 1/2 | 731,866,522 | **341,875,303** | 965,363 |
| 1/4 | 488,192,247 | **585,549,578** | 947,628 |
| 1/8 | 326,336,848 | **747,404,977** | 675,352 |
| 1/16 | 219,208,651 | **854,533,174** | 433,961 |

This is a written proof with an [integer verifier](../../../scripts/probes/probe_mca_quotient.py).
Lean checks the [linear algebra of the quotient](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotient.lean)
and [numerical inequalities](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotientBudget.lean).
The concrete polynomial spaces, the calculation of the input moments,
the geometric bounds and the application to the MCA event remain outside
Lean. The matching first failures are open.

## Why a larger second polynomial helps

One interpolation forces every bad witness to solve a differential
equation. An irreducible factor of this equation can carry so many
solutions that counting them dominates the answer. A larger second
interpolation gives more freedom, but an ordinary interpolation might
produce another multiple of exactly that factor.

We can use the freedom more precisely. On a factor we intend to keep,
its multiples vanish already. Ask for contact with the received word
only modulo those multiples. Local dimensions then cancel between
successive divisions. In the resulting test a product with large
degrees is easier to remove, because there is less room for multiples
of that product. Once we have an equation that cuts a factor properly,
the resulting solutions cost a two-dimensional count. Only the small
remaining product needs a three-dimensional count.

This builds on [quotient cancellation for list decoding](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
and the [fixed-scalar tangent argument](mca-fixed-scalar-tangents.md).
The extra variable here is the challenge $Z$. We keep it in both
interpolation spaces and charge its powers jointly with the jet degree.
That creates a four-dimensional counting problem with unknown degrees.
The useful observation is that a single volume controls both sides.
The Brunn–Minkowski inequality relates the volume of the product's
allowed exponents to the space for its multiples. Two fixed polytopes
then control every division, even when the product has a different
shape from either interpolant. This is the step that lets us use a
large auxiliary polynomial without paying for its entire degree on
the three-dimensional part. I found no such combination in the earlier
MCA arguments in this repository. The individual interpolation and
volume techniques have precedents.

## 1. Spaces and the first equation

It suffices to treat two scalar received rows by
[interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).
Write $r$ for the rate denominator, $k=n/r$, $D=k-1$, $\gamma=A-D$,
$K=\mathbb F_p(X)$ and $L_x(Z)=u_0(x)+Zu_1(x)$.
For each bad label $z$ choose one polynomial $P$ of degree at most $D$
and an agreement set of size at least $A$ with no joint explanation.
Use any $A$ of those agreements in the degree estimates. The original
witness set remains available when excluding joint explanations.

For nonnegative exponents $(c,b_0,b_1,b_2)$ put $t=b_0+b_1+b_2$,
$I=b_1+2b_2$. Write $Q(h,v,w,a)$ for the closed real polytope
$$
             c+t\le h,\quad t\le v,\quad I\le w,\quad b_2\le a.
$$
A profile $(m,w,a,v,h)$ uses monomials
$X^j Z^c U_0^{b_0}U_1^{b_1}U_2^{b_2}$ with these caps and
$j+Dt<mA$. Write $\Delta$ for degree with weights $(1,0,D,D,D)$
on $(X,Z,U_0,U_1,U_2)$. All five degrees are additive on products.

At each grid point $x$ use the contact substitution
$$
    X=x+T,\quad U_0=L_x(Z)+TV-T^2B/2+T^3E,\quad U_1=V,\quad U_2=B.
$$
The order in $T$ of the result is denoted by $\nu_x$. The substitution
is injective after allowing $T^{-1}$, so the order is finite for every
nonzero polynomial and additive on products. At an agreement the
substitution specializes to the actual jet by backward Taylor expansion.
In particular order at least $m$ gives that many zeros with multiplicity.

For each $t$ let $C_t$ be the number of jet monomials and $R_t$ the sum
of the [shift-block rank bounds](mca-prolonged-jets.md#1-interpolation-with-one-more-exponent-constraint)
with $X$-degree unrestricted. Put
$$
 (C,J,R)=\sum_{t=0}^v(h+1-t)(C_t,tC_t,R_t),\qquad
 \Sigma=mAC-DJ-nR .
$$
Here $Dv<mA$ for both profiles. The dimension of the global space is
$mAC-DJ$. At one site the local image modulo $T^m$ with no global
$X$-cutoff has dimension at most $R$. Indeed translation in $U_0$
by $L_x(Z)$ preserves all four caps and the shift-block count allows
all nonnegative $X$-exponents. The local image is finite dimensional
because the expansion at $x$ only needs powers of $X-x$ below $m$.

Use subscripts zero for the primary profile $(m_0,w_0,a_0,v_0,h_0)$.
Since $\Sigma_0>0$, there is a nonzero primary polynomial with contact
at least $m_0$ at every site. Factor in $\mathbb F_p[X,Z,U_0,U_1,U_2]$.
For each witness with chosen $A$-set $I_P$ select one irreducible
factor $f$ with
$$
               \Delta(f)<\sum_{x\in I_P}\nu_x(f).
\tag{1}
$$
Additivity proves existence, even with repeated factors. The selected
factor vanishes identically on the witness. It cannot be a polynomial
in $X$ alone. By primitivity the remaining factors stay irreducible
over $K$. As in [strict-factor selection](mca-fixed-scalar-tangents.md#1-selecting-a-factor-with-strict-degree-slack),
pure scalar factors cost at most $h_0$ labels. Group the distinct
jet-dependent factors by their highest active jet, forming squarefree
products $G_0,G_1,G_2$. Every such product has the primary caps.
For the rest of the proof all polynomial products over $K$ that enter
a contact calculation use their primitive representatives over
$\mathbb F_p[X]$.

## 2. A second equation on a regular product

Keep the witnesses assigned to $G_2$ where $(G_2)_{U_2}$ is nonzero.
Each solves exactly one factor of $G_2$ and is regular for that factor.
Let $G$ be the product of any nonempty subset of the remaining factors
and consider the regular witnesses assigned to those factors. Put
$g_x=\nu_x(G)$, $\delta=\Delta(G)$ and write $(h,v,w,a)$ for its
four actual degrees in the order of the caps of $Q$.

At a hit $x$ differentiation of the contact substitution in $E$ gives
$T^3 G_{U_0}$ and differentiation in $B$ gives
$G_{U_2}-T^2G_{U_0}/2$. Each has order at least $g_x$. Consequently
$TG_{U_2}$ has order at least $g_x$ on the witness. The evaluated
$G_{U_2}$ is nonzero and has degree at most $\delta-D$, hence
$$
                    \sum_{x\in I_P}g_x\le\delta+\gamma .
\tag{2}
$$

Take the auxiliary profile $(m,W,L,V,H)$, with the capital letters
now denoting numerical caps. At stage $i\ge0$ use the four caps
$$
            (H,V,W,L)-i(h,v,w,a),
$$
with a negative cap giving the empty space. Let $\mathcal V_i$ be
the global space under these caps with strict $\Delta$ cutoff
$M_i=mA-i(\delta+\gamma)$. Let $\mathcal W_i$ be the direct sum over
sites of the local images under these caps, allowing all $X$ powers
and truncating at $(m-ig_x)_+$. Denote the dimensions by $S_i,R_i^*$.
In particular $R_0^*\le nR$ using the auxiliary profile.

Multiplication by $G$ injects $\mathcal W_{i+1}$ into $\mathcal W_i$.
At each site order increases by exactly $g_x$, and the product respects
the caps. This proves both well-definedness and injectivity, including
when the next truncation is zero. Evaluate $\mathcal V_i$ into
$\mathcal W_i$ and ask for membership in the image of this injection.
The resulting solution space has codimension at most $R_i^*-R_{i+1}^*$.
Every solution vanishes on every relevant regular witness. Indeed it
differs at each site from a local polynomial multiple of $G$ by a
polynomial of the required order. That multiple specializes to zero,
and by (2) the sum of the remaining orders over $I_P$ is at least
$M_i$. The specialized degree is strictly below $M_i$.

Let $N_j$ count all lattice points under the four stage-$j$ caps,
ignoring $X$. The space of global multiples of $G$ in $\mathcal V_i$
has dimension at most
$$
                         S_{i+1}+\gamma N_{i+1}.
$$
Gauss's lemma gives a polynomial quotient even for divisibility over
$K$. Its four caps are exactly the next restrictions, and its strict
$\Delta$ cutoff is $M_{i+1}+\gamma$. Relaxing the cutoff by $\gamma$
adds at most $\gamma$ choices of $X$ power per lattice point, also
when the original cutoff was nonpositive.

If every solution is such a multiple then
$S_i+R_{i+1}^*\le R_i^*+S_{i+1}+\gamma N_{i+1}$.
The spaces eventually vanish since $a\ge1$. Summing shows that
$$
               \Sigma>\gamma\sum_{j\ge1}N_j
\tag{3}
$$
suffices for an auxiliary equation vanishing on all the relevant
witnesses and **not divisible by $G$**. This is the
[linear-algebra lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotient.lean)
with $\mathcal V_i,\mathcal W_i$ as above and the global multiples
as the forbidden subspace. The successful stage may be positive.
Its equation still has at most the four original auxiliary caps.

## 3. Two fixed volumes bound all the quotient spaces

Write $v_4(B)=24\operatorname{vol}_4(B)$ for normalized volume.
For the actual product $G$ put
$$
             P_G=Q(\max(h,r),v,w+2,a+2).
$$
The enlargement pays for the graph of the third derivative in section 5.
Let $T_0=2^{20}$ and choose positive integers $g,b,c$ such that
$$
\begin{aligned}
 Q_+&=Q(H+4,V+3,W+3,L+1),&
             T_0^4v_4(Q_+)&\le c^4,\\
 Q_-&=Q(H+4-r,V+3,W+1,L-1),&
             b^4&\le T_0^4v_4(Q_-),\\
             s&=g+b-c>0 .
\end{aligned}
$$
We show that whenever $v_4(P_G)>(g/T_0)^4$, one has
$$
                   24T_0^4N_i\le(c-is)_+^4
                   \qquad (i\ge1).
\tag{4}
$$

If $N_i>0$, let $E_i$ be the union of the closed unit cubes with
lower corners at the $N_i$ lattice points. Their interiors are
disjoint. Adding a unit cube increases the four caps by at most
$(4,3,3,1)$, in order. Consequently
$$
                    E_i+iP_G+iQ_-\subseteq(i+1)Q_+.
$$
Indeed the additions from $iP_G$, after subtracting the degrees of
$i$ copies of $G$, cost at most $i(r,0,2,2)$. This is exactly the
allowance between the two fixed cap vectors. The inclusion needs
only additivity of the four linear forms on exponents.

Apply the ordinary [Brunn–Minkowski inequality for compact sets](https://arxiv.org/pdf/1911.12874#page=2)
to the left side. Multiplying its fourth-root form by $24^{1/4}T_0$ gives
$$
                T_0(24N_i)^{1/4}+i(g+b)<(i+1)c .
$$
This proves (4), including the forced emptiness when $is\ge c$.
For an empty set (4) holds directly. In particular the sufficient
test for (3) on every product above the volume threshold becomes
$$
             24 T_0^4\Sigma >
             \gamma\sum_{i=1}^{\lceil c/s\rceil}(c-is)_+^4 .
\tag{5}
$$

For the two fixed shapes and the primary embedding below, the
parameters satisfy $h'>v'>w'>2a'>0$. Integration of the successive
ranges of $b_2,b_1,b_0,c$ as in
[component descent](mca-component-descent.md#initial-loci-and-their-degrees)
gives
$$
 v_4(Q(h',v',w',a'))=
 12a'(w'-a')[h'(2v'-w')-(v')^2]+(w')^4-(w'-a')^4-(a')^4.
$$
We never evaluate this polynomial at arbitrary survivor caps.
For example $Q(2,1,4,3)$ has normalized volume five by direct
integration over the total-degree simplex. Replacing $a'$ by $w'/2$
and using the displayed polynomial would give $-16$.
The argument uses the actual real volume of $P_G$ throughout.

## 4. Accounting for the removed factors

Apply section 2 whenever the current product exceeds the volume
threshold. Remove an irreducible factor $f$ that does not divide
the new equation. Such a factor exists because $G$ is squarefree.
Its assigned regular witnesses solve both equations, so they lie on
a proper cut of $f=0$. Repeat with the remaining product. Empty
witness classes may be discarded. There are finitely many factors
and any nonempty surviving product has $v_4(P_G)\le(g/T_0)^4$.

Here is the full cost of the exceptional solutions. Set
$$
\begin{aligned}
 u&=2kn/A,\qquad q=w_0+1,\qquad
 P_0=Q(h_0,v_0,q,a_0+1),\qquad D_2=v_4(P_0),\\
 D_1&=3q[h_0(2v_0-q)-v_0^2]+q^3,\qquad D_0=2h_0v_0-v_0^2 .
\end{aligned}
$$
Choose an integer $\lambda$ with
$(H,V,W,L)\le\lambda(h_0,v_0,q,a_0+1)$ coordinatewise. Then
$$
 \mathcal E=4h_0+
 \big[(1+\lambda)D_2+D_1\big]\,(u^2+u+1)+D_0(u+1)
\tag{6}
$$
suffices.

* The original scalar factors and the three terminal scalar equations
  of the derivative chains cost at most $4h_0$. The lower-order
  products cost at most $D_1(u^2+u+1)+D_0(u+1)$ in addition, by
  [descent on components](mca-component-descent.md#3-paying-for-dimension-decreases).
* In the monomial embedding of $P_0$, both $G_2$ and its separant
  give hyperplanes. They are coprime by squarefreeness and positive
  $U_2$-degree below the characteristic for each factor. Their
  intersection on the affine chart has dimension at most two and
  sum of degrees at most $D_2$. The same descent, starting with the
  separant, costs at most $D_2(u^2+u+1)$ after the terminal roots.
* The closures of all removed factor loci have sum of degrees at
  most $D_2$ in this same embedding. They are components of a single
  section $G_2=0$. An auxiliary equation has degree at most $\lambda$
  in that embedding. Indeed the primary polytope has the integer
  decomposition property by distributing exponents in the order
  $b_2,b_1,b_0,c$ among the copies, at each step using the remaining
  capacities. Properness follows from coprimality with the removed
  irreducible factor over $K$. It persists for the affine intersection
  after extension of scalars by invariance of dimension. Summing over
  all the cuts, possibly by different equations, gives dimension at
  most two and total degree at most $\lambda D_2$ by Bézout.
  The witnesses here are regular for the original $G_2$. Using that
  equation throughout, the
  [shortened Taylor count](mca-component-descent.md#2-a-uniform-bound-on-a-component-with-a-regular-equation)
  costs at most $\lambda D_2u^2$. There is no new singular chain
  for each auxiliary. Formula (6) includes a little slack here.

All component counts use the original affine points and projective
closures only for degree bounds. In particular no boundary component
is assumed to satisfy the trajectory equations. The inequality
$h_0u\ge n-A+1$ used for affine message families holds in the verifier.

## 5. Regular witnesses on the surviving product

For a nonempty survivor embed the four base coordinates by all
lattice monomials of $P_G$. Write $d$ for the degree of the closure.
The polytope contains the constant, the four coordinate monomials
and every $Z^j$ for $0\le j\le r$. Its affine chart is the original
space. The degree is at most $v_4(P_G)$. For instance, the degree-$j$
part of the homogeneous coordinate ring has dimension at most the
number of lattice points of $jP_G$, by counting distinct exponents
of products of $j$ monomials. Comparing leading terms gives the
claim. This also works for nonintegral vertices.

Introduce $R$ for the third derivative and take the Segre embedding
with a projective line for it. Use
$$
 \mathcal D=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}
                         +R\partial_{U_2},\quad
 S=G_{U_2},\quad J=\mathcal D^2 G .
$$
The equation $G=0$ is a hyperplane before taking the product with
the line. Its product with the line therefore has degree at most
$4d$ in the Segre embedding, by the degree formula for the product
of a threefold and a line. The equation $\mathcal D G=0$ has degrees
at most $(1,1)$ and cuts properly on $S\ne0$ since its coefficient
of $R$ is $S$. The regular graph has degree at most $4d$.

The [Taylor recurrence on the product](mca-prolonged-jets.md#2-the-graph-and-the-taylor-cut)
applies directly. Indeed $J$ has degrees at most $(1,2)$ and
$\mathcal D S$ at most $(1,1)$, since each shift increases base
index and last exponent by at most one and does not increase
total base degree. The base monomials are downward closed.
$S U_1,S U_2,S$ also have base degree at most one. Starting with
$M_0=R$ and using
$$
 M_{i+1}=(S\mathcal D-J\partial_R)M_i-iM_i\mathcal D S
$$
gives degrees at most $(i,i+1)$ for $M_i$.
The three cleared Taylor equations of orders $k,k+1,k+2$ thus
have degree at most $k$ each.

The [fixed-scalar rank proof](mca-fixed-scalar-tangents.md#3-rank-of-the-first-two-equations)
makes the first two cuts proper near each selected point. In fact the
original strict factor (1) remains in the product there, and multiplying
by the other nonvanishing factors scales its linearization by a unit.
Its weighted degree is below $m_0 A<p$. On each resulting curve either
the third cut is proper or the
[surviving-curve argument](mca-fixed-scalar-tangents.md#4-if-the-last-equation-vanishes-along-a-curve)
gives at most $n-A+1$ bad labels from one affine message pair.
If the scalar varies, the curve has degree at least $r$ by cutting
with the product of $r$ distinct attained scalar factors. Since
$kr=n$, its allowance covers that entire family. A constant scalar
contributes at most one label. Thus the regular witnesses number at most
$$
                       4 k^3 d\le4k^3(g/T_0)^4 .
$$
No differentiation after arbitrary scalar extension is required in
this argument. As in the fixed-scalar proof, the derivation is
applied over $K$ on the open graph before taking geometric degrees.

## 6. Reproducing the four estimates

In rate order the two profiles and the dilation are as follows.
Each tuple gives multiplicity, index limit, last exponent limit,
jet degree and scalar height.

| Rate | Primary | Auxiliary | $\lambda$ |
|---|---|---|---:|
| 1/2 | $(868,394,188,1183,1083973)$ | $(11718,5319,2538,15974,4680814)$ | 14 |
| 1/4 | $(1512,966,474,2749,523933)$ | $(13608,8694,4266,24748,9016744)$ | 18 |
| 1/8 | $(1234,962,428,3000,3961904)$ | $(11723,9139,4066,28503,13938395)$ | 10 |
| 1/16 | $(1524,1446,588,4977,8443258)$ | $(14478,13737,5586,47289,29753002)$ | 10 |

| Rate | $c$ | $b$ | $g$ | $\lceil c/s\rceil$ |
|---|---:|---:|---:|---:|
| 1/2 | 59759264582 | 59748609619 | 740633935 | 82 |
| 1/4 | 100182816632 | 100172292880 | 1245312398 | 82 |
| 1/8 | 118853925477 | 118840535970 | 2093354061 | 58 |
| 1/16 | 199625222761 | 199608563655 | 3511386363 | 58 |

Run `python3 -B scripts/probes/probe_mca_quotient.py` with assertions
enabled and a C++17 compiler available. The [rank helper](../../../scripts/probes/probe_mca_quotient_rank.cpp)
computes one layer at a time. With the checked parameter limits each
layer has at most 120,000 shifts, each with at most $\binom{60002}{2}$
columns. All weighted sums use arbitrary precision in Python.
The verifier compares the helper to the earlier Python formulas on
small cases and selected production layers. The arithmetic calculations
use rank upper bounds, with no assumption that those bounds are sharp.

In all four cases the primary surplus is positive, (5) is strict, and
$$
        \mathcal E+4k^3(g/T_0)^4
        \le\left\lfloor P_{\rm BLS}/2^{128}\right\rfloor
        =154095187621958656428822154526901524485.
$$
The [Lean comparisons](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotientBudget.lean)
recompute these tests, including the full sum in (5), using the eight
triples $(C,J,R)$ as inputs. Thus the number of bad labels fits the
budget at $n-A$ errors. Monotonicity gives the lower bounds in the
first table. These comparisons leave the exact first failures open.
