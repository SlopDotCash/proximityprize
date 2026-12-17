# Charging two rounds of MCA interpolation against one degree bound

At length $n=2^{30}$ and dimension $k=2^{29}$, the written half-rate
argument below gives safety through **343,741,824 errors** for every
injective grid over a prime field of size at least the BLS12-381 scalar
prime, all positive interleaving widths and tolerance $2^{-128}$.
This improves the [two-chart first-failure floor](mca-local-charts.md)
by **1,270,000** to **343,741,825**. The upper examples do not match
it. The last section distinguishes the Lean lemmas from the written
proof and the finite computations.

### Where the saving comes from

A polynomial auxiliary equation can have many irreducible factors.
The earlier estimates charge a second equation against each surviving
factor. Choosing that equation large buys room in the interpolation
but raises the cost of every later section. Instead, separate the
factors by their individual derivative index. A factor of index at
least 35 can be treated on its own with a much smaller second equation.
The subsequent, larger equation is needed only at index at most 34.
The two groups spend disjoint parts of the degree of the primary
equation. At each degree coordinate we need only the larger unit price.

This still leaves a final factor of index up to six. At index five a
term involving the second and third jets changes the denominator in the
derivative recurrence. We count it explicitly. At indices three and four
we use the leading coefficients of the highest-index terms, even if
one of those coefficients vanishes identically on some witnesses. Their
squarefree layers give a variance bound on contact. Each layer uses one
coefficient over the entire grid for its discriminant. The slope used
for the local rank can vary from site to site.

The analogy with the local coefficient comparisons in the
[abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
is motivational. All calculations take place in the given characteristic.
The [failure of support-preserving lifting](mca-characteristic.md) makes
the choice of field material here.

## 1. Interpolation and coverage

Use [the separant argument](mca-separant-discriminant.md) §§1,4 and [the pooled
degree argument](mca-pooled-degrees.md) §2. Write D=k−1 and γ=A−D. Retain one
polynomial witness per distinct bad scalar, with the full original nonjoint set and
A marks in it. Simultaneous projection to width one is possible since the forbidden
linear subspaces are proper and at most p of them cannot cover the nonzero vectors.
Keep the original sets for the affine-family count. Over K=F_p(X) use scalar Z and
divided jets Y₀,…,Y₃. At each site use T=X−y and the backward Taylor chart

    Y₀−L_y(Z)=Tv−T²w₂+T³C−T⁴E,    (Y₁,Y₂,Y₃)=(v,w₂,C).

Write ν for its T-order and Δ for maximum X-degree plus D times jet degree, taken
termwise. Both add. For monomials with exponents (c,s,i,j,l) on the scalar and the
four jets set x=i+j+l, t=s+x, I=i+2j+3l. Basic caps (H,V,W,L) apply to (c+t,t,I,l).
Actual first three maxima are (h,d,w). Use primitive representatives of the divisors. N,J are
population and summed t, and R(q) is the rank of the chart with free site
coefficients modulo T^q, zero at q≤0. These are the exact local ranks of [the pooled
degree argument](mca-pooled-degrees.md) §2, also used in [the two-chart
comparison](mca-local-charts.md).

| Round | m,H,V,W,L | Lower corners (h, Δ/D lower bound, w, l) | Least net dimension |
|---|---|---|---:|
| Primary | 96,2690,130,53,13 | none | 400592436807186 |
| Individual | 96,3200,130,53,13 | (12,12,35,1) | 5847308861856585 |
| Bridge | 160,7000,217,90,22 | (1701,1,3,1), (45,45,3,1), (5,5,15,1) | 557237612415529797 |
| Early | 250,17000,339,140,35 | (31,31,3,1), (4,4,10,1) | 12993263671860977032 |
| Middle | 950,180000,1291,532,133 | (21,21,3,1), (3,3,7,1), (2,8,6,2) | 74658832876394449910427 |

In the first two rows add j+2l≤29, j+l≤25, 2j+3l≤49 and x≤2 floor((164−t)/2). This
last bound decreases weakly with t, so recentering Y₀ by an affine scalar function,
or undoing that operation, preserves the space. At fixed centered t use the mixed
rank with t+x cap 164 or 163 according as t is even or odd. The centered chart
preserves homogeneous jet degree, counting E as a letter, so these ranks sum. For
example Primary has (N,J,R(96))=(1332636715,101361645074,36296119600). No
multiplicativity of the parity cap is needed.

Start with mAN−DJ−nR(m). At division a≥1 for a corner (h₀,d₀,w₀,l₀), deduct γ times
the ordinary population for

    (H−a h₀, floor((mA−1−a D d₀−(a−1)γ)/D), W−a w₀, L−a l₀).

Ignore all extra caps for these debits. Negative caps give zero and V can be clipped
at the remaining H. Use the largest sum of debits among applicable corners.
Division by the primitive divisor gives a polynomial quotient by Gauss's
lemma. Keep all its X-content, so division is linear and injective on the
space of multiples. Retightening loses at most γ coefficients per remaining
monomial. The chart orders are bounded below by the original orders minus
the orders of the divisor, truncated at zero. A strict primary assignment f with
δ=Δ(f)<Σ_marks ν(f) exists for each witness by additivity, including site content,
which cannot itself be strict. It vanishes identically there. Separate scalar and
lower orders.

For a squarefree pending product G of order-three factors, regularity means its last
partial evaluates nontrivially. The chart operator T∂_C+∂_E gives T times that
partial. Thus Σ_marks ν(G)≤Δ(G)+γ by counting roots. After each division and
retightening by γ the section still vanishes on regular assignments. If the whole
surviving space consists of multiples, divide again. Positive net dimension and
eventual exhaustion of the third exponent force a nonmultiple. Before freezing
singular assignments, multiply a positive-step nonmultiple by the product separant
within the freed basic caps to cover the singular witnesses. This preserves
nondivisibility on a missed factor by squarefreeness and small last degrees. With no
regular assignments the separant alone suffices. A step-zero section already covers
everyone assigned to the product.

Apply Individual to each factor of w≥35 separately, including its singular
assignments. There is room for at most one such factor. Its d≥12 and at most one
division is possible. For Bridge use the pending product and remove a missed factor,
recalculating until no corner applies. Every discarded factor now has w≤34, even if
the pending product has larger index. Freeze the exit product (bounded by
G₀=(1700,44,14)) and charge its separant for every remaining singular assignment,
including intersections. Then discard factors without regular assignments.
Regularity persists on subproducts. Early leaves T₀=(1700,30,9).

Every surviving factor has its own regular strict witness. The triple commutator in
[the third-order argument](mca-third-quotient.md) §2 gives at least k marked sites
of simple contact with evaluated separant order at least three, hence δ≥D+3k≥4D. If
two factors survive they spend at least 8D in total weight and at least two last
exponents. This explains the last Middle corner even for actual jet degree below
eight. Thus after Middle only a single factor can remain, with h≤1700, d≤20, 3≤w≤6
and d≥ceil(w/3).

## 2. The signed comparisons

Use two basic spaces U,U' with the actual maxima of f subtracted in each grading to
obtain U'. When used, F caps t+x, with its actual maximum d+r on f, 0≤r≤w. The
actual third exponent is l∈[1,floor(w/3)]. The spaces are closed under recentering.
Additivity of maxima implies U∩(f)=fU'. Use N,J,R for U and K',J',R' for U', with
M=N−K'. The proper-section test is over the function field. If the evaluation kernel
consists only of multiples, choose M independent witness rows. Complementary maximal
evaluation and multiplication minors have a common polynomial ratio up to sign.
Primitivity gives a unit multiplication minor locally at every finite prime. At
infinity top-weight multiplication is injective, giving the ratio degree bound

    D(J−J')−K'δ.

We forgo the reciprocal saving. At y let g=ν_y(f). With m_y marked rows, Smith
reduction gives ratio order at least

    m_y q − R(q) + R'(q−g)                                           (1)

for every nonnegative integer q. Multiplication embeds the inner chart image shifted
by g in the outer one and marked evaluation kills it. These are the
complementary-minor arguments of [the separant
argument](mca-separant-discriminant.md) §4. Fewer than M rows already imply a proper
section. Primitivity and inverse forward-chart substitution give 0≤g≤d+w as there in
§1.

First take q=m+o−u g. Since Σ_marks g≤δ+γ, it suffices that M>0, K'≥uM and for every
g

    M[(m+o)A−uγ]+(K'−uM)max(4,d)D−D(J−J')−n[R(q)−R'(q−g)] > 0.       (2)

This uses the marked bound only in the marked terms. A fixed cutoff followed by
applying that bound to the grid sum of g would be invalid. Fix u=floor(K'/M) at
h=1700, subtracting nine from u only for w=5,d=3. Test h=d and h=1700. Every
unnormalized comparison is affine in h because the scalar ranges do not truncate.

| w and d | m,H,V,W,L | Minimum floor of (2) divided by mM |
|---|---|---:|
| 5, 2–11 | 10000,340000000,13600,5190,1470 | 3409 |
| 5, 12–20 | 3000,18000000,4080,1740,408 | 104207 |
| 6, 2–11 | 2000,4000000,2720,980,266 | 198531 |
| 6, 12–20 | 2000,4000000,2720,1160,266 | 217289 |
| 3, 14–20 | 10000,500000000,13600,6500,1600 | 149740 |
| 4, 13–20 | 10000,500000000,13600,6500,1600 | 84567 |

Only the first row uses F. Start with F=17200. For d=6 set W=5140 and F=17300 if r<3
or 17150 otherwise. For d=9 and r≥3 set F=16900. Use o equal to the nearest integer
to u times the corresponding entry of (200,260,350,410,475,550,626,680,780,825)/100
in increasing d, rounding halves upward. In row three round u(735d+480)/1000 the
same way. Elsewhere set o=u floor((735 max(d,4)+760)/1000), adding floor(u/2) in row
two and replacing o by 10u at w=3,d=14. The full ranges, including both possible
third exponents at index six, are checked by the signed calculation.

## 3. A coefficient that controls the remaining contact

Here w=3,d≤13 or w=4,d≤12. Choose a nonzero coefficient H₀(X,Z,Y₀) by the following
rule. The number j counts positive jet letters. At index three use the Y₃
coefficient (j=1). At index four use a coefficient of Y₁Y₃ or Y₂² if available
(j=2), then Y₁²Y₂ if available (j=3). If only Y₁⁴ occurs at index four, use the
coefficient of Y₃ (j=1). Thus Δ(H₀)≤δ−jD and its Y₀ degree is at most d−j.

Work over F_p(Z) and put U=Y₀−L_y. Write ν_ab for the minimum of a times the T
exponent plus b times the U exponent on a polynomial in T,U. At every site,

    g ≤ ν_11(H₀)+j.
    For j≤2, g ≤ ν_21(H₀).
    For j=3, g ≤ ν_31(H₀) and 2g ≤ ν_32(H₀)+3.                    (3)

Here is a finite local proof by considering each homogeneous block. Group centered
terms T^a U^s Y₁^i Y₂^k Y₃^b by N=s+i+k+b and p₀=a+N−I. Replace Tw₂,T²C,T³E by
formal variables W,C',E'. The common power is T^p₀ and the other factor is
(v−W+C'−E')^s v^i W^k C'^b. Every output monomial and final T exponent determine
both block labels. Thus vanishing holds in each block separately up to weight g−p₀,
assigning weights 1,2,3 to W,C',E'. Set v=1 and multiply the block by
(1−W+C'−E')^(4−N), a unit, so all columns use exponent 4−i−k−b. We may enlarge the
column set by ignoring N restrictions.

For a selected term T^a U^s in H₀ let I₀=3 if j=1 and 4 otherwise. Columns have
index between max(0,I₀−a) and w, with the index-four exclusions from the selection
rule. Through weights strictly less than t₀ the coefficient rows span the selected
coordinate projections for the following t₀.

| j | a=0 | 1 | 2 | 3 | ≥4 |
|---|---:|---:|---:|---:|---:|
| 1 | 3 | 4 | 4 | 4 | 4 |
| 2 | 3 | 4 | 5 | 5 | 5 |
| 3 | 2 | 4 | 4 | 5 | 5 |

The matrix has at most eleven columns. Its entries are the multinomial coefficients
in the displayed normalized columns, including signs. The verifier checks equality
of ranks before and after adjoining the coordinate rows for all eighteen cases. The
small rational pivots remain units in the stated characteristic. Hence
g≤a+s+j−I₀+t₀−1. Taking the minimum over terms gives (3), including the special j=1
case at index four.

Factor H₀=C₀(X) Q ∏P_i over F_p(Z)[X,Y₀]. Put all primitive linear factors in Y₀,
with repetitions, in Q. For i=1,…,j use one copy of each primitive nonlinear
irreducible of multiplicity at least i in P_i. Put the remaining copies in Q. Ignore
empty layers. Write λ=deg_Y₀ Q and r_i=deg_Y₀ P_i, so λ+Σr_i≤d−j. Use primitive
lifts over F_p[Z] to regard Q as a divisor of H₀ in the original polynomial ring.
This preserves Δ and weighted orders. For witnesses where the lifted Q evaluates
nontrivially, Σ_marks b≤Δ(Q), with b=ν_11(Q)≤λ. Indeed the local Taylor identities
are polynomial in Z and survive specialization, and ordinary root counting applies.
The other witnesses will be restored by multiplication on the graph.

Let c=ord_y C₀. For a layer put e=ν_11(P_i) and

    z=ν_21(P_i)−e                         if j≤2,
    z=ν_31(P_i)+ν_32(P_i)−3e              if j=3.

Write d_y for the order of its binary discriminant. Then

    d_y ≥ e(e−1)+E_j(z),     E_j(z)=z² for j≤2,    E₃(z)=ceil(z²/6).    (4)

To prove this, use a constant fractional linear substitution fixing U=0 to make the
leading coefficient a unit locally. Such a substitution exists by primitivity and
infinitude of the coefficient field. Substitution and inverse preserve the weighted
filtrations, and the binary discriminant changes by a unit. Let v_i≥0 be the
valuations of the roots over a splitting field, allowing infinity for the zero root.
Use the extension of the T-adic valuation normalized by val(T)=1. Multiplicativity
of weighted Gauss valuations gives ν_ab=Σ min(a v_i,b), as can also be seen by
multiplying initial forms. For F(t)=#{i:v_i≥t} on 0<t≤1 we have e=∫F, and the root
differences yield d_y≥∫F(F−1). The extra is at least ∫(F−e)². For j≤2, z integrates
F against the weight +1 on the first half and −1 on the last half. For j=3 the
weight is 3,0,−3 on successive thirds. Cauchy–Schwarz gives (4). Also z≥0, and z=1
is impossible for j=3. Indeed if any root has valuation strictly between zero and
one, both integer differences ν_31−e and ν_32−2e are positive. Otherwise both
vanish. In particular all linear factors contribute zero extra z.

Set Z₀=Σ z_i over retained layers. From (3) we obtain

    g ≤ b+c+Σe_i+u,
    u=min(j,c+Z₀) if j≤2,    u=min(3,1+c+floor(Z₀/3)) if j=3.        (5)

For j=3 add the two extra inequalities of (3). An omitted nonlinear copy with
positive z already has j retained copies, each contributing at least one for j≤2 and
at least two for j=3. The cap in (5) has then saturated. Thus omission of its extra
z is valid.

## 4. Charging the layers at the actual site

For a layer of degree r let a_r be the smaller of D/(r−1) and (4D/3)/(2i_r), with
i_r for r=2,…,12 equal to 1,2,2,3,4,4,5,6,7,7,8. Each layer is squarefree, of degree
below p, and has nonzero discriminant of X-degree at most (r−1)(2Δ(P_i)−rD) by
homogeneity. Since 2a_r(r−1)≤n, D/n<1/2 and Δ(P_i)≥rD, averaging over all sites
yields

    Δ(P_i) ≥ E[Dr+a_r(e(e−1)+E_j(z)−r(r−1)/2)].

Indeed the average of d_y is at most (r−1)(2Δ(P_i)−rD)/n. Also deg C₀≥n E c. These
credits bound δ−Δ(Q) from below after adding jD.

Use m=10000 and basic caps (1200000000,13600,5880,1440). Subtract (h,d,w,1) for the
inner space. Freeze θ=floor(K'/M) at h=1700. Let o be θλ at index three for λ<5,
floor(4θλ/5) at index three for λ≥5, and floor(3θλ/4) at index four. For the actual
integer b at each site put

    q=m+o−θ b,    v=q−b−round(735(d−λ)/1000),
    s=R'(v+1)−R'(v),    C=ceil(ns/K').

Use the supporting line R'(q−g)≥R'(v)+(q−g−v)s in (1). Convexity here is only for
the inner rank, a sum of positive parts. The marked term sums to at least
M[(m+o)A−θΔ(Q)]. Retain (K'−Mθ)Δ(Q) at the lower bound (K'−Mθ)Dλ. With (5), a
sufficient strictly positive expression at each site is

    M(m+o)A−D(J−J')−n[R(q)−R'(v)−(q−v)s]+(K'−Mθ)Dλ−ns b
    + K' [jD+(n−C)c−C u
          + Σ_i (Dr_i−C e_i+a_{r_i}(e_i(e_i−1)+E_j(z_i)−r_i(r_i−1)/2))].   (6)

Take the sum over sites divided by n to contradict the degree bound. The
discriminant multipliers a_r are constant across sites, even though the rank slope
varies. Test h=d,1700 because the expression before rounding C upward and flooring
individual credits is affine for fixed site data. At either endpoint rounding is
conservative. Check 0<θM≤K', 0<s≤K', C<n. It is important to test every b. Mixing
b=0,λ and substituting those endpoints into the g bound at the same time could lose
a covariance term.

For the layer calculation, minimize independently in e using
min(r,1+floor(C/(2a_r))). Cap c at j since the excess has nonnegative cost. Combine
the z credits by successive minima for the sum capped at j or six, excluding one for
each j=3 layer. The program allows every multiset of at most j degrees ≥2 with sum
≤d−λ−j. It rounds the base discriminant adjustment and extra credit down separately.
This proves (6) for all admissible layer factorizations.

The minimum floors after division by mM are 773457 for w=3 and 455354 for w=4. A
larger offset θλ for every index-three case failed at an interior b. The reduction
for λ≥5 matters.

## 5. Individual chains and the shared charge

Put τ=kn/A, B₁=2τ+1, B₂=3τ²+B₁, C₁=4k³+2B₂. Use the normalized volumes

    P₄(a,d,c)=3c²(2ad−d²−ac)+7c⁴/8,
    P₅(a,d,c)=[360(2ad−d²)c³−330ac⁴+85c⁵]/216.

For a body L and section caps U define a row vector by

    J(L,U)·r = C₁ D_r D_U P₅(L+(0,0,2))/20.

Here r must be the actual triple of the assigned factor. The second direction only
needs to bound a proper section of that factor. The two Hilbert differences of [the
Hilbert difference bounds](mca-hilbert-cuts.md) §2 apply because coprimality bounds
the overlap by the doubly shifted space. Each nonempty reduced affine component has
dimension three. To see why an oversized section causes no loss here, write E for
the base triple enlarged by two index units. At large dilation b use the
entire space with caps bE. The kernel contains the images of both shifts
bE−r and bE−U. If fB=QC for the section Q, then C=fT by coprimality.
Since C fits bE−U and r is exact, T fits bE−U−r. This is the required
upper bound on the overlap even when U exceeds E.

Apply [the quarter-rate minor](mca-quarter-minor.md) §3 and [the higher variation
argument](mca-higher-variation.md) §§1–2 to that individual equation. On each
component use the last vanishing derivative-chain equation with generically nonzero
active separant. Remove its separant boundary and a minimum-order nonzero jet
partial boundary of the assigned factor. Each costs at most B₂ times the component
degree by the lower-dimensional descent. On the open, adjoining the next derivative
as a projective-line coordinate costs a factor at most four. If the order drops,
retain the original higher jets and impose compatibility with the active graph.
Impose the lower jet partials through the active order of differentiation and the
terminal Taylor tests. The fixed-scalar radical and persistence argument gives at
most three degree-k cuts, with common varying-scalar curves paid by the original
nonjoint supports. Here every body satisfies L₁>L₂>L₃+2, 7L₁<k and kL₁≥n−A+1.
Nothing differentiates the auxiliary section itself. Scalar chain ends are reserved
separately. These facts explain why the body can shrink after removing each large
individual factor even if a product used to find the next section was larger.

Let P=(2690,130,53), G₀=(1700,44,14), T₀=(1700,30,9). Take

    x=J(P,(3200,130,53)),
    z=J((2690,130,34),(7000,217,90)).

The vectors are positive. For the first two removals combined the charge is at most
ceil(P·max(x,z)), taking the maximum coordinate by coordinate. Indeed the two
disjoint sets of discarded factors have actual sums adding to at most P. The first
two coordinates take x and the third takes z. For instance the third unit prices
rounded up are 973492061600834044942922409052916658 and
1033402987104323997566218701291539545 respectively. The frozen singular payment is
additional, even for a later discard.

For scalar and lower order use a=2690,d=130,c=55 and v=d(2a−d). Charge the ceiling
of 40a+vB₁+[3c(v−ac)+c³]B₂+C₁P₄(a,d,c), as in [the pooled degree
argument](mca-pooled-degrees.md) §5. There are at most 13 third-order factors by the
last exponent, each with at most one chain end. Even allowing another end per factor
for the frozen singular step, three lower orders and the pure scalar product, 40a
suffices.

| Item | Ceiling |
|---|---:|
| Scalar and lower orders | 3007605083364404098068225117312021845 |
| Shared Individual and Bridge | 97000642194792087800024454360330775111 |
| J(G₀,G₀)·G₀ | 448209293722363160414975633469206797 |
| J(G₀,(17000,339,140))·G₀ | 4225899481718291313630598921010267201 |
| J(T₀,(180000,1291,532))·T₀ | 6053399783208721081127745451958719583 |
| Prefix | 110735755836805867453265999484080990537 |

## 6. Paying for the survivor

For w=6 take J((1700,20,6),(4000000,2720,1160)) applied to (1700,20,6). This covers
both linear and quadratic dependence on the third derivative.

For w≤5 change to ordinary derivatives by constant rescaling. Write f=S U₃+R₀. On
the regular open S≠0 clear the section by substituting −R₀/S and multiplying by S^L.
The result is nonzero by irreducibility and nondivisibility. In §4 multiply also by
the lifted Q to include all regular assignments with Q vanishing identically on
evaluation. That Q is a nonzero polynomial on the free graph since it involves no
third jet. If no witnesses survived the restriction, Q alone suffices. An upper
direction, including this extra allowance even when unused, is

    p*=(H+1699L+1700, V+(d_max−1)L+d_max, W+(w−3)L).

For w=3,4 the separant is independent of U₂. The recurrence in [the pooled degree
argument](mca-pooled-degrees.md) §4 uses denominator S^(i+1) for U_(3+i), with a
per-step triple bounded by Y=(1699,19,2) for either index. The initial R₀ fits 3Y.

At w=5 the term U₂U₃ is possible. Put D₀=∂_X+U₁∂_(U₀)+U₂∂_(U₁) and T=S D₀−R₀∂_(U₂).
The graph derivation is T/S. Differentiating a numerator divided by S^t gives (S T
N−t(T S)N)/S^(t+2). When S depends on the second derivative, T S need not have a
factor S. Write U_(3+i)=N_i/S^(2i+1). Then

    N₀=−R₀,
    N_(i+1)=S T N_i−(2i+1)(T S)N_i.

S fits (1699,d_max−1,2). Each step adds at most Y=(3398,2d_max−2,5). In S²D₀ the two
S factors add four index units and D₀ adds one. In S R₀∂_(U₂) the derivative saves
(1,1,2). The two terms of T S obey the same bounds. Thus N_i fits (3+i)Y. This
accounts for the actual derivative dependence even where the one-power recurrence
fails.

Use the embedding by 2Y. Dilation is exact since the index cap in 2Y is even.
Distribute second jets first, then first jets to fill the index capacities, then
zeroth jets and scalars. The successive total capacities dominate since the jet
bound exceeds the index bound and the total bound exceeds the jet bound. Terminal
tests k,…,k+3 after clearing fit degree (k+4)/2. On the regular ambient graph the
first three have fixed-scalar rank three by the strict commutator argument. As in
[the third-order argument](mca-third-quotient.md) §2 and [the pooled degree
argument](mca-pooled-degrees.md) §4, proper cuts suffice down to curves. The extra
iterate ensures a common curve through a retained point is differential and at least
k hits persist. A varying scalar then costs at most n−A+1 labels, covered by the
scalar powers in the embedding and the remaining cut. A constant scalar costs one.
The first Hilbert difference at 2Y bounds the degree by D_(p*)P₄(2Y)/4. Cubic
scaling cancels the three factors of one half. Charge ceil((k+4)³ D_(p*)P₄(Y)/4).

| Outcome | Y | p* | Ceiling |
|---|---|---|---:|
| w=6 | individual chain | as above | 14291614436544231335277025354158397793 |
| w=5,d≤11 | (3398,20,5) | (342499230,28311,8130) | 36374035370646529841384992862242774800 |
| w=5,d≥12 | (3398,38,5) | (18694892,11852,2556) | 4768481966991524944707198471524275680 |
| w=4 | (1699,19,2) | (1202720100,44020,8100) | 20391004681975078739974297668218284800 |
| w=3 | (1699,19,2) | (1202720100,44020,6500) | 20347102623028582399948337556296006400 |

Only one outcome is paid. The total is at most
**147109791207452397294650992346323765337**, below
floor(P_BLS/2¹²⁸)=154095187621958656428822154526901524485 by
**6985396414506259134171162180577759148**. This proves the stated safety bound using
the written inputs.

## 7. Reproduction and proof status

```sh
python3 -B scripts/probes/probe_mca_shared_price.py
python3 -B scripts/probes/probe_mca_shared_price_check.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaSharedPrice.lean
```

The [main verifier](../../../scripts/probes/probe_mca_shared_price.py)
uses exact integers and fractions. For the primary and individual
rounds it maximizes the gain over all split sizes. For ordinary
populations it sums a cubic on each side of the breakpoint in the
first two positive jet exponents combined, then a quintic on each
parity of the third exponent. It uses the
[pooled degree rank code](../../../scripts/probes/probe_mca_pooled_degrees.py)
for the signed and layer tests, including its lattice count for
clipped moments. It checks every price against centred differences
exact through degree five. Use `--only initial`, `--only blocks`, `--only signed`, `--only layers` or `--only prices` to run a single part.

The [independent check](../../../scripts/probes/probe_mca_shared_price_check.py)
recomputes the two mixed profiles with the eliminated inequalities
and the three ordinary profiles in different lattice coordinates.
Its tangent-cone calculation also replays the two tight cases.
For index five these have $w=d=h=5$, third exponent one, actual
maximum of $t+x$ equal to five, $g=4,u=323,o=1324,q=10032$.
For index four they have $d=h=12$, $\lambda=b=2$, $j=1$,
one cubic layer, $\theta=335,o=502,q=9832$. The main verifier
covers the remaining rank queries.

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaSharedPrice.lean)
covers the finite variance inequality, averaging the layer credit,
the shared charge, the omitted-copy estimate and the implication
from the five prefix prices and the five possible terminal prices.
The geometric inputs, the derivation of the rank tables and the
application to the full MCA predicate remain written arguments.

The [local discriminant proof](mca-root-discriminant.md) now gives
the root-height inequalities for a split layer in Lean, including
the leading coefficient correction for a primitive polynomial.
The extension of the valuation and the identification with the
global discriminant still need to be supplied.
