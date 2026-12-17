# Two resultant estimates for short coefficients

Use [the terminal comparison](mca-polar-terminal.md) at $A=727690000$.
This note handles two types of nonlinear partition with $\ell=1$ and
$\lambda=0$. Both estimates work up to height 1393. The regular price,
including the locator reserve, is strictly below $wB/45$ in each case.
Write $v,W,C$ for divided positive jets, $T=X-y$, $U=Y_0-L_y$ and
$g$ for the order in T upon substituting

    U = Tv − T²W + T³C − T⁴J.

The last letter J in the chart is free. Write $E=\delta-dD$ and
$c=\operatorname{ord}_y C_0$ for the content order of the selected
coefficient. Use the notation $T_r$ for the centered discriminant
score, $F_r$ for the centered mean score and $X_{r,s}$ for the
centered cross score of the [terminal calculation](mca-polar-terminal.md).
The subscript denotes the degree of a specific squarefree group.

## A general resultant estimate

Suppose P is primitive of ordinate degree p with $\Delta(P)=pD+E_p$,
and V is coprime to P, has ordinate degree at most m and satisfies
$\Delta(V)\le mD+E$. Over the scalar function field, homogenize V
to m. The binary resultant is nonzero because P has full generic
degree. Its X-degree is at most

    pmD + pE + mE_p.

Indeed a Sylvester term uses m coefficients of P and p of V with
total ordinate index pm. At a site split P into linear factors with
integral coefficient pairs of minimum order zero. Its remaining
scalar is a unit by primitivity and multiplicativity of the Gauss
norm. Each value of the homogeneous V on a pair has nonnegative
order. For a root of positive clipped order u, its denominator is a
unit, so $T^aU^s$ has order at least $a+su$ after centering.
These statements include sites at which the leading coefficient
drops. Round up once after adding the local bounds over all roots.
For the resulting integer Q,

    average D(2Q−pm) ≤ pE + mE_p,

since $2D\le n$. We will also use the same argument when the
second group has its own excess degree.

## Index four and a doubled quintic

Let $d=12$, $j=2$ and $14\le t_0\le16$. Choose $H=[vC]f$ if
nonzero and otherwise $H=[W^2]f$. Make this choice before splitting
into partitions. Here $H=C_0P^2$ for a squarefree quintic P with no
linear factors. Write $\Delta(P)=5D+E_5$. Then
$E\ge\deg_X C_0+2E_5$. For the five clipped orders z put
$e=\sum z_i$ and let p count the positive entries. The final Newton
cut with recovery digits 01222 gives

    g ≤ x(c) = c + 2e + (2 if some entry is fractional, else min(2,c)).

Indeed a nonempty fractional packet has positive integral sum before
doubling. For $c>2$ use $2+\max(0,g-x(2))$ as a lower bound on the
actual c. This substitution preserves positivity of c in any test
that distinguishes zero content.

The last partial is $S=H_1v+B_0$ with $H_1=[vC]f$ either H or zero.
These are the only possible terms by index. On the free chart apply
$T\partial_C+\partial_J$. The changes in U cancel so the result is
T times S on the chart. Thus S has chart order at least $g-1$.
Set $W=C=J=0$ and multiply S by T to obtain

    ord_(T,U)(T B₀ + U H₁) ≥ g.

Substitution $U=Tv$ detects ordinary order because v is free.

**Irreducible P coprime to $B_0$.** Use $m=11$ for $B_0$ with
$\Delta(B_0)\le11D+E$. At a positive clipped root order u, terms
containing T in the displayed combination have order at least
$1+(g-1)u$. Pure U terms vanish for positive c. Otherwise their
U-degree is at least $1+2p$ by the first Newton vertex, also valid
when $H_1=0$. Evaluate at the root where $H_1$ vanishes and divide
by T. We may take

    Q = ceil Σ_{u>0} max(0,min((g−1)u, (1+2p)u−1)),

omitting the second argument of the minimum for positive c.
With $\alpha,\beta\ge0$, $4\alpha+21\beta\le2$, use excess credit

    D[α T₅ + β(2Q−55)] + nc(1−21β/2).

Its mean is at most E. The three terms cost at most $4\alpha E_5$,
$\beta(5E+11E_5)$ and $(1-21\beta/2)(E-2E_5)$, using $2E_5\le E$.

**Irreducible P dividing $B_0$.** This includes zero $B_0$. Here
$S/P$ is polynomial by Gauss's lemma, nonzero on every regular
witness. Its chart order is at least $l=\max(0,g-1-e)$ since P has
order e. Consequently the sum of l over marks on each row is at most
$6D+E-E_5$. Use $q=b_0-sl$, $b_0=b+9s/2$. The excess available after
paying the marked shift is $(K-Ms)E+MsE_5$. It dominates the mean of

    KD α T₅ + (K−Ms)nc

when $K\ge Ms$ and $4K\alpha\le2K-Ms$.

**Reducible P.** The groups have degrees two and three. Take the
excess credit

    D(64 T₂ + 14 T₃ + 12 F₃ + 2 X₂,₃)/50 + nc.

The mean costs at most $1.40E_2+1.36E_3+\deg_X C_0\le E$.
This case is independent of $B_0$.

In the first and third cases take $s=0$ and multiply the excess credit
by K. Call this amount, or the already scaled credit of the second
case, $\mathcal C$. The comparison including the degree of the minor is

    M(b₀A−6Ds) + 12KD + 𝒞 − D(J−J′) + n[R′(q−g)−R(q)] > 0.

The [doubled quintic replay](../../../scripts/probes/probe_mca_double_quintic.py)
checks 26,928 comparisons over the three cases, both height endpoints
and all $0\le g\le16$. The least floor after division by $Mb_0$ is
1,286,483. All caps and weights are chosen before testing sites.

## Index five and a squarefree coefficient

Let $d=14,15$, $j=3$ and $d+3\le t_0\le d+5$. Put

    H₃ = [v²C]f,    H₂ = [vW²]f,    G = [v³W]f,    M₀ = H₂ + 2H₃.

Either nonzero shortest coefficient can serve as H. Fix it for the
whole factor. The partition here is $H=C_0P$ with P squarefree of
degree $r=d-3$ without linear factors, so $E\ge E_r+\deg_X C_0$.
Use the whole Newton cuts with recovery digits 022333.

### Relations between coefficients

For each block with letter degree N and common outside exponent
$a+N-5$, scale W, C and J by $T,T^2,T^3$ respectively. Dehomogenize
at $v-W+C-J=1$. The columns are

    (1+W−C+J)^i W^j′ C^l,      5−a ≤ i+2j′+3l ≤ 5,     l ≤ 1.

Indeed the original X offset is $a+i+2j'+3l-5$. Omit WC by shortest
length. Columns of length above N have coefficient zero. Write $R_{ijk}$
for extraction of $W^i C^j J^k$. Rows of weight $i+2j+3k<g-a-N+5$
vanish, by the invertible filtered substitution in the
[mixed chart](mca-mixed-graph.md). In each block, the coordinate
H of length three has ordinate exponent $s=N-3$, while G has
$s=N-4$. The integer row identities below use the column coordinates
on the left, with the prefix R omitted on the right.

    a=0   G          = −5·000 + 100
    a≤2   G          = −15·000 + 8·001 − 3·110 − 3·020 − 3·101 + 400
    all   G          = 4·400 + 310
    a≤1   M₀         = −20·000 + 5·001 − 2·010 + 3·100 + 2·110 + 300
    a≤1   G−H₃       = 20·000 − 5·001 + 010 − 2·100 − 110
    a≤3   G−2H₃+2M₀ = 5·000 − 4·001 + 3·020 + 3·101 + 3·110 + 2·210 + 4·300 + 400

The replay expands both sides on every allowed column.
[Lean checks the column identities](../../../ArkLib/Research/ProximityGap/Frontier/McaFiveRows.lean)
and recovers the chart restrictions from low rows of finite blocks
when the two short coefficients satisfy the relation in case G. Along with
ordinary recovery for the two short coefficients these give the
following lower bounds on s in terms of the X exponent a.

| Coefficient | 0 | 1 | 2 | $a\ge3$ |
|---|---:|---:|---:|---:|
| $H_2,H_3$ | g | $g-3$ | $g-4$ | $g-a-3$ |
| G | g | $g-4$ | $g-5$ | $g-a-4$ |

Write $H[a,s]$ for a centered coefficient. At $a=1,N=g$ and at
$a=3,N=g-3$ respectively the last three identities give

    M₀[1,g−3]=0,   G[1,g−4]=H₃[1,g−3],
    G[3,g−7]=2H₃[3,g−6]   if M₀ vanishes identically.

An exponent below zero has coefficient zero.

### A single derivative for the two edges

For $0\le u\le1$ define $L(u)=\min(gu,1+(g-3)u,3+(g-6)u)$.
The coefficient bounds give weight at least $L(u)$ for $M_0$ and
$L(u)-u$ for G and $\partial_U H_3$. If $M_0\ne0$ use $V=M_0$,
$m=r$ (case A). Otherwise use

    V = G + (∂_U H₃)/3,     m = r−1      (case G).

In either case $\Delta(V)\le mD+E$. Call a site tight when $c=0$,
there is at most one zero clipped order, exactly three entries each
of $1/3$ and $2/3$, and all other entries are one, with g equal to
the number of positive entries.

In case G the coefficient $H_3$ is a nonzero constant multiple of
H. At a tight site its Newton vertices in $(a,s)$ are
$(0,g),(1,g-3),(3,g-6)$ through the two fractional packets.
At $u=1/3$ only the first two can attain $L(u)$ and at $u=2/3$
only the last two can. This also follows by inserting the four
columns of the table into $a+su$. At these vertices the coefficients
of $UG$ equal those of $H_3$ times $0,1,2$ respectively. The
derivative in $UV$ adds $g/3,(g-3)/3,(g-6)/3$ to the three
multipliers. They now all equal $g/3$. Thus

    weight_u (UV − gH₃/3) ≥ L(u) + 1/3

at both slopes, since monomial weights are multiples of $1/3$.
Evaluate at a fractional root before dividing by U. This proves
the additional third without any estimate on later terms of a root.
[Lean verifies the valuation step](../../../ArkLib/Research/ProximityGap/Frontier/McaSimpleCancellation.lean)
given the chart identities, support and root hypotheses.

If V is identically zero in case G, no tight site can occur. The
coefficient at $(0,g-1)$ would be $gH_3[0,g]/3\ne0$. Otherwise take
$P_1=P/\gcd(P,V)$ and $P_2=P/P_1$ with primitive lifts. If
$p=\deg P_1=0$, only case A is possible by degree. Then $M_0=C_1P$
with $\deg_X C_1\le E$. At every tight site $C_1$ vanishes because
$M_0[1,g-3]=P[0,g-3]=0$ and $P[1,g-3]\ne0$.

For positive p the possibilities are $2,\ldots,r-2$ and r. By
squarefreeness use the nonzero resultant of $P_1$ and V. Sum the
nonnegative parts of the bounds over the roots of $P_1$ and take
the ceiling Q. The bounds are $L(u)$ in case A and $L(u)-u$ in
case G with the additional third at tight fractional roots. All
placements of the packets in the two groups are included.

### Degree allocation

Write $s=r-p$. In the resultant cases take $l=p$, $Y=2Q-pm$.
For the case $V=0$ and the case $P\mid M_0\ne0$, use a single
group $p=r$, $s=m=0$ and $(l,Y)$ respectively $(0,0)$ and
$(1,2\,{\bf1}_{\rm tight})$. The last indicator costs at most E
in units of D by the degree of $C_1$. Choose nonnegative weights
$a,b_1,x,u,v_1,y$ satisfying

    ly ≤ .27,
    (p−1)a + s x + p u + (l+m)y ≤ 1,
    max(0,s−1)b₁ + p x + s v₁ + ly ≤ 1.

The average of the following expression is at most $\delta$ by
the separate costs of the two group excesses and content. Empty
groups have score zero.

    C = dD + D(a T_p + b₁ T_s + x X_{p,s} + u F_p + v₁ F_s + yY) + nc(1−ly).

Test $MbA+KC-D(J-J')+n(R'(b-g)-R(b))>0$. It suffices to use
$c=0,1,2,3$. For $c>3$ lower c to three and lower g by the same
amount down to zero if necessary. This is admissible by saturation
of the recovery offsets. The resultant score can only decrease
under this reduction and neither site is tight. Each extra unit of
content in the original case contributes $nK(1-ly)$, enough to
cover the rank loss $n(R'(b)-R'(b-1))$ by convexity and the
explicit slope test.

The [simple resultant replay](../../../scripts/probes/probe_mca_simple_resultant.py)
uses 126 rows of global choices. It verifies the six keys and each
mode and degree in the stated ranges. The smallest floors after
division by $Mb$ are 534,412 at degree 14 and 40,992 at degree 15.
The graph and marked comparisons in both sections use the same
hypotheses as the other terminal estimates. The floors measure
local surplus only.
