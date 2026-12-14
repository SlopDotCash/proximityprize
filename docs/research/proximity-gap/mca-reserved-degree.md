# Reserving three units of derivative index in half-rate MCA

Let $n=2^{30}, k=2^{29}$ and $p$ be any prime at least as large as
the BLS12-381 scalar prime. On **every injective grid** over this field
and at every positive interleaving width, the written argument below
gives MCA safety at tolerance $2^{-128}$ through **344,191,824 errors**.
The first failure is therefore at least **344,191,825**, an increase
of 450,000 over [the previous bound](mca-shared-price.md). This is a
lower bound. The [BLS example](mca-exact-supports.md) still has
520,091,245 errors.

## Why separate two possible outcomes?

The most expensive case in the previous argument paid both for
eliminating large factors and for one final small factor. Those two
charges can never both be maximal. The total derivative index of the
first polynomial is at most 55. Every remaining equation contains a
third derivative, so if even one survives, the earlier eliminations
can have used at most 52 units. Knowing this before pricing an
intersection lets us choose a smaller embedding and a different
interpolating section for each possible large factor. This affects
the cost per unit as well as the number of units.

There are two more changes. First, the last interpolation before this
split uses a different section depending on which degree bound fails.
Second, for the small remaining factor we keep the coefficient with
the fewest positive derivative letters among terms of highest index.
Even a pure fifth power of the first derivative is useful. A weight on
four subintervals extracts information about its discriminant that
the previous weight on thirds missed.

The comparison of local coefficients was motivated by the
[abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf).
We work over the given field throughout. The new ingredients here
concern the degree accounting and the local contact estimates.
The geometric descent is inherited from earlier written proofs.

## 1. Reaching a single regular factor

Use [the shared charge](mca-shared-price.md) §1 for the projection,
free Taylor chart, strict assignment and repeated division. Take
$A=729550000$ marked agreements, $D=k-1$ and $\gamma=A-D$.
Keep the original nonjoint sets for the geometric argument.
Projection to one column can preserve every chosen nonjoint set
simultaneously since at most p proper linear subspaces cannot cover
the nonzero projection vectors.

Over the rational function field in X write Z for the scalar,
$Y_0,\ldots,Y_3$ for divided jets. At $T=X-y$ use

    U=Y₀−L_y(Z)=Tv−T²w₂+T³C−T⁴E,   (Y₁,Y₂,Y₃)=(v,w₂,C).

Here $L_y$ is the received affine fold at y. Write $\nu_y$ for T-order
in this free chart and $\Delta$ for maximum X-degree plus D times
jet degree termwise. Both are additive under products. On exponents
$(c,s,i,j,\ell)$ of the scalar and jets put

    x=i+j+ℓ,     t=s+x,     I=i+2j+3ℓ.

Use caps $(H,V,W,L)$ on $(c+t,t,I,\ell)$, and write $(h,d,w)$
for the first three actual maxima on a factor. For a space of N
monomials with summed t equal to J, write R(q) for chart rank modulo
$T^q$ with free coefficients, zero for nonpositive q.

### Choosing the primary and individual heights

Use $(m,V,W,L)=(96,130,55,15)$ with

    j+2ℓ ≤ 30,    j+ℓ ≤ 25,    2j+3ℓ ≤ 50,    x ≤ 2 floor((164−t)/2).

These bounds are stable under recentering the zeroth jet and its
inverse. After centering, split by scalar degree and homogeneous jet
degree t, counting E as a letter. Use the mixed rank calculation of
[the pooled degree argument](mca-pooled-degrees.md) §2 on each
block with $t+x$ bounded by 164 for even t and 163 for odd t.
The parity restriction is used only for this interpolation.

For clarity, at fixed $(i,j,\ell)$ write $e=55-I$, $f=15-\ell$,
$a=30-j-2\ell$, $b=25-j-\ell$, $c'=50-2j-3\ell$ and set

    Y=min(2a,a+f,j+a,2b,b+f,2 floor(c'/2),floor(c'/2)+f,
          floor(2(c'+j)/3),floor((c'+j+f)/2)).

For each split size $0\le q\le\min(s,e,2\lfloor(164-t)/2\rfloor-x)$
the available gain is

    q + min(Y, 2q, q+f, 2e+i−2q, e+i+min(j,f)−q).

Take the maximum g. The mixed pivots give rank at most
$\sum(m-s-g)_+$ with scalar multiplicity $H+1-t$. This yields

    (N,J,R(96)) ≤ (H+1)(559734,42948922,15005429)
                      − (42948922,3831661328,763283001)

with equality in the first two entries. Only an upper bound on the
rank is needed here. The available dimension before division is at
least $mAN-DJ-nR(m)$ since $DV<mA$. At $H=4104$ it is at least
9,269,871,515,642. Factor any nonzero solution and choose a strict
irreducible for each witness, meaning $\sum_{\rm marks}\nu_y(f)>\Delta(f)$.
Such a factor exists by additivity. Site content alone cannot
be strict. Substitution of this witness makes the factor vanish
identically. The distinct factors spend at most $(4104,130,55)$
in sum. Separate scalar and lower orders.

At index $e\ge32$ there is room for just one factor, with degree
at least $\lceil e/3\rceil$. Apply the same interpolation separately
to that factor with one possible division and the respective heights,
in increasing order of e from 32 to 55,

    6166 5855 5573 5353 5165 4994 4856 4738 4629 4541 4465 4397
    4341 4294 4252 4218 4190 4167 4148 4134 4123 4115 4110 4107.

The minimum net dimension after the debit below is 3,572,870,402,306.

### Division and the three final triggers

For a lower corner $(h_0,d_0,w_0,\ell_0)$ on height, $\Delta/D$,
index and last exponent, deduct for each division number $a\ge1$
a cost of $\gamma$ times the ordinary population with caps

    H−a h₀,   floor((mA−1−a D d₀−(a−1)γ)/D),   W−a w₀,   L−a ℓ₀.

Negative caps contribute zero. Ignore extra restrictions for the
debit. For the individual calculation use the corner
$(\lceil e/3\rceil,\lceil e/3\rceil,e,1)$. For all later calculations
bound $t+x$ by F on the outer space. Use the exact ordinary chart
rank with this extra inequality as in [the pooled rank formula](mca-pooled-degrees.md) §2.
Here are the net dimensions using the largest applicable debit.

| Step | m,H,V,W,L,F | Lower corners | Minimum net |
|---|---|---|---:|
| Bridge | 160,9000,217,93,24,274 | (2301,1,3,1), (45,45,3,1), (5,5,15,1) | 88988818157249676 |
| Early | 250,30000,339,145,37,428 | (31,31,3,1), (4,4,10,1) | 9222141245249939203 |
| Middle degree | 1350,400000,1834,810,209,2308 | (21,21,3,1) | 304208952847439348120086 |
| Middle index | 1350,400000,1834,763,216,2308 | (3,4,7,1) | 276900488316670673399018 |
| Middle pair | 1350,400000,1834,763,142,2308 | (2,8,6,2) | 224792780337868068883329 |

For the squarefree pending product G the last partial S satisfies
$\nu_y(S)\ge\nu_y(G)-1$ by the chart operator $T\partial_C+\partial_E$.
On a regular assignment S evaluates nontrivially, so root counting
gives $\sum_{\rm marks}\nu_y(G)\le\Delta(G)+\gamma$. Whenever the
whole interpolating space is divisible by G, divide by its primitive
representative. Keep the X-content of every quotient to preserve
linearity and injectivity. Retighten the weight by $\gamma$, losing
at most the debit above. The regular assignments still vanish by
the marked order bound. The last exponent runs out before the
dimension can vanish. Before freezing, a step-zero nonmultiple already
covers everyone. At positive steps multiply by S within the freed
basic caps to cover singular assignments. This preserves nondivisibility
on any missed factor by squarefreeness and the small last degrees.
With only singular assignments S alone suffices.

At each step remove a missed factor and recompute on the remaining
product. After Individual, each Bridge removal has index at most 31.
Bridge leaves a product bounded by $G_0=(2300,44,14)$. Freeze the
separant there, charging singular assignments including intersections.
Drop factors with no regular assignments. Regularity persists on
subproducts containing the assigned factor. Early then leaves
$T_0=(2300,30,9)$.

Each remaining factor has its own strict regular assignment, so the
[third commutator](mca-third-quotient.md) §2 gives
$\Delta(f)\ge D+3k\ge4D$. In particular an index of at least seven
allows the Middle index corner, even if degree is only three. Two
remaining factors spend at least $8D$ and two last exponents.
Choose any triggered Middle row and repeat after each discard.
At exit there is at most one factor, with

    d ≤ h ≤ 2300,   ceil(w/3) ≤ d ≤ 20,   3 ≤ w ≤ 6.


## 2. Direct signed comparisons

Use the [complementary-minor argument](mca-separant-discriminant.md)
§4 on the regular survivor f. For a section space with the listed
outer caps, subtract the actual maxima of f in each grading to obtain
the inner caps. Write N,J,R for outer population, moment and rank,
$K,J',R'$ for the inner quantities, $M=N-K$ and $\delta=\Delta(f)$.
Multiplication by f identifies the inner space with all multiples in
the outer space. When there are fewer than M evaluation rows there
is already a proper section. Otherwise, if there is no proper section,
take M independent witness rows. The ratio of complementary minors
has degree at most $D(J-J')-K\delta$ and order at y at least

    m_y q − R(q) + R'(q−g)

for any nonnegative cutoff q, where $m_y$ counts marked rows at y and
$g=\nu_y(f)$. These are the orders of [the previous comparison](mca-shared-price.md)
§2, including $0\le g\le d+w$ by primitivity and inverse Taylor
substitution. Use $\sum_{\rm marks}g\le\delta+\gamma$ only for the
marked terms. Put $q=m+o-u g$. Since $\delta\ge\max(4,d)D$, the
following strict inequality at every site contradicts the degree
bound upon averaging, provided $0<uM\le K$.

    M[(m+o)A−uγ] + (K−uM)max(4,d)D − D(J−J') − n[R(q)−R'(q−g)] > 0.   (1)

Use $u=\lfloor K/M\rfloor$ at the upper height endpoint of the
interval, decreasing u by two for index four. Round
$u(735\max(d,4)+450)/1000$ to the nearest integer, ties up, to get o.
For index six split the heights into $[d,1150]$ and $[1151,2300]$,
using both possible last exponents. For other indices the single
interval is $[d,2300]$, with last exponent one. At $(w,d)=(5,13)$
add $t+x\le10320$ on the outside and subtract $13+r$ from that cap
inside, testing $r=0,\dots,5$. This covers its actual maximum, since
$x\le I\le5$ on f and the maximum of t is 13.

| w | d | m,H,V,W,L | Comparisons | Minimum floor after division by mM |
|---:|---|---|---:|---:|
| 3 | 14–20 | 4000,100000000,5440,2960,720 | 294 | 691280 |
| 4 | 14–20 | 4000,100000000,5440,2720,720 | 308 | 133793 |
| 5 | 13–20 | 6000,36000000,8160,3600,1080 | 550 | 6368 |
| 6 | 2–8 | 2000,4000000,2720,980,400 | 672 | 23120 |
| 6 | 9–20 | 2000,4000000,2720,1060,400 | 2064 | 15161 |

For fixed slope and contact data the unnormalized comparison is
affine in h. Only the inner scalar multiplicities vary, and its height
never truncates any admitted jet degree. This justifies endpoint
checks, including the sign checks on M and $K-uM$. It applies also
to the comparison below before minimizing over site data.

## 3. All highest-index terms through index five

It remains to cover $w=3,4$ through $d=13$ and $w=5$ through
$d=12$. Choose the smallest number j of positive-order letters
among monomials of index w. Fix any such positive-order monomial
and let $H_0(X,Z,Y_0)$ be its coefficient. Thus $j=1$ for $w=3$
because the last jet occurs, and $2\le j\le w$ otherwise.
The coefficient has zeroth-jet degree at most $d-j$ and
$\Delta(H_0)\le\delta-jD$. Let $\nu_{ab}$ denote minimum weight with
T of weight a and U of weight b over the rational function field in Z.

For every nonzero term $T^aU^s$ of the centered coefficient,
$g-a-s$ is at most the following entry, using the column w for
larger a.

| j | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 1 | 1 | | |
| 2 | 0 | 1 | 2 | 2 | 2 | 2 |
| 3 | 0 | 2 | 2 | 3 | 3 | 3 |
| 4 | 0 | 2 | 3 | 3 | 4 | 4 |
| 5 | 0 | 3 | 4 | 4 | 4 | 5 |

Here is a finite matrix proof. Group centered monomials
$T^aU^sY_1^iY_2^bY_3^\ell$ by total letters $N_0=s+i+b+\ell$
and $p_0=a+N_0-I$. Write $W'=Tw_2$, $B'=T^2C$, $J_0=T^3E$ and
$u_0=v-W'+B'-J_0$. After pulling out $T^{p_0}$ the column is
$u_0^sv^i(W')^b(B')^\ell$. Output letters and final T exponent
determine both block numbers, by subtracting the weight with
$W',B',J_0$ of weights 1,2,3. Hence cancellation respects blocks.

Set $v=1$ by homogeneity and multiply by the unit
$(1-W'+B'-J_0)^{w-N_0}$. This preserves vanishing through each weight.
Admit all columns

    (1−W'+B'−J₀)^(w−i−b−ℓ) (W')^b (B')^ℓ

with $\max(0,w-a)\le I\le w$, excluding index w with fewer than j
positive letters. The lower bound follows from nonnegative T exponent
in the input block. Dropping the other degree restrictions enlarges
the column set. If the table entry is t, through weight $w-j+t$
the coefficient rows span the selected unit rows. The verifier
expands these integer matrices, checks rank before and after adjoining
the unit rows, and repeats in the coordinates $u_0=1$. All 43 blocks
pass, with at most 16 columns. Pivots and nonzero common divisors
used in the elimination are smaller in magnitude than $10^{40}$.
Thus $g\le p_0+w-j+t=a+s+t$ for the selected term.

Taking minima gives $g\le\nu_{11}(H_0)+j$ and also

    j=1,2     g ≤ ν_21(H₀),
    j=3,4     g ≤ ν_31(H₀),   2g ≤ ν_32(H₀)+j,
    j=5       3g ≤ ν_43(H₀)+10.                                    (2)

### Local discriminant and omitted copies

Use the factorization $H_0=C_0 Q\prod_i P_i$ of
[the variance argument](mca-shared-price.md) §§3–4 over
$\mathbb F_p(Z)[X,Y_0]$. Here $C_0$ is X-content and $P_i$ takes
one copy of every primitive nonlinear factor in $Y_0$ of multiplicity
at least i, for $1\le i\le j$. Put all linear factors and remaining
copies into Q. Ignore empty layers. Write
$\lambda=\deg_{Y_0}Q$, $r_i=\deg_{Y_0}P_i$.
Then $\lambda+\sum r_i\le d-j$. Take primitive lifts over
$\mathbb F_p[Z]$. They divide the original coefficient by Gauss's
lemma and have the same weighted orders. At a site put
$c=\operatorname{ord}_T C_0$, $b=\nu_{11}(Q)\le\lambda$,
$e_i=\nu_{11}(P_i)$.

For each layer P of degree r and order e use the following extra
order z and lower bound E for the additional discriminant order.

| j | z | E | Range of z |
|---|---|---|---|
| 1,2 | $\nu_{21}-e$ | $z^2$ | $0\ldots\min(e,r-e)$ |
| 3,4 | $\nu_{31}+\nu_{32}-3e$ | $\lceil z^2/6\rceil$ | $0\ldots3\min(e,r-e)$ except 1 |
| 5 | $\nu_{43}-3e$ | $\lceil z^2/3\rceil$ | $0\ldots\min(e,3(r-e))$ |

Indeed, make the leading coefficient a local unit by a constant
binary coordinate change fixing zero, possible by primitivity and
infinitude of the coefficient field. This preserves the filtrations
and binary discriminant order. If F(t) counts roots of valuation at
least t on $(0,1]$, then $\nu_{ab}=a\int_0^{b/a}F$ for the weights
here, and $e=\int F$. Root differences give discriminant order at
least $\int F(F-1)=e(e-1)+\int(F-e)^2$. The three z values integrate
F against weights $(1,-1)$ on halves, $(3,0,-3)$ on thirds, and
$(1,1,1,-3)$ on quarters. The weights have mean zero and squared
norms 1,6,3. Apply Cauchy–Schwarz and integrality. Monotonicity of
F gives nonnegativity, while the extreme weights applied to F and
$r-F$ give the stated upper bounds. In the thirds case positive z
requires a valuation strictly between zero and one. Then both
$\nu_{31}-e$ and $\nu_{32}-2e$ are positive integers.

For $Z_0=\sum z_i$ we get $g\le b+c+\sum e_i+u$ with

    j=1,2     u=min(j,c+Z₀),
    j=3,4     u=min(j,floor((j+3c+Z₀)/3)),
    j=5       u=min(5,floor((10+c+Z₀)/3)).                           (3)

For thirds add the two bounds in (2). For quarters use the single
last bound, so that the content contributes just c to the numerator.
Linear factors have zero extra order. An omitted nonlinear copy with
positive extra already has j retained copies, each contributing at
least 1,2,1 respectively in the three cases. These saturate (3).
Thus Q needs no extra term.


### The comparison with layer credits

For each $r=2,\ldots,12$ take $i_r=1,2,2,3,4,4,5,6,7,7,8$ in order
and $\alpha_r=\min(D/(r-1),2D/(3i_r))$. At each site define

    B_y = jD + nc + Σ_i [Dr_i +
          floor(α_(r_i) (e_i(e_i−1)+E(z_i)−r_i(r_i−1)/2))].

Then $\delta-\Delta(Q)$ is at least the mean of $B_y$. Each layer
is squarefree and of degree below the characteristic. Its nonzero
binary discriminant has X-degree at most
$(r-1)(2\Delta(P_i)-rD)$ by its two homogeneities. Writing
$\Delta(P_i)=rD+x$ with $x\ge0$, the mean excess over $rD$ is thus
at most $\alpha_r(r-1)[r(D/n-1/2)+2x/n]\le x$.
The content pays for $nc$ on averaging. These multipliers are fixed
over the grid, independent of the rank slope at a particular site.

First restrict to regular assignments on which Q evaluates
nontrivially. We have $\sum_{\rm marks} b\le\Delta(Q)$ there, by
specializing the polynomial Taylor identities and counting roots.
In every remaining low-degree case take

    (m,H,V,W,L)=(4000,40000000,5440,2352,576).

Freeze $\theta=\lfloor K/M\rfloor$ at $h=2300$. At index three
use $o=\theta\lambda$ if $\lambda<5$ and $\lfloor4\theta\lambda/5\rfloor$
otherwise. At indices four and five use $\lfloor3\theta\lambda/4\rfloor$.
Put

    q=m+o−θb,   v=q−b−round(735(d−λ)/1000),    s=R'(v+1)−R'(v).

By convexity $R'(q-g)\ge R'(v)+(q-g-v)s$. The sum of the marked
terms is at least $M[(m+o)A-\theta\Delta(Q)]$. Use (3), the
average credit and $(K-M\theta)\Delta(Q)\ge(K-M\theta)D\lambda$.
A sufficient sitewise contradiction to the degree bound is

    M(m+o)A − D(J−J') + (K−Mθ)Dλ
       − n[R(q)−R'(v)−(q−v−b)s] + K B_y − ns(c+Σe_i+u) > 0.          (4)

Check every $0\le b\le\lambda$, $h=d,2300$, $0<\theta M\le K$,
$q\ge v>0$ and $0<s<K$. Content beyond j only increases this
expression, since the extra in (3) has saturated. For the remaining
minimum, use up to j layers of degrees at least two with total at
most $d-j-\lambda$, relaxing the nesting restrictions. After adding
each layer keep the least credit at each triple consisting of degree
spent, total extra and total ordinary order. Truncate the extras at
1,2,6,8,5 for j from one to five respectively, where (3) saturates.
Reducing a larger individual extra to this cap only lowers the credit.
This covers all possible layer data. For fixed data the comparison
before minimization is affine in height, as in §2.

| w | d | Minimum floors of (4)/(mM) by increasing j |
|---:|---|---|
| 3 | 1–13 | 350429 |
| 4 | 2–13 | 758614, 190855, 2642515 |
| 5 | 2–12 | 1431923, 1527629, 4255013, 1527629 |

These 4232 endpoint comparisons give a proper section on the
restricted witnesses. In §5 multiplication by Q restores the others.

## 4. The two degree budgets

Use the chain estimates of [the shared charge](mca-shared-price.md)
§5 and the [Hilbert differences](mca-hilbert-cuts.md) §2.
With $\tau=kn/A$ let $B_1=2\tau+1$, $B_2=3\tau^2+B_1$,
$C=4k^3+2B_2$. Use

    P₄(a,d,c)=3c²(2ad−d²−ac)+7c⁴/8,
    P₅(a,d,c)=[360(2ad−d²)c³−330ac⁴+85c⁵]/216,
    J(L,U)·v = C D_v D_U P₅(L+(0,0,2))/20.

For a discarded factor take v to be its actual triple. The body L
needs to fit this factor, and U bounds its proper section. Indeed
coprimality gives the two Hilbert differences with the actual first
direction even when U is larger than L. The derivative-chain cuts
apply to the assigned factor, with two boundary costs $B_2$ and
remaining open cost $4k^3$ per degree. Each body satisfies
$L_1>L_2>L_3+2$, $7L_1<k$ and $kL_1\ge n-A+1$.

Reserve $10^{30}$ for the pure scalar, chain ends and orders zero
and one. With $a=4104,d=130,c=57,v=d(2a-d)$ this exceeds

    40a + vB₁ + [3c(v−ac)+c³]B₂.

There are at most 15 third-order factors by the last exponent. Two
ends per such factor including a possible singular payment, three
lower orders and the scalar product fit in the 40 allowances.
For order two use the first-difference price
$C\nabla P_4(4104,130,57)/4$ against actual triples as in
[the pooled calculation](mca-pooled-degrees.md) §5.

Write $S=J(G_0,G_0)$. The other possible unit prices before paying
the final section are

* $J((4104,130,e),(H_e,130,55))$ for an Individual factor of index e,
  with the height in §1,
* $J((4104,130,31),(9000,217,93))$ for a Bridge removal,
* S for the frozen singular cost,
* $S+J(G_0,(30000,339,145))$ for an Early removal,
* $S+J(T_0,(400000,1834,810))$ for any Middle removal.

A frozen factor pays S once, even if discarded later. The last
section direction covers all three Middle sections. If no regular
factor remains, including an exit with only singular assignments,
put $r=0$. If a regular factor remains put $r=3$. Its index is at
least three because it contains a third derivative. Charge just
these r units at S and leave any excess at the maximum unit price.
This applies even if the restriction by Q subsequently removes
every regular witness.

The Individual index is then at most $55-r$ by additivity. In
**each coordinate** the Individual price at $55-r$ dominates all
the listed prices and the order-two price, checked for both r and
all $32\le e\le55-r$. Write it as $U_r$. All distinct discarded
triples and the excess of the remaining factor together fit
$(4104,130,55-r)$. Thus the two charges are

    ceil(10^30 + r S₃ + (4104,130,55−r)·U_r).

| Remaining regular factors | r | Ceiling |
|---|---:|---:|
| None | 0 | 153716101138635580400159368251028363640 |
| One | 3 | 136465753610674128389866122782973331311 |

## 5. The terminal section

At index six use the individual chain with $L=(2300,20,6)$ and
$U=(4000000,2720,1060)$, charging $J(L,U)\cdot L$. This covers
both possible last exponents.

At indices three through five pass to ordinary jets. The equation
is $f=S_f U_3+R_0$. On the regular graph clear the proper section
with $S_f^L$ where L now denotes the section's last exponent cap.
Multiply by the lifted Q for §3. The first polynomial is nonzero
by irreducibility and properness, the second is nonzero on the
free graph since it involves no third jet. If no assignments survive
the Q restriction, use Q alone. With b the largest d in the
corresponding row, the direction including the Q allowance is

    p*=(H+2299L+2300,V+(b−1)L+b,W+(w−3)L).

Use [the graph calculation](mca-shared-price.md) §6. For indices
three and four the separant is independent of the second derivative.
Each step with denominator $S_f^{i+1}$ adds at most
$Y=(2299,b-1,w-2)$ since the free derivative adds one index unit
and the second-jet partial saves two. The initial numerator fits
$3Y$. At index five the mixed term $U_2U_3$ requires denominator
$S_f^{2i+1}$, giving $Y=(4598,2b-2,5)$. Embed at $2Y$ for exact
dilation. The terminal cuts, fixed-scalar rank and persistence
argument there give the ceiling of $(k+4)^3D_{p^*}P_4(Y)/4$.

| w | Degree range | Ceiling |
|---:|---|---:|
| 3 | 1–13 | 145038500057827712904356292846000480 |
| 3 | 14–20 | 504063250361612450441426214886196160 |
| 4 | 2–13 | 513754636713670387431275578303939200 |
| 4 | 14–20 | 1867363142564610405102819564527155200 |
| 5 | 2–12 | 5669920058057545990447387649107909440 |
| 5 | 13–20 | 10783355478125229920347740743541652800 |
| 6 | 2–20 | 15072526825198896126308957949453188779 |

The one-factor charge plus the largest terminal cost is smaller
than the no-factor charge. Hence the total is at most
**153716101138635580400159368251028363640**, below the BLS budget
by **379086483323076028662786275873160845**. This yields the stated
safety bound.

## 6. Reproduction and proof status

```sh
python3 -B scripts/probes/probe_mca_reserved_degree.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaReservedDegree.lean
```

The [verifier](../../../scripts/probes/probe_mca_reserved_degree.py)
uses integer and rational arithmetic. It enumerates the mixed pivots
directly and uses the [lattice counts](../../../scripts/probes/probe_mca_pooled_degrees.py)
for the other ranks. The options for a partial run are
```text
--only initial
--only blocks
--only layers
--only signed
--only prices
```

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaReservedDegree.lean)
checks the reservation inequality, local weight identities, net
dimensions given the rank and population inputs, dominance across
all listed heights, terminal and aggregate prices, and the implication
for the tolerance given the two counting bounds. Deriving the geometric
and rank estimates and connecting them to the full MCA predicate remain
written work. There is no assertion of first-failure minimality.
