# Shortening inside the Taylor cuts for MCA

At length $n=2^{30}$ on **every injective evaluation grid** over a prime field
of size $p\ge P_{\rm BLS}$, the following closed error counts are safe for
the scalar MCA tolerance $2^{-128}$. In particular this applies to every
smooth prize domain at this length.

| Rate | Safe errors | Lower bound on first failure | Gain over [V4](full-prize-review.md) |
|---|---:|---:|---:|
| 1/2 | 340,291,878 | 340,291,879 | 7,368,998 |
| 1/4 | 583,491,433 | 583,491,434 | 13,066,089 |
| 1/8 | 745,437,551 | 745,437,552 | 11,434,351 |
| 1/16 | 852,680,510 | 852,680,511 | 9,625,406 |

**Evidence.** This is a written proof with [exact numerical checks](../../../scripts/probes/probe_sponsor_mca_shortened_jets.py).
The new geometric argument has not been verified in Lean. No matching failure
construction is claimed. The two smaller benchmark primes are outside the range.

## Why shorten after interpolation?

The hidden-derivative method turns every bad scalar into the initial conditions
of a differential equation. To count those initial conditions one cuts by a
received value shared by many witnesses. The hardest case for this averaging
argument is a family already agreeing on nearly $k$ common sites. Almost all
its agreements could be spent on those sites. But those same sites determine
nearly the entire message. The unknown quotient has degree below $k-h$ if
there are $h$ common sites. Reconstructing just that quotient reduces the
degree of the next cut in exactly the difficult cases. We may choose a new
quotient on **each** component, without rerunning the interpolation.

This works with the exact-support approach of
[Jeronimo](https://arxiv.org/abs/2609.05870), the single-center method of
[Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and the
[proper-cut argument](hidden-derivative-agreement-cuts.md). Theorem 4.33 of
[Hertner's December 9 preprint](https://hexagonmath.org/pdf/2612.00949v1)
uses weighted degrees to exploit the derivative-index cap and keeps both
terms in the incidence ratio. Here we recalculate the Taylor degree as a
function of that same ratio's common-site count. We also use the volume of
the whole monomial region, following the [sparse degree argument](half-sparse-gauss-window.md),
and place all singular stages in one lower-dimensional intersection. We
also exploit a trade between the two main interpolation costs. A small
multiplicity keeps the jet degree low but can produce an equation of
enormous scalar degree. A larger multiplicity can lower the scalar degree
at the expense of the jet degree. Using both equations, their common divisor
gets both small degrees. Their other solutions cost one fewer power of the
length. We derive the needed claims below independently of the preprint's numerical
estimates. We do not claim priority for these individual techniques.

## 1. A tilted interpolation count

Write $A$ for the agreement threshold, $k$ for the message dimension, and
$D=k-1$. Assume $k<A\le n$, characteristic $p>k$, and integers
$2\le W<v\le k$, $H\ge v$, $Dv<mA$. Fix arbitrary received words
$u_0,u_1$. Use monomials
$$
 Z^c X^a U_0^{b_0} U_1^{b_1} U_2^{b_2},
 \qquad t=b_0+b_1+b_2\le v,\quad j=b_1+2b_2\le W,
 \quad a+Dt<mA,\quad c+t\le H .
$$
Here $Z$ is the challenge scalar and $U_i$ represents the ordinary $i$th
derivative. Define
$$
 C_t(L)=\#\{(b_1,b_2)\in\mathbb N^2:b_1+b_2\le t,\ b_1+2b_2<L\}.
$$
The [second-order block calculation](restricted-order-two-interpolation.md)
gives the count directly. Put
$$
 \begin{aligned}
 N_t&=C_t(W+1)(mA-Dt),\\
 R_t&=\sum_{s=-W}^{m-t-1}\min\{C_t(W+1)-C_t(-s),\,
 C_t(m-t-s)-C_t(-t-s)\},\\
 S_0&=\sum_{t=0}^v (N_t-nR_t),\qquad
 S_1=\sum_{t=0}^v t(N_t-nR_t).
 \end{aligned}
$$
Empty sums are zero. If $(H+1)S_0>S_1$, there is a nonzero polynomial
$F$ in this support such that for any scalar $z$ and degree-$<k$ message $P$
agreeing with $u_0+zu_1$ at $A$ or more sites,
$$
                  F(z,X,P,P',P'')=0
$$
identically in $X$.

Indeed, at site $x$ translate $X$ by $x$ and $U_0$ by $u_0(x)+Zu_1(x)$.
The support is stable because losing one power of $U_0$ allows one more
power of $Z$. At the translated origin substitute
$$
 X=T,\quad U_0=T V-T^2 B/2+T^3 E,\quad U_1=V,\quad U_2=B.
$$
Set the coefficients modulo $T^m$ to zero with $V,B,E,Z$ independent.
These constraints suffice at any agreement by taking $V=P'(x+T)$,
$B=P''(x+T)$ and using Taylor's formula backwards to express $P(x+T)-P(x)$.

In a block of fixed $c,t,s=a-j$, the output monomials are
$Z^c T^i V^{t-b-e} B^b E^e$ with $i=s+t+b+2e$. The input constraint
$a\ge0$ gives the first count inside the minimum. The output constraint
$0\le i<m$ gives the second. For each $t$ there are $H+1-t$ scalar
exponents. Thus the source dimension exceeds the sum of the local rank
bounds by at least $(H+1)S_0-S_1$. Any nonzero solution has at least $mA$
roots counted with multiplicity after the indicated specialization, and
degree below $mA$, proving the identity.

## 2. A common degree for all jet equations

Work over $K=\mathbb F_p(X)$ and then its algebraic closure, viewing $X$
as a transcendental center. Keep differentiations in $K$ before extending
scalars. Use the affine monomial embedding of $(Z,U_0,U_1,U_2)$ given by
all monomials in
$$
 \mathcal B=\{0\le c\le H,\ b_i\ge0,\ \textstyle\sum b_i\le v,\ b_1+2b_2\le q\},
 \qquad q=W+1.
$$
It contains the coordinates themselves, so is an isomorphism onto its
closed affine image. Its projective closure has degree at most
$$
              D_* = 3 H q^2(2v-q).
$$
In fact its degree-$l$ homogeneous coordinate space has dimension at most
the number of lattice points of $l\mathcal B$, since products of $l$
monomials have exponents there, including the use of the constant monomial
for padding. Taking the leading term of the Hilbert polynomial bounds the
degree by $4!\operatorname{vol}(\mathcal B)$. Integrating $H(v-b_1-b_2)$
over the triangle $b_1+2b_2\le q$ gives the displayed value since $q\le v$.

Call a polynomial of embedding degree at most $l$ one expressible as a
polynomial of degree at most $l$ in these embedding coordinates. We use
ordinary projective Bézout on closures. A proper cut of degree $l$ on an
irreducible affine variety of degree $d$ gives components of total degree at
most $ld$. Components at infinity can only reduce the affine sum.

Suppose a collection of witnesses satisfies a differential equation $G=0$
of order $r\le2$ with $S=G_{U_r}$ nonzero at each witness. Assume $G$ has
$Z$-degree at most $H$, total jet degree at most $v$, and index at most $W$.
Each such witness gives the point $(z,P(X),P'(X),P''(X))$. Along a witness,
differentiation of a rational expression involving only jets through $r$
is given by $T/S$, where
$$
 \Delta=\partial_X+\sum_{i<r} U_{i+1}\partial_{U_i},\qquad
 J=\Delta G,\qquad T=S\Delta-J\partial_{U_r}.
$$
Here $\partial_X$ differentiates the coefficients. The polynomials $S,J$
and $S U_{i+1}$ for $i<r$ all have embedding degree at most one. For $J$
the index increases by at most one. For $S U_{i+1}$ differentiation frees
one jet factor and index $r$. Partial derivatives preserve the embedding
degree bound, by the product rule and the downward closure of the monomial
region. Hence $T$ increases that bound by at most one.

Consequently $P^{(r+l)}$ for $l\ge1$ can be written $M_l/S^{2l-1}$ at
every such witness, with $M_l$ of embedding degree at most $2l-1$. Start
at $M_1=-J$ and set
$$
 M_{l+1}=S T(M_l)-(2l-1) M_l T(S).
$$
This only asserts identities at the selected points, so the ambient
variety need not parametrize polynomial solutions.

## 3. A cut with a shorter Taylor series

On one irreducible variety take any subfamily of these witnesses, one for
each of $M$ distinct bad scalars. A bad witness includes an agreement set
of size at least $A$ on which no two degree-$<k$ messages explain the
received pair. We use its full set of agreement sites, which still lacks
such an explanation. Let $h$ count sites common to the subfamily.

If $h\ge k$, interpolate $u_0,u_1$ at any $k$ of the common sites to give
messages $P_0,P_1$. Then every message equals $P_0+zP_1$. Let $c$ be the
number of jointly explained sites of this pair. Outside them, each site
can agree for at most one scalar. Each bad witness must use at least one
outside site, and at least $A-c$ of them. Thus
$M\max(1,A-c)\le n-c$, giving $M\le n-A+1$.

Otherwise $h<k$. A site outside the common set retains at least
$M(A-h)/(n-h)$ witnesses by averaging, and misses at least one. Interpolate
the two received words at all $h$ common sites with polynomials $T_0,T_1$
of degree below $h$ (use zero at $h=0$). With $L$ the monic locator of
these sites, write
$$
                P=T_0+zT_1+L Q,\qquad \deg Q< k-h .
$$
Put $b=k-h$. The first $b$ Taylor coefficients of $Q$ at the center $X$
are linear combinations over $K$ of $1,z,P,P',\ldots,P^{(b-1)}$ by
division by $L$, whose value there is a nonzero element of $K$. These
coefficients recover $Q$ at the selected outside site exactly, as $p>k$.
Clear $S^{\max(0,2(b-1-r)-1)}$ in the received-site equation. The preceding
degree estimates show that it has embedding degree at most $2b$, including
the affine received term. Nonvanishing of $S$ ensures that the missed point
certifies a proper cut.

In particular the degree cost times the loss in witness count is at most
$$
  2(k-h)\frac{n-h}{A-h}\le \theta:=\frac{2kn}{A}.
$$
Indeed $(k-h)/(A-h)\le k/A$. The expression on the left decreases as $h$
grows. The old single degree $2k$ would instead have caused the bound to
grow with $h$.

Set $T_* = \max(n-A+1,\theta)$. On an irreducible variety of degree $d$
and dimension $s\ge1$, the witness count is at most
$d T_* \theta^{s-1}$. For dimension zero the bound is $d$. Induct on $s$,
stopping at the common-site bound when $h\ge k$. Otherwise apply the
proper cut, sum the bounds on the resulting components, and multiply by
$(n-h)/(A-h)$. The quotient and cut are chosen afresh on each component.
The same bounds sum over a reducible cover with the corresponding total
degree and upper dimension.

## 4. Paying for singularities

Factor $F$ over $K$ in the four variables. Factors in $K[Z]$ alone
contribute at most $H$ scalar values. For each $r=0,1,2$ form $F_r$ as
the product of the **distinct** irreducible factors of actual order $r$,
omitting empty products. Every remaining witness vanishes on one such
product. Each product satisfies the original three degree bounds in $Z$,
total jets and index, by additivity of (weighted) degree. Each $F_r$ is
coprime to $\partial_{U_r}F_r$, since its distinct factors all depend on
$U_r$ and have positive degree in that variable below $p$.

Set the unused jets above $r$ to zero, retaining $Z$ and all jets through
$r$. This keeps the points distinct and sectioning by these coordinate
hyperplanes gives degree at most $D_*$. Cutting further by $F_r$ gives
dimension $r+1$ and degree at most $D_*$. Its regular part therefore
costs at most $D_* T_* \theta^r$. All its singular witnesses lie in the
additional proper cut by $\partial_{U_r}F_r$, of dimension at most $r$
and degree at most $D_*$. Coprimality over $K$ gives this dimension bound
also after scalar extension.

To reconstruct a singular witness, successively differentiate the current
equation in its highest active jet until either its separant is nonzero at
the witness, or only a nonzero polynomial in $Z$ remains. The next equation
holds whenever the current separant vanishes. All derivatives preserve the
degree bounds and each step lowers total jet degree. There are at most $v$
additional regular stages per product, all carried by the same first singular
cut. Even when the effective order decreases, the formula in section 2 only
uses the lower jets and still works in the original ambient space. The
terminal polynomial costs at most $H$ scalars per product.

Adding, the three regular costs are bounded by
$D_* T_* (\theta^2+\theta+1)$ and the additional regular costs by
$D_* v(T_*\theta+T_*+1)$. Since $\theta\ge v$ and $T_*\ge\theta$, a
uniform bound on the number of bad scalars is therefore
$$
             4H + D_* T_* \theta (\theta+v+3).
$$
This argument pays a cubic power of the length for only one stage. The
lower-dimensional singular cut is essential to that saving.

## 5. Intermediate bounds with one equation

The single-equation closed safety counts are 339,232,109, 582,020,940,
744,143,853 and 851,488,061 in descending rate order.

Take the following data. The last column is the positive difference
$(H+1)S_0-S_1$ in section 1.

| Rate | $A$ | $m$ | $W$ | $v$ | $H$ | $D_*$ | Difference |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 734509715 | 151 | 65 | 206 | 8812 | 39843704736 | 254788673695 |
| 1/4 | 491720884 | 137 | 85 | 250 | 10411 | 95633696952 | 427976829376 |
| 1/8 | 329597971 | 131 | 99 | 321 | 14170 | 230404200000 | 5331551868 |
| 1/16 | 222253763 | 121 | 107 | 399 | 17826 | 430399500480 | 1052326164338 |

Running `python3 scripts/probes/probe_sponsor_mca_shortened_jets.py`
checks the hypotheses and the rational inequality of section 4 against
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$
without floating point. The bound is independent of both received words.
Dividing by the field size therefore gives the claimed worst-case MCA
safety for these intermediate counts.

## 6. Using different equations for different degree bounds

There are four improvements to the calculation.

**A smaller block cover.** In section 1 the substitution $U_2=B$ implies
that a column of exponent $b_2\ge l$ can contribute only to rows of
$B$-exponent $b\ge l$. For each block separately we may therefore cover
columns with $b_2<l$ and rows with $b\ge l$. Subtracting $l$ from the
relevant exponent leaves the following upper bound on the block rank,
valid for every $0\le l\le t$:
$$
 \begin{aligned}
 & C_t(W+1)-C_t(-s) \\
 &\quad - C_{t-l}(W+1-2l)+C_{t-l}(-s-2l) \\
 &\quad + C_{t-l}(m-t-s-l)-C_{t-l}(-t-s-l).
 \end{aligned}
$$
Use the minimum of this quantity and both counts from section 1. The
verifier's `split_rank` chooses one $l$ per negative-$s$ block at a
breakpoint of the column and row counts. Optimality is irrelevant to the
inequality. This is a one-step upper bound in the spirit of the block
eliminations in [Hertner, section 4](https://hexagonmath.org/pdf/2612.00949v1).
We have no need for a lower bound on the rank.

**A quadratic kernel inside the block.** The following refinement uses
the quadratic relation from [Hertner, page 10](https://hexagonmath.org/pdf/2612.00949v1).
Here it suffices to count an explicit subspace, with no assumption
that a given elimination procedure finds the entire kernel.

In a fixed $(t,s)$ block put $a=-s$, $c=m-t-s$. Strip the common
$T^{s+t}$ in the Laurent polynomial ring and rescale the second
derivative variable by $1/2$. The homogeneous variables $(u,v,w)$
then map to
$$
               (V-B+E,V,B)
$$
where the output weights on $(V,B,E)$ are $(0,1,2)$. The omitted
powers of $T$ are recovered by these weights. In detail an input
$u^{b_0}v^{b_1}w^{b_2}$ carries $T^{s+b_1+2b_2}$ before substitution.
Using $u\mapsto T(V-TB+T^2E)$ gives the claimed common factor.
The input index uses weights $(0,1,2)$ on $(u,v,w)$ and must be in
$[a,W]$. The kernel condition is that every output term have weight
at least $c$.

The quadratic $Q=u(v+w)-v^2$ has input indices one and two. Its
image $-B^2+E(V+B)$ starts in weight two. The variable $w$ has input
index two and output weight one. Consider multiples $w^iQ^j R$ with
$R$ homogeneous of degree $d=t-i-2j$. Restrict its input indices to
$[a-2i-j,W-2i-2j]$. Require its output to begin in weight at least
$c-i-2j$. Multiplication by $w^iQ^j$ is injective. Hence the block
nullity is at least
$$
 \max\big(0, C_d(W-2i-2j+1)-C_d(a-2i-j)-C_d(c-i-2j)\big).
$$
Use zero for negative degree or an empty index interval. The last
term bounds the number of linear conditions on $R$. Subtract this
lower bound from the unrestricted block column count and take the
minimum with the preceding rank bounds. A global degree cutoff in
$X$ can only delete columns, so always use the unrestricted column
count in this subtraction.

For $s<0$ use $j=\max(0,a+2c-2W-2)$ and try both $i=0$ and
$i=\max(0,2a+c-2W-2)$. These approximate maximizers come from
replacing $C_d(x)$ by $(x+1)^2/4$ in the range $0<x\le d+1$.
The verifier uses the actual counts everywhere. It also checks the
bounds by Gaussian elimination modulo 65,537 for negative shifts
in the small test range. Fourteen blocks strictly improve over
the preceding cover there. Combining this refinement with the
shortened cuts and the separate profiles below improves the safety
counts by 308,114, 449,438, 255,163 and 78,818 errors respectively.

**Exact local ranks.** The [line and conic recurrence](mca-line-conic-rank.md)
computes the unrestricted block rank by removing forced factors until
the conditions are independent. It proves the two trial multiplicities
suffice for the tested half-rate and quarter-rate production profiles.
Using the exact ranks in place of the two trials saves a further 18,244
errors at rate $1/8$ and 59,660 at rate $1/16$. The final profile table
uses this last calculation. The independent matrix check now verifies
equality on all 9,120 small blocks.

**More than one equation.** Use several profiles $i$ at the same $A$ with
nonzero interpolants $F_i$ from section 1 using this smaller cover. Write
$G=\gcd_i F_i$ over $K$ and $E_i=F_i/G$. Let $(W_-,v_-,H_-)$ be the
coordinatewise minima of their three bounds and $(W_+,v_+,H_+)$ the
coordinatewise maxima. Number the profiles so that $v_1=v_-$. Denote the
degree function in section 2 by
$$
 D(W,v,H)=3H(W+1)^2(2v-W-1),\qquad D_\pm=D(W_\pm,v_\pm,H_\pm).
$$
The inequalities $W_\pm+1\le v_\pm$ hold. By additivity of each of
the three degrees, $G$ meets all three minimum bounds simultaneously.
Section 4 thus bounds the number of bad witnesses lying on $G$ by
$$
       4H_- + D_- T_*\theta(\theta+v_-+3).
$$
When $G$ is constant this part contributes zero.

Every other witness lies on every $E_i$. If $E_1$ is constant there are
none. Otherwise a $K$-linear combination of the $E_i$ is coprime to
$E_1$. Indeed, for each irreducible divisor of $E_1$ the combinations
divisible by it form a proper linear subspace, as the $E_i$ have no
nonconstant common divisor. Finitely many proper subspaces cannot exhaust
the space over the infinite field $K$. Use the larger monomial embedding
$(W_+,v_+,H_+)$ on the original four coordinates. Both $E_1$ and the
combination are linear cuts there and their intersection has dimension at
most two and degree at most $D_+$. If the combination is a nonzero
constant the intersection is empty.

Run the separant chain starting at $E_1$, keeping the actual higher jet
coordinates even when the order drops. Each regular stage uses section 3
on that same two-dimensional intersection. The initial total jet degree is
at most $v_-$, so allowing $v_-+1$ regular stages and one terminal equation
gives a residual bound of
$$
                    H_1 + (v_-+1)D_+ T_*\theta .
$$
The argument uses only selected points and does not require independent
interpolation matrices, squarefreeness of a chosen interpolant, or that
any one profile realize all three minimum bounds.

The following profiles are in the order used by the verifier, shown as
$(m,W,v,H)$. Each row has its own common threshold $A$.

| Rate | $A$ | Profiles |
|---|---:|---|
| 1/2 | 733449946 | (149,65,203,39389142), (297,133,405,8887) |
| 1/4 | 490250391 | (136,85,248,52933793), (269,171,491,10330) |
| 1/8 | 328304273 | (132,102,320,849079), (133,100,325,435963), (258,201,631,13802) |
| 1/16 | 221061314 | (121,113,396,5973088), (123,111,405,465763), (237,223,780,16588) |

The same [integer verifier](../../../scripts/probes/probe_sponsor_mca_shortened_jets.py)
checks all ten strict rank inequalities and compares the sum of the common
and residual bounds to the BLS budget **before rounding**. This gives the
four safety counts at the top of the note. In particular even the large
scalar height 52,933,793 at quarter rate occurs only in the lower-dimensional
charge. The proof gives no matching lower bound on the number of bad scalars
one step later.
