# A squarefree annihilator for the nonjoint MCA checks

[Issue #4780](https://github.com/SlopDotCash/proximityprize/issues/4780) has an affirmative
answer for scalar lines on any injective grid. The degree counts distinct bad labels
exactly, even when there are extra hits or a persistent family of joint explanations.
There are two finite ways to compute it. The first uses only univariate linear factors
and $k$-site interpolation. The second gives an exact presentation over $F[z]$ with a
proved message-degree cutoff and explicit certificate bounds. Both incur exponential
cost at the production parameters.

The polynomial-ring result and the truncation proof below are **written**.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/LocatorLabelDegree.lean)
proves the diagonal annihilator criterion and the equivalences with the simultaneous
rank test and the first-failure search. The
[exact probe](../../../scripts/probes/probe_locator_label_degree.py) checks finite examples.
No unrestricted MCA endpoint changes.

## The module and its distinguished checks

Let $D$ be $n$ distinct elements of a field $F$, $0\le k<A\le n$, $e=n-A$,
$P=\prod_{x\in D}(X-x)$ and $V=F[X]_{\le e}$. For two words $u,v$ put
$y=u+zv$, $f_t=\sum_{i<k}t_i X^i$, $S=F[z]$, $R=S[t_0,\ldots,t_{k-1}]$.
Write $\lambda_x\in V^*$ for evaluation and $H_x=f_t(x)-y(x)$. Set
$$
 M=(R\otimes_F V^*)/\langle H_x\lambda_x:x\in D\rangle_R,\qquad
 \sigma_j(w)=\sum_{x\in D}x^jw(x)\lambda_x/P'(x)\quad(0\le j<A-k).
$$
Let $N$ be the **$S$-span** of $\tau_j=\sigma_j(v)$ in $M$. A bad label $\alpha$
has a set of at least $A$ hits of one message for $u+\alpha v$ admitting no pair
of messages for $(u,v)$. Write $B$ for these labels. Then
$$
                     \operatorname{Ann}_S N=(g),\qquad
             g=\prod_{\alpha\in B}(z-\alpha).
$$
For $B=\varnothing$ this says $N=0$. It does not require $M=0$.

**Dual checks.** For a polynomial $f$ of degree below $k$, $\sigma_j(f)=0$
already in the free module. Pair with $L\in V$ and take the coefficient of
$X^{n-1}$ in the Lagrange interpolation of $X^jfL$, of degree at most $n-2$.
The same proof works over any coefficient algebra. The defining relations thus
give $\sigma_j(u)+z\tau_j=0$ in $M$. On a set $E$ of exactly $A$ hits use
$L_E=\prod_{x\notin E}(X-x)$. The pairing with $\sigma_j(w)$ is exactly
$\sum_{x\in E}x^jw(x)/P_E'(x)$, where $P_E$ is the product on $E$.
The $A-k$ rows are independent by Vandermonde and vanish on the dimension-$k$
evaluation code. Consequently their common kernel is precisely that code.

**Every factor is needed.** On a witness set $v$ cannot be represented by a
message, since subtraction would give a joint explanation. Take $k$ anchors
and one site contradicting their interpolant for $v$, then fill to $A$ hits.
For $k=0$ the interpolant is zero. At $z=\alpha$ and the witnessing message
$t$, pairing with $L_E$ kills every defining relation. Some $\tau_j$ pairs
nontrivially by the dual check. Thus every annihilator vanishes at $\alpha$,
forcing divisibility by $g$.

**Sufficiency without geometric descent assumptions.** Localize $R$ at any
maximal ideal, and take residues in its residue field $K$. Write $\beta$ for
the residue of $z$ and $E$ for the sites where $H_x$ has zero residue.
Outside $E$ the coefficient is a unit and $\lambda_x$ is zero in the localized
module. If $|E|<A$, at least $e+1$ such evaluations span $V^*$, so the
localized module vanishes.

Otherwise interpolate $u,v$ over $F$ at $k$ anchors in $E$, obtaining $a,b$.
Uniqueness over $K$ gives $u+\beta v=a+\beta b$ throughout $E$. If $v=b$ on
$E$, every $\tau_j$ vanishes locally by the dual identities. Otherwise a site
of discrepancy forces $\beta=(a(x)-u(x))/(v(x)-b(x))\in F$, a bad label.
Now $u+\beta v$ agrees on $E$ with the actual $F$-message $a+\beta b$.
Hence $\sigma_j(u)+\beta\tau_j=0$ **in the localization itself**, because
the coefficients on $E$ agree over $F$ and the remaining evaluations are
zero. Subtraction gives $(z-\beta)\tau_j=0$ there. In every case $g\tau_j$
vanishes locally. A nonzero element would have a proper $R$-annihilator
contained in some maximal ideal and would remain nonzero there. This proves
the result, including squarefreeness, without assuming the entire module reduced.

For example let $u=0$ and let $v$ vanish at $A$ sites but be nonzero elsewhere.
At zero all sites agree with zero and the pair has no joint fit on the whole
grid. At every nonzero label a fit implies one for $v$. Thus $g=z$.
Specializing the message to zero and pairing with the locator of the fixed
$A$ zero sites gives a surjection $M\to S$. Here $\operatorname{Ann}_S M=0$.

## Compression and the rank baseline

Restrict $(z,t)$ to an affine flat by quotienting by its affine equations,
and restrict locators to a subspace $W\le V$ by quotienting by $W^\perp$.
The compressed module is a quotient. Its check annihilator contains $(g)$,
so the new monic generator **divides** $g$. Each retained witness with point
on the flat and locator in $W$ still gives its factor by evaluation.
One such witness per bad label suffices for equality. If some labels are
omitted only these divisibilities follow in general. For instance in the
persistent example the zero locator space loses the factor, whereas fixing
the message at zero retains it.

Choose one marked witness per label, with affine dimensions $r$ for
$(\alpha_i,f_i)$ and $s$ for $L_i$. For at least two labels put
$w_i=u+\alpha_i v-f_i$. Each $w_i$ is nonzero, since a globally decoded
label together with a second label would jointly explain the second mark.
For $j\ne i$ the crossed product $w_j L_i$ cannot vanish on the grid for the
same reason. The residuals span dimension at most $r+1$. Starting with that
span, cut by coordinates where $L_i$ and a remaining competitor are both
nonzero. Each cut retains $w_i$ and removes at least one dimension. The
product of at most $r$ selected locator coordinates is nonzero at $L_i$ and
zero at every other locator. As in [shared-label separation](shared-locator-rank.md),
interpolating all these diagonal functions on the affine locator span gives
$|B|\le\binom{r+s}{r}$. The empty and singleton cases are immediate.

## A smaller elimination on each affine head

Fix $f_t=a+zb$. At the $c$ common sites where $(u,v)=(a,b)$ there is no
relation. A nonzero constant discrepancy kills its evaluation. The remaining
sites split by the root $\alpha$ of their affine discrepancy, in disjoint
groups of sizes $d_\alpha$. The check generator on this head is
$$
             g_{a,b}=\prod_{\alpha:\ c+d_\alpha\ge A,\ d_\alpha>0}(z-\alpha)
$$
when the head has at least $k$ common sites. Indeed at a root outside the
displayed set either every discrepant site is killed locally or the misses
span $V^*$. At a listed root the local subtraction above kills the checks
by one factor, and the $k$ common sites plus one discrepant site give a
nonjoint mark. This argument permits $c\ge A$. Without $k$ common sites
the same product is an upper bound by divisibility, since the mark may
admit a different joint explanation. For any head
$$
   \deg g_{a,b}\le \left\lfloor\frac{n-c}{\max(1,A-c)}\right\rfloor\le e+1.
$$
Taking $A-1$ common sites and distinct private roots elsewhere attains the
bound for a fixed head.

For every $k$-set $T$, interpolate both words there to get a head. Every
bad label occurs on all $\binom A k$ charts of any one nonjoint mark.
Conversely every chart factor is bad. Thus $g$ is the **lcm** of the
chart generators, and $\deg g\le\lfloor\sum_T\deg g_T/\binom A k\rfloor$.
This is a univariate elimination using $\binom n k$ charts instead of
$\binom n A$ tests. It is an alternative formulation of anchor counting,
not a uniform improvement on existing packing bounds.

## Exact finite presentation and a stopping rule

The [successive-degree question](https://github.com/SlopDotCash/proximityprize/issues/4779)
suggests keeping the leading contraction and the preceding received-word block
together. Here is a finite presentation that accounts for **every** continuation.
Assume $k\ge1$. For $k=0$ the original presentation is already over $S$.

**Leading terms.** Choose $h=k+e$ base sites $Y\subset D$ and first impose
only their relations. At homogeneous message degree $d$ the leading relations
are the multiples of $f_t(x)\lambda_x$ by all degree-$(d-1)$ monomials.
Use orbit coordinates in the dual of the monomial basis, with no division by
factorials. An element of the annihilator of these leading relations is a
polynomial $Q(X_1,\ldots,X_d,L)$ symmetric in the $X_i$, of individual
$X_i$-degree below $k$ and $L$-degree at most $e$. Pairing a monomial times
the row at $x$ reads the corresponding coefficient in
$Q(X_1,\ldots,X_{d-1},x,x)$.

For $d>0$ this last polynomial has degree at most $k-1+e<h$ in $x$ and
vanishes at every base site. Thus each $L-X_i$ divides $Q$. These prime
factors are distinct, so their product divides it. Conversely every such
multiple works. The quotient is symmetric, with individual degrees below
$k-1$ and $L$-degree at most $e-d$. The number of basis elements surviving
in degree $d$ is therefore
$$
 b_0=e+1,\qquad b_d=(e+1-d)\binom{k+d-2}{d}\quad(1\le d\le e),
 \qquad b_d=0\quad(d>e).
$$
In particular the full degree-$e+1$ block is surjective. Summing the
dimensions by the hockey-stick identity gives $N_0=\binom{k+e}{k}$.
Choose monomial representatives of a complement at each degree. Reduce
a leading relation by replacing $f_t(x)\lambda_x$ with $y(x)\lambda_x$.
Each reduction drops message degree and increases $z$-degree by at most
the drop. Thus the chosen $N_0$ elements generate over $S$.

**Why the base has no hidden lower-degree relations.** First replace $y(x)$
on the base by independent variables $Y_x$. The same reductions give a
surjection from a free module of rank $N_0$ over $F[Y_x:x\in Y]$. Over its
fraction field the interpolants of the generic values on the $k$-subsets
$T$ of $Y$ are all distinct. Indeed a site in one subset only supplies a
new independent variable. For each interpolant evaluate the message there
and pair with the degree-$e$ locator of $Y\setminus T$. This kills the base
relations. The resulting $N_0$ functionals are independent since polynomials
in the message coordinates separate the finitely many distinct points
(take products of separating affine coordinates), and each locator is
nonzero. The surjection is an isomorphism over the fraction field. Its kernel
over the polynomial ring must be zero because it is a submodule of a free
module over a domain. Specialization to $Y_x=u(x)+zv(x)$ preserves this
isomorphism and the cokernel presentation. No genericity of $u,v$ is needed.

**Closing all higher relations.** In the base quotient every product of
$e+1$ distinct $H_x$ from $Y$ kills the whole module, since the corresponding
evaluations form a basis. The top forms of these products span all homogeneous
message polynomials of degree $e+1$. Indeed for each complementary
$(k-1)$-set $J$ evaluate the products of leading forms at the coefficient
vector of $\prod_{x\in J}(X-x)$. This gives a nonsingular diagonal matrix,
and there are $\binom{k+e}{e+1}$ such products, the required dimension.
Consequently every scalar multiplier of an extra relation reduces to
message degree at most $e$, again trading each lost degree for at most one
degree in $z$.

Make a matrix $C(z)$ with the $N_0$ base representatives as rows. Its columns
are the reduced $t^\nu H_x\lambda_x$ for $x\notin Y,\ |\nu|\le e$.
The preceding argument proves that its cokernel **is** $M$ over $S$.
It has $(A-k)N_0$ columns. The entry in a row of degree $d$ has degree at
most $|\nu|+1-d$ in $z$ (zero for a negative bound). No message degree
above $e+1$ is needed. For compression add columns for each flat equation
times each base representative, and for each basis row of $W^\perp$ times
$t^\nu$, $|\nu|\le e$. These generate all the extra relations by the same
argument, with entry degrees at most $D_0=e+1$.

**Effective degree bounds.** Write $r_0$ for the rank over $F(z)$. Every
nonzero maximal-rank minor $\Delta$ kills the torsion of the cokernel.
Indeed a torsion representative lies in the rational column space, so
Cramer's rule on the chosen rows and columns expresses $\Delta$ times it
in the polynomial column span. Thus $g\mid\Delta$, giving
$\deg g\le r_0D_0$. The empty minor is one. For the exact check, solve
$C x=p\tau_j$ for each check in the base basis. For $r_0>0$ reduce each
nonpivot coefficient modulo $\Delta$, using the polynomial relation
expressing $\Delta$ times that column through the pivot columns.
The remaining right side has degree at most
$\max(\deg p,D_0+\deg\Delta)$, since the checks have constant coordinates.
Cramer's rule bounds the pivot coefficients by this number plus
$(r_0-1)D_0$. Thus testing monic $p$ through degree $r_0D_0$ needs only
linear systems with coefficient unknowns of degree at most $2r_0D_0$.
Lifting a reduced column to the original relations adds at most $e+1$
to that degree by the reduction rule. This is a finite stopping rule even
in the presence of free summands. Computing module length instead of the
common annihilator could charge several copies of the same root.

**Scaling obstruction.** For the cubic benchmark the presentation is
$495\times1980$ over $F[z]$, before rank reduction. For $A=k+1$ the
homogeneous quotient at $u=v=0$ still has $N_0$ independent generators
because the additional leading rows vanish on exactly the same diagonal
kernel. This also holds for all larger $A$ with the same $k,e$.
Thus this presentation can retain all $\binom{k+e}{k}$ dimensions even when
the checks vanish. At $k=2^{29}$ and $e=344{,}569{,}193$ it allocates at least
$2^e$ rows by $\binom{k+e}{e}\ge\binom{2e}{e}\ge2^e$. The chart method would
visit $\binom{2^{30}}{2^{29}}$ anchors. Neither calculation is a practical
production test. This obstruction concerns these algorithms, not all possible
ways of computing the distinguished annihilator.

## Width, examples and reproduction

For a width-$m$ witness, $m>0$, choose one nonjoint support per bad scalar.
As in the [mixed-order argument](mca-mixed-orders.md), linear combinations
of the $m$ rows preserve every chosen folded fit. For each chosen support,
the combinations making the two rows jointly explainable form a linear
subspace, proper since some individual row pair fails there. Over a field of
size $q$ there are at most $q$ chosen scalars. The union covers at most
$1+q(q^{m-1}-1)<q^m$ coefficient vectors, counting zero once. Over an infinite
field any finite selection likewise avoids the proper subspaces. Take such a
combination **before** choosing exact $A$-marks. Conversely embed a scalar
witness in one row and pad with zeros. This transfers worst-case finite counts
at positive width. List safety alone gives no such implication.

Run the following at the repository root.

~~~sh
python3 -B scripts/probes/probe_locator_label_degree.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LocatorLabelDegree.lean
~~~

The direct calculation solves the $A-k$ dual interpolation equations on
each $A$-set. Independently the chart calculation interpolates only at
$k$ anchors, groups the linear factors in the remaining presentation,
and verifies a nonzero original locator check for every retained group.
The two monic polynomials agree coefficient by coefficient.

For $k=2,A=3$, the second divided difference of $X^2+zX^3$ on $a,b,c$
is $1+z(a+b+c)$. A zero sum gives no label. Otherwise $X^3$ has nonzero
second divided difference, so the mark is nonjoint. On $\mu_8$ sums of
three distinct roots include all single roots by adding an opposite pair.
Thus the triple-sum set is the weight-one and weight-three spectrum of
[the order-eight result](../../../ArkLib/Research/ProximityGap/Frontier/_G330SpectrumExactBoundary.lean).
For primes congruent to one modulo eight other than 17, injectivity
also excludes zero since a signed datum and its negative are distinct.
Thus there are 40 labels in every such field, with three choices of the
cancelling pair for each of eight single roots and one triple for each
remaining datum. The direct check at 17 also excludes a zero sum.

| Prime | Triple degree on 8 sites | Supports per label on 8 sites | Triple degree on 16 sites |
|---|---:|---|---:|
| 17 | 16 | 8 labels with 3, 8 with 4 | 16 |
| 97 | 40 | 32 labels with 1, 8 with 3 | 96 |
| 65537, P1, P2, BLS | 40 | 32 labels with 1, 8 with 3 | 464 |

All six fields give degree one for the persistent example and zero for
$u=X^2,v=0$ on both grids. On eight sites the leading block dimensions for
$k=2,e=5$ are $(6,5,4,3,2,1,0)$. The probe independently checks them by
elimination, then projects the two adjacent blocks at $z=0,y=X^2$,
obtaining $(5,4,3,2,1,0)$ through degree five. These are one-step dimensions,
not a truncation claim for fixed-word lists.

On the [two-outside-decoder example](sixteen-cubic-double-extra.md) at
65537, P1, P2 and BLS, an affine chart avoiding a label at infinity gives
**29** simple labels with one marked support apiece. The calculation visits
1,820 charts instead of 12,870 eight-subsets. The sum of the chart degrees
divided by 70 is 29. Here $(r,s)=(5,8)$ and the shared-label ceiling is
1,287. This computes one received line, leaving unchanged the
[29–67 bounds under the stated characteristic guard](sixteen-cubic-joint-matchings.md)
for the maximum over all lines.
