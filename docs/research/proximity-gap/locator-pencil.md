# Counting MCA witnesses on the locator pencil

For [#4780](https://github.com/SlopDotCash/proximityprize/issues/4780), the
degree of the [nonjoint check annihilator](locator-annihilator.md) admits
a joint bound using the rank of a matrix pencil. The argument below is a
written proof. The [exact replay](../../../scripts/probes/probe_locator_pencil.py)
checks two kinds of rank drops, the sixteen-site example and the budget
comparisons.

## One mark for each distinct label

Let $1\le k<A\le n$ on any injective grid over a field. For each of $M\ge2$
distinct finite bad scalars $z_i$ choose a polynomial $f_i$ of degree below
$k$ fitting $u+z_i v$ on a set $S_i$ of exactly $A$ sites where $v$ does
not fit. This marking is possible by retaining $k$ anchors and one
discrepancy. Put $L_i=\prod_{x\notin S_i}(X-x)$, and write
$$
 r=\operatorname{affdim}\{(z_i,f_i)\},\quad
 V=\langle L_i\rangle,\quad m=\dim V .
$$
In particular $1\le r\le k+1$, and the monic locators have affine
dimension $m-1$. Let $P$ be the grid vanisher. On $V$ use the linear maps
$$
 T_w(L)=\left(\sum_x \frac{x^a w_x L(x)}{P'(x)}\right)_{0\le a<A-k},
 \qquad Q(z)=T_u+zT_v.
$$
As in the [locator dimension argument](mca-locator-dimension.md#a-necessary-excess-of-locator-rank-over-syndrome-rank),
$Q(z_i)L_i=0$ and $B_i=T_v(L_i)\ne0$. The checks restricted to a mark
are the dual Vandermonde equations for interpolation there. Since
$Q(z)L_i=(z-z_i)B_i$, the generic rank $b$ equals
$\dim\langle B_i\rangle$, with $1\le b\le\min(m,A-k)$. Set $j=m-b$.

**Bound.** For every such choice,
$$
 M\ \le\ H(r,j,b)=
 \binom{r+j-1}{r}+b\binom{r+j-1}{r-1}.                       \tag{1}
$$
Here and below, an out-of-range lower index gives zero. At $j=0$ this
just says $M\le b$. At fixed $r,m$ the right side consists of the first
two terms of the Vandermonde expansion of $\binom{r+m-1}{r}$, the
[shared-label bound](shared-locator-rank.md). It is strictly smaller for
$r,b\ge2$. It also applies to the number of projective directions on
choosing an affine chart over extended constants avoiding the finitely
many labels when placing the point at infinity. Compute the dimensions in the chosen chart.
For positive interleaving width pack by independent powers of a
transcendental as in the [annihilator argument](locator-annihilator.md).
This preserves each selected discrepancy, mark and label. Apply the
formula to the packed scalar data.

## Rank drops and a minimal basis

Work over algebraically closed constants, which preserves the ranks.
At $z_i$, the rank of $Q$ is the rank of all $B_l$ other than $B_i$.
Consequently each drop has size one and corresponds to an indispensable
column $B_i$. There are no other drops at finite scalars, or at infinity
where the matrix is $T_v$. Denote the number of drops by $D$. The
indispensable columns give $D$ independent directions modulo all the
others. Applying $T_v$ shows the same property for the corresponding
$L_i$. Thus the regular locators span a space of dimension $m-D$.

If $j=0$, every chosen scalar forces a rank drop, so $M=D\le b$.
Otherwise take a basis of the kernel over the rational function field
in $z$ consisting of polynomial vectors $W_1,\ldots,W_j$ with minimal
total degree $\delta=\sum e_a$, where $e_a=\deg W_a$. Such a basis
exists by clearing denominators and minimizing a nonnegative integer.

* Its leading coefficient vectors are independent. In a dependence,
  multiply the participating columns by powers of $z$ bringing them to
  the largest participating degree. Replace one column of that largest
  degree by the resulting combination. This is an invertible change over
  the rational function field and strictly lowers the total degree.
* Its evaluations at every finite scalar $\alpha$ are independent. If
  a constant linear combination vanishes there, divide it by $z-\alpha$
  and again replace a participating column of largest degree. This gives
  the same contradiction.

Consequently the exterior product of the $W_a$ has degree $\delta$ and
its polynomial coordinates have gcd one. Choose $b$ generically
independent rows of $Q$. Their signed complementary maximal minors give
a nonzero vector of polynomials of degree at most $b$ in the same exterior
line. Indeed each chosen row kills that vector by contraction, by determinant
expansion with a repeated row, and the common kernel has dimension $j$.
The scalar of proportionality is polynomial by the gcd property.
It vanishes at every drop, so $\delta+D\le b$.

At regular scalars the $W_a$ span the entire specialized kernel. Thus the
$j+\delta$ coefficient vectors of all $W_a$ span at least the space of
the regular locators. This gives $j+\delta\ge m-D$ and proves
$$
 \delta=b-D .
$$
In particular those coefficient vectors are independent. This equality
uses the actual span of the selected locators.

## Restricting the separating products

For each $i$, the affine equations $u_x+zv_x=f(x)$ on $S_i$ cut out
precisely $(z_i,f_i)$. A different scalar would fit $v$ by subtraction,
and a fixed scalar determines the polynomial by interpolation. Thus
$r$ of these equations already isolate that point on the chosen affine
span. The product of the corresponding $r$ evaluations on $V$ is nonzero
on $L_i$ and zero on every other $L_l$. This gives $M$ independent tests,
one for each label, in homogeneous degree $r$.

To bound the rank on the regular labels, substitute
$L=\sum_a c_a W_a(z)$ into these degree-$r$ forms. For every monomial
$c^\nu$ of degree $r$, its coefficient has degree at most
$\sum_a\nu_a e_a$ in $z$. Summing these dimensions gives
$$
 \sum_{|\nu|=r}\left(1+\sum_a\nu_a e_a\right)
 =\binom{r+j-1}{r}+\delta\binom{r+j-1}{r-1}.
$$
Indeed $\sum_{|\nu|=r}\nu_a=\binom{r+j-1}{r-1}$ for each $a$, by
summing the counts with $\nu_a\ge t$ over $t\ge1$. This dimension is
exact on the entire parametrized family. Independence of the coefficient
vectors gives linear forms extracting each $c_a z^q$ for $0\le q\le e_a$.
Products of these realize all the stated monomials. Restriction to the
actual marked locators can reduce the dimension further.

Adding the exceptional labels gives the refined bound
$$
 M\le D+H(r,j,b-D)\le H(r,j,b).
$$
One can recompute $r$ on the regular subfamily in the first inequality
when at least two regular labels remain. The same separation argument
there only needs the affine span of that subfamily. With one regular
label its count is simply one. This proves (1) and hence bounds the
degree of the squarefree annihilator by taking every bad scalar.

The calculation counts **distinct labels**. A dropped rank may carry
many decoders at one scalar. Charging that scalar one unit in a sum over
all decoder pairs would require a separate argument.

## Quotient by the actual message products

There is a stronger test when the chosen pairs span a proper affine
flat. Pick two of them and write their interpolating line in pair
space as $(z,a+zh)$. Let $U$ be the span of $f_i-a-z_i h$, so
$\dim U=r-1$. Indeed the line direction maps isomorphically onto
the scalar coordinate and its complement is the direction at fixed
scalar. In the grid algebra write $UV$ for the span of the
coordinatewise products of $U$ with the locator space $V$.

Repeat the pencil construction with
$$
 T'_0(L)=(u-a)L\bmod UV,\qquad T'_1(L)=(v-h)L\bmod UV
$$
in the vector space of all grid words modulo $UV$. On the selected
locators $T'_0(L_i)=-z_iT'_1(L_i)$, by the marked agreements. The
original checks factor through this quotient. Indeed every polynomial
product in $UV$ has degree at most $k-1+n-A$, and the same degree bound
holds for $aL$ and $hL$. Thus the dual Vandermonde sums kill all of
them. In particular $T'_1(L_i)\ne0$. All the steps of (1) therefore
apply with
$$
 b'=\dim\big((U+\langle u-a,v-h\rangle)V\big)-\dim(UV)
    =\operatorname{rank}T'_1\ge b,\qquad j'=m-b'.
$$
The equality follows since the images of $T'_0$ on the spanning
locators already lie in the image of $T'_1$. Changing the interpolating
line inside the same flat changes $a,h$ only by elements of $U$, leaving
the maps unchanged. This argument does not require an extension of the
grid words to low-degree polynomials.

At fixed $r,m$ the price $H(r,m-b,b)$ is nonincreasing in $b$. Hence
$H(r,j',b')$ is at least as strong as (1). The cap $A-k$ still applies
to $b$ and need not hold for $b'$. At any of the four BLS tests below,
an overflow at $r+m-1=131$ therefore requires both ranks to equal one.
In particular adjoining **both** residual words to the fixed-scalar
directions can add only one dimension to their products with $V$.
If $r\ge2$, each of $u-a,v-h$ is independent modulo $U$ of the other.
Otherwise a nontrivial combination of $T'_0,T'_1$ would vanish, which
is impossible on two different labels with nonzero images.

**A complete line where the refinement is sharp.** Work on the grid
$0,1,2,3,4,5$ in characteristic greater than five with $k=2,A=4$.
Set $u=(0,0,0,0,1,1)$ and $v=(0,0,1,1,2,2)$. Four hits include a repeated
pair, so the fitted linear polynomial is constant. Two of $0,z,1+2z$
must coincide. The labels are exactly $0,-1/2,-1$, nonjoint since $v$
has different values on the two selected pairs. The affine pair
dimension is two and $U$ is the space of constants. The locators are
$(X-2i)(X-2i-1)$ for $i=0,1,2$. Their coefficient determinant is nonzero
(up to sign 32), so $V=UV$ is the space of quadratics and lower degrees.

If $vq$ equals a quadratic $w$ on the grid for $q\in V$, the first two
pairs force $w=cX(X-1)$ and $q=w+d(X-2)(X-3)$. The last pair forces
$12c+4d=20c+12d=0$, with determinant 64. Thus multiplication by $v$
maps $V$ isomorphically onto the quotient by $V$. In particular $b'=3$.
The two independent original checks vanish on $V$ and hence see rank
$b=2$. Shared-label separation, (1) and the product quotient give
successive ceilings of **six, five and three**.

For a subfamily example take the [eight-site test](locator-annihilator.md)
at $65537$, $u=X^2,v=X^3,k=2,A=3$. Select the labels $65264,65536,61186$
and at each use the first admissible triple in lexicographic order on
the grid returned by the replay. Here $r=2,m=3,b=1$ but $b'=3$.
The price drops from six to the exact three. This is a bound on that
marked subfamily. Taking all forty labels instead gives $r=3,m=6$
and $b=b'=1$, with the same price of 56.

## Extension to the weighted count

Use the [weighted bound](locator-annihilator.md#a-weighted-degree-bound-with-persistent-fits-removed)
on any collection of distinct pairs in an affine flat of dimension $r\ge1$,
possibly several for one label. Use **all** locator spaces $V_H$ on their
full hit sets and take $V=\sum_H V_H$, with $m,b,j$ recomputed on $V$.
Every $V_H$ lies in $\ker Q(z_H)$ for its label $z_H$. Indeed
$(u+z_H v)L=fL$ on the grid for $L\in V_H$ and the requisite syndromes
of $fL$ vanish by the degree bound. Thus $Q(z)$ maps each such space
to $(z-z_H)T_v V_H$. The rank at infinity is $b$ and any finite rank
drop occurs at a represented label.

Write $t_z=b-\operatorname{rank} Q(z)$ at each drop. For $j>0$, the
same minimal basis argument gives $\delta+\sum_z t_z\le b$. Every
$b$-minor vanishes to order at least $t_z$ since at least $t_z$ rows
can be made zero at that scalar by constant operations on the selected
rows. The primitive exterior vector has some nonvanishing coordinate
there. The reverse inequality also holds. Each exceptional specialized
kernel adds only $t_z$ directions to the span of the evaluated basis at
that scalar, so the $j+\delta$ coefficient vectors together with those
extra directions span $V$.

Set $C(a)=\binom{a+r-1}{r}$ for $a\ge0$. The independent tests used to
compute $\sum_H W(H)$ in the weighted argument remain independent on
restriction to the family of specialized kernels. For ordinary scalars
the minimal basis gives the previous bound. Its evaluation also accounts
for a $j$-space at each exceptional scalar. Passing to the entire kernel
there adds at most $C(j+t_z)-C(j)$ dimensions of forms, by restricting
first to this $j$-space. Thus
$$
 \sum_H W(H)
 \ \le\ H(r,j,\delta)+\sum_z\big(C(j+t_z)-C(j)\big)
 \ \le\ C(m-\delta)+\delta\binom{r+j-1}{r-1}.                \tag{2}
$$
The last step merges all increments since the first differences of $C$
are nondecreasing. When $j=0$ every label is exceptional. Restricting
directly to the specialized kernels gives $\sum_z C(t_z)$ as an upper
bound, at most $C(m)$ since those kernels span $V$ and
$\sum_z t_z\le b=m$ by the minor argument.

### Simultaneous cores in an affine flat

Write $\mathcal F$ for the affine flat of pairs and $E$ for its direction
space. Among the represented full hit sets $H$ collect the cores
$J=H\cap G_g$ of size at least $A$, where $\deg g<k$, $(1,g)\in E$
and $G_g=\{x:v_x=g(x)\}$. Count each distinct core once. For a vertical
flat with fixed scalar this collection is empty.

For a pair $(z_H,f)$ yielding $J$, put $a=f-z_Hg$. Then $J$ is precisely
the full set where $u=a$ and $v=g$. Equivalently it consists of the sites
whose affine hit equations hold identically on the line
$$
 \ell_J=\{(t,a+tg):t\in F\}\subseteq\mathcal F .
$$
Any $k$ sites in $J$ determine both polynomials, hence the line and the
full core. In particular distinct cores intersect in fewer than $k$ sites.
Since $V_J\subseteq V_H$, the two fits put $V_J$ in every specialized
kernel on $V$. Every independent test product vanishes on $V_J$.
Indeed a product supported entirely on $J$ would have all its tests
annihilating the same nonzero direction $(1,g)$.

To show simultaneous surjectivity of degree-$r$ forms onto the spaces
of forms on these $V_J$, fix $J$ and start with the affine flat
$\mathcal F$. Maintain a subflat containing $\ell_J$, with competitors
the other lines it contains. If a competitor $\ell_K$ remains, the
evaluations at sites in $J\setminus K$ span $V_J^*$ upon restriction.
Otherwise a nonzero locator would be supported on $J\cap K$, impossible
since every nonzero locator has at least $A$ nonzero evaluations.
Each such site supplies a possible next linear factor. It kills $V_K$,
and its affine hit equation cuts the current flat properly while retaining
$\ell_J$. Every competitor lost in this cut has a core omitting the site,
so the factor kills its locator space as well.

After at most $r-1$ cuts no other line remains. At each step the available
factors span $V_J^*$, so any prescribed product of $r$ linear forms there
can be expanded one factor at a time, continuing separately in each
resulting subflat. Once no competitors remain, extend the unused factors
arbitrarily to $V$. This realizes every degree-$r$ form on $V_J$ while
vanishing on all other core spaces. Summing over $J$ proves the claimed
surjectivity, which factors through restriction to the kernel family.
The independent test products lie in its kernel. Hence
$$
 \sum_J C(|J|-A+1)
$$
can be subtracted from either upper bound in (2), or from the corresponding
$j=0$ bound. This deduction is internal to the kernel count. The separate
global subtraction in the weighted argument cannot simply be added to it.

## Consequences at the BLS test points

Use the four agreement levels from the
[separate dimension tests](mca-locator-dimension.md), $n=2^{30}$,
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
If $M>B$, every selection of one mark per label satisfies the following.

| Rate | Hits $A$ | Upper bound $A-k$ on $b$ | Minimum $r+j$ |
|---|---:|---:|---:|
| 1/2 | 553650416 | 16779504 | 108 |
| 1/4 | 281018368 | 12582912 | 108 |
| 1/8 | 146800640 | 12582912 | 108 |
| 1/16 | 73400320 | 6291456 | 109 |

For each upper bound on $b$, maximize (1) at the preceding sum over
all $r\ge1,j\ge0$ with that sum. The three maxima in order of decreasing
rank cap are $105249865467451694802861899273931381720$,
$78926636986679989267776284953712369880$ and
$78195841121887336749367481986635246120$. Each is below $B$. Smaller
sums follow by monotonicity in $j$. The sum condition couples the earlier
individual bounds on $r$ and $j$. For example $(r,m,b)=(60,80,35)$
passes both individual minima and the shared-label test at all four
rates, but (1) excludes it. This is a numerical comparison only.

At any of these test points $r+m-1\ge131$ by shared-label separation.
Equality requires $b=1$. Indeed for fixed $r,m$ the decrease in (1)
on increasing $b$ by one is $b\binom{r+m-b-2}{r-2}\ge0$.
At $b=2$ and $r+m-1=131$ the maximum is
$142601438741941047218376499530142669650<B$.
These are necessary conditions on a putative overrun. They give no
unrestricted first-failure integer.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/LocatorAnnihilatorRank.lean)
checks the four dimension implications and the rank-one conclusion from
(1) using upper bounds by central binomial coefficients. The proof
of (1) itself and the weighted extension are written arguments.

## Exact replay

Run `python3 -B scripts/probes/probe_locator_pencil.py`. The probe
interpolates all candidate marks of the small examples, forms the actual
syndrome matrices on a basis of the selected locator span, and compares
specialized ranks with deleting the corresponding syndrome column.
It independently recovers the minimal degrees using the nullities of
$Q(z)W(z)=0$ for polynomial vectors of degree at most $t$, including the
coefficient in degree $t+1$. These nullities are
$\sum_a(t-e_a+1)_+$. Indeed the evaluated independence excludes any
finite pole in the rational coefficients of a polynomial kernel vector,
and leading independence prevents cancellation at the highest degree.
Second differences therefore recover the multiplicities of $e_a$.

* On the [29-label example](sixteen-cubic-double-extra.md) at $65537$,
  P1, P2 and BLS the dimensions are $(r,m,b)=(5,9,4)$, the generic kernel
  has dimension five and the degrees are $(0,1,1,1,1)$. No rank drops
  occur. The price falls from 1,287 to 630. The
  [anchor bounds](cubic-anchor-shortening.md) of 66 uniformly and 65 on
  the guarded smooth domains are considerably stronger in this regime.
* At $65537$ on eight roots with $k=2,A=4$, write $x_i$ in grid order,
  $u=(1,0,\ldots,0)$, $v_0=v_1=0$ and
  $v_i=2^{\lfloor i/2\rfloor-1}(x_i-x_1)$ for $2\le i\le7$.
  The four labels are zero and $1/(c(x_0-x_1))$ for $c=1,2,4$.
  Here $(r,m,b)=(2,4,2)$, the degrees are $(0,1)$ and only zero drops.
  The prices are 10, 9 and 7 from shared separation, (1) and its refinement.
  The regular labels have affine pair dimension one, giving the exact
  upper bound $1+3=4$ on recomputation. Using all the full hit spaces
  in the full flat instead gives $(m,b)=(5,2)$ and minimal degrees
  $(0,0,1)$. The total weight is 23 against 30 in (2).
* With $k=2,A=4$ on those eight sites, let $u=0$ and let $v$ vanish
  at the first four sites and equal one on the other four. There is
  just one bad label, zero. The rank drops there by two. With all
  locators on its eight hits, $m=5$, $b=2$, $delta=0$ and the two
  simultaneous four-site cores subtract two from 35. This attains
  the resulting weighted bound of 33.
* At the same field and grid with $k=2,A=6$, take $u$ to be the indicator
  of the first two sites and $u+v$ that of the next two. Exactly zero and
  one are bad. Both drop rank, with $m=b=2$ and zero generic nullity.
