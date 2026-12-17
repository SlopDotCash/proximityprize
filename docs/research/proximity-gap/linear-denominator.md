# A last-linear equation with denominator in the first two slots

Fix one centre on an injective grid of $n=2^{30}$ points over a prime
field $p\ge P_{\rm BLS}$. Use any positive finite width and the
[packed coefficient field](coupled-incidence.md), denoted by $F$.
Take $K=F(X)$ and
$$
 k=2^{29},\quad D=k-1,\quad A=722375000,\quad L=k+4 .
$$
Consider **one** primitive equation $H\in F[X,Y_0,\ldots,Y_4]$
irreducible over $K$, linear in $Y_4$, with the following restrictions.

* Its total jet degree is $24\le d\le27$ and its maximum weight
  $\sum i\beta_i$ on monomials $Y^\beta$ is 11. Every weight-11
  monomial has positive-slot length $\sum_{i>0}\beta_i\ge6$.
* The discounted degree $\Delta$ (weights $1,D,D-1,\ldots,D-4$
  on $X,Y_0,\ldots,Y_4$) is at most $31275506287$.
* $B=H_{Y_4}$ belongs to $F[X,Y_0,Y_1]$. Write $e=\deg_Y B$.
  The factors of $B$ may be repeated or mixed.

Count distinct packed polynomials $f$ of degree at most $D$ with at
least $A$ hits, satisfying $H(X,j_4f)=0$ identically and
$B(X,f,f')\ne0$ in $K$. Here $j_4$ uses Hasse derivatives.
Select any $A$ hits per word. At a hit $x$ of value $y_x$ write $g_x$
for the $T$-order after substituting
$$
 X=x+T,\quad Y_0=y_x+TU_0,\quad Y_i=U_{i-1}+TU_i\quad(1\le i\le4)
$$
with independent $U_i$. Put $u=\Delta+A-D+4-\sum g_x$.

**Written bounds.** The totals include all grades and all choices of
multiplicities. The last column counts just the indicated subset.

| Denominator degree | All regular listed words | $u<2600000$ |
|---|---:|---:|
| Any | 135338886123788001689749776972162998272 | 134301262254280407205655381958340583424 |
| $e=d-1$ | 123458550372281546404779943183774056448 | 106141320171012754923526415589453324288 |

Both totals are below the [single-factor requirement](residual-synthesis.md)
$R=146759943553630590310599705471681762236$, which also applies after
restricting from 722 million agreements to $A$. The proof for degree at
most two in $Y_3$ needs no classification of moving branches. For degree
three only, it also uses the [cubic exclusion](movable-branches.md).
Other denominators and the unrestricted list threshold remain open here.

## 1. A direct count when the third jet occurs affinely

Use ordinary coordinates $y=Y_0,v=Y_1,h=2Y_2,s=6Y_3$ and write
$$
 H=B Y_4-P/24,\qquad
 \mathcal D=\partial_X+v\partial_y+h\partial_v+s\partial_h+
 (P/B)\partial_s .
$$
First assume $P=C_1s+C_0$ with $C_i\in F[X,y,v,h]$ and
$\deg_h C_1\le r$ for $r=2$ or $3$. The caps already give $r=3$
since $sh^4$ has weight 11 and length five. Also $\deg_h C_0\le5$.
This section needs only $u<A-D$, so $\sum g_x>\Delta+4$.

Put $z=Bs$, $B_* = B_X+vB_y+hB_v$. On the regular chart
$$
 \mathcal V=B\mathcal D=
 B(\partial_X+v\partial_y+h\partial_v)+z\partial_h+
 ((B_*+C_1)z+BC_0)\partial_z.
$$
For $c_i=\mathcal D^i y/i!$ let $N_i=B^i c_i$. Then $N_0=y$ and
$(i+1)N_{i+1}=\mathcal V N_i-iB_*N_i$.
Hence $N_i\in K[y,v,h,z]$ through $k+3$, indeed while $i!$ is a unit.
In the original coordinates $B^j\mid [s^j]N_i$ simultaneously at
every factor of $B$. The same divisibility holds for products cleared
to any common larger power of $B$.

Use these gradings on $K[y,v,h,z]$.

| | $y$ | $v$ | $h$ | $z$ | Maximum increment |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | $e+1$ | $d-1$ |
| 2 | 0 | 1 | 2 | 10 | 8 |
| 3 | 0 | 0 | 1 | $r+1$ | $r$ |

The caps of $B,B_*,C_1,C_0$ are respectively $(e,7,0),(e,8,1)$,
$(d-1,8,r),(d,11,5)$. Thus $\mathcal V$ and multiplication by
$B,B_*$ respect the increments. In particular $BC_0\partial_z$
costs at most $(d-1,8,4-r)$. Clearing products of at most $m$ Taylor
coefficients through $k+3$ by $B^\ell$ with $\ell=mL$ therefore
gives caps $\ell(E,8,r)$ where $E=d-1+1/L$. This is injective.

At any finite set of $N$ target points, $c_k,\ldots,c_{k+3}$ are
local parameters by [saturated contact](saturated-contact.md).
A polynomial in $y=c_0$ separates each point from the others because
the $f(X)$ are distinct. Multiply each separator by monomials of
degree at most $m-O(1)$ in those four parameters. These products
are independent over $K$. In a relation, take the smallest total
parameter degree and reduce at each point modulo the next maximal
ideal power. Only its own separator contributes, and distinct parameter
monomials at that degree are independent. This gives dimension at
least $Nm^4/24+O(m^3)$.

Divide all exponents by $\ell$. The $h,z$ exponents $H_0,Z$ range
over the triangle $H_0,Z\ge0,\ H_0+(r+1)Z\le r$. Put
$W=8-2H_0-10Z,\ T=E-H_0-(e+1)Z$. Then $0\le W\le T$ at all three
vertices, hence throughout. The $v$ exponent runs to $W$ and the
$y$ exponent to $T$ minus the $v$ exponent. Comparing leading
lattice volumes gives
$$
 N\le L^4 V(d,e,r),\qquad V=24\int W(T-W/2)\,dH_0\,dZ
 =\frac{r^2}{r+1}\left(\sum_i w_i\sum_i t_i+\sum_i w_i t_i\right),
$$
where $w_i,t_i$ are the vertex values of $W,T-W/2$.
The last identity integrates products of barycentric coordinates.
The bound decreases with $e$. Already with $r=3$, $N<R$ for
$e\ge6,11,16,21$ at $d=24,25,26,27$ respectively, without any
determinant test. For $r=2$ every $e$ works.

## 2. A determinant bound on four coordinates

Call $u<U$ tight for an integer $1\le U\le10^7$. Allow arbitrary
$P$ again. Write $F_*=P/B$ and $b_j=H_{Y_{4-j}}/B$ on $H=0$.
Thus $b_1=-F_{*,s}/4,\ b_2=-F_{*,h}/12,\ b_3=-F_{*,v}/24$.
Use $I_2=b_2-(\mathcal D b_1+b_1^2)/2$,
$I_3=b_3-b_1b_2+b_1^3/3-\mathcal D^2 b_1/6$ and the
[fourth invariant](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator)
$J_4$ there. For these functions $G_j$ in order, take
$$
 a_j=\min(j,3)U,\quad m_j=2a_j,\qquad
 \det\left(\frac{\mathcal D^{32+i+l}G_j}{(32+i+l)!}\right)_{0\le i,l<m_j}.
$$
By [locator cancellation](amplified-hankel.md#locator-cancellation)
and the cubic denominator identity for $J_4$, on each tight word the
function has numerator degree below $a_j$ and denominator degree at
most $a_j$. The translated denominator gives a Taylor recurrence,
so the matrix has rank at most $a_j$ there. Its determinant vanishes
to order at least $a_j$ by row operations. This uses only regularity
for the locator argument.

On $K[y,v,h,s]$ use degree and weight caps $(d-1,8)$ per level.
$B\mathcal D$ raises levels by at most one, including
$P\partial_s$, and $\mathcal D B=B_*$ has level one.
$B^j b_j$ has level $j$. Indeed the terms are multiples of
$B^{j-1}P_{Y_{4-j}}$ and, for $j\ge2$, $B^{j-2}P B_{Y_{4-j}}$,
whose latter weight is at most $7(j-2)+11+7-(4-j)=8j$.
Differentiation after clearing uses
$$
 B^{i+1}\mathcal D Z=(B\mathcal D)(B^iZ)-iB_*(B^i Z).
$$
Thus $B^jG_j$ has level $j$ and the cleared determinant has level
$\Lambda=m_j(m_j-1+j+32)$. The four Taylor tails cleared by
$B^i$ have level at most $L$, starting with $y$ at level one.
These unit multiples are still local parameters.

The normalized volume is
$$
 E_d=\left(4(d-1)8^3-(11/6)8^4\right)/6
$$
by integrating the ordinate length $d-1$ minus the sum of exponents
over the $v,h,s$ simplex of weights $1,2,3$ and cap 8, then multiplying
by $24$. If any determinant is nonzero in the function field, the
[amplified counting lemma](amplified-hankel.md#level-and-multiplicity)
bounds the tight count by
$$
 E_d L^3\Lambda/a_j\le E_d L^3(12U+70).
$$
All derivative indices are below $12U+32<k$. Henceforth suppose
all three determinants vanish identically. The weight cap gives
$\deg_s P\le3$. Only if it is three do we need
[movable branches](movable-branches.md), which excludes that case
under these vanishing hypotheses.

## 3. What a vanishing determinant forces

For a derivation $\delta$ write $\mathcal T(g)=\sum_i\delta^ig\,t^i/i!$
through the required orders. A zero shifted determinant of size $m$
means singularity on the first $2m+31$ coefficient rows of the columns
$$
 t^j\quad(0\le j\le m+30),\qquad t^j\mathcal T(g)\quad(0\le j<m).
$$
Expand by the polynomial columns and reverse the remaining columns
to see this. Sort by increasing $j$, polynomial first for ties.

* If $\delta g\ne0$, the first two columns are independent on two
  rows. At the first singular square prefix the last column, of
  index $j>0$, is uniquely a combination of earlier columns on those
  rows. Apply $\delta-\partial_t$ and drop the last row. Each column
  maps to $-j$ times its own predecessor. In the preceding invertible
  square the coefficient $q$ of the last column's predecessor in
  the original combination therefore satisfies $\delta q=-j$. Thus
  $w=-q/j$ satisfies $\delta w=1$.
* Given any such $w$, replace $t^j$ in each family by $(w+t)^j$.
  These triangular operations preserve singularity. The new columns
  are Taylor columns of actual functions. At the first singular
  prefix the same operation now differentiates only the relation
  coefficients, which must therefore be $\delta$-constants.
  Evaluating at $t=0$ expresses $g$ as a ratio of polynomials in $w$
  over these constants. Powers of $w$ below $p$ are independent over
  the constants by differentiation. This also applies with equal
  ranges $0\le j\le M$ in the two families.
* If a grading bounds the increment under differentiation by $b$,
  use the top part $\delta$ of that derivation and the top allowed
  component of $g$. Every determinant permutation has the same
  total degree bound, affine entrywise in the row and column indices.
  Hence singularity passes to the matrix of top components, allowing
  zero entries. For the two Taylor families this follows by subtracting
  the column shift $j$ from the row index before multiplying by $b$.

### Affine case

If $F_*=bs+c$ with $b=\beta h^3+\cdots$, $\beta\ne0$, grade $h,s$
by $1,4$ over $K(y,v)$. The increment is at most three, with
$\delta=s\partial_h+\beta h^3s\partial_s$. The degree-six part of
$I_2=-F_{*,h}/12+\mathcal D b/8-b^2/32$ is
$$
 g=\beta h^2s/8-\beta^2h^6/32,\qquad
 \delta g=\beta h s^2/4-\beta^2h^5s/16\ne0 .
$$
The first observation gives $\delta w=1$. Holding
$I=s-\beta h^4/4$ fixed this means
$\partial_h w=1/(I+\beta h^4/4)$. The right side has simple poles
over the algebraic closure, whereas every derivative has zero
residue. Consequently $\deg_h b\le2$ and §1 applies with $r=2$.

### Quadratic case

Write $F_*=as^2+bs+c$ with $a\ne0$. All three coefficients are
polynomials in $h$ over $K(y,v)$, of degrees at most $2,3,5$.
For degree in $s$ the top derivation is
$\delta=s\partial_h+as^2\partial_s$, with increment one.
The degree-two part of $I_2$ is $s^2 J_0$ with
$J_0=a_h/6+a^2/8$. Its derivative is nonzero since
$(J_0)_h+2aJ_0$ has leading term from $a^3/4$ in $h$.
The first observation gives $w=\tau(h)/s$ by homogeneity. Indeed
each nonzero entry in row $i$ has $s$-degree $i-j$ for a polynomial
column and $i-j+2$ for the other family. Cramer's rule for the
predecessor coefficient gives degree $-1$ in $s$. Thus
$$
 \tau_h-a\tau=1 .
$$
Any finite pole of $\tau$ has order below $p$. Each matrix
size $N$ including the polynomial columns is below $2\cdot10^8$,
and $\delta(s^i f)=s^{i+1}(f_h+iaf)$ bounds the polynomial degree
in $h$ of every entry by $2N+10$. Cramer denominators have degree
below $10^{18}$. A pole would contribute a strictly higher pole to
$\tau_h$, so $\tau$ is polynomial. Comparing top degrees gives
$a\in K(y,v)$.

For the next calculations, the top coefficient in $s$ of each
differential expression in $I_2,I_3$ used below is independent of
$h$. Indeed on the full graph $w=X$ is a slice, so the second
observation expresses $I_2,I_3$ as rational functions of $X$ over
$\mathcal D$-constants of heights at most $6\cdot10^7+30$ (maximum
numerator or denominator degree). Heights add as upper bounds for
sums and products, and at most double on differentiation. The
expressions below have height at most $M=10^{12}$, even allowing
1000 initial terms with each derivative counted twice. Their two
Taylor families with both ranges $0\le j\le M$ are dependent, by
translating numerator and denominator by $t$. Pass to the top
components. Now $w=-1/(as)$ is a slice for $\delta$, so the top
expression is rational in this $w$ over $\delta$-constants.
Every such constant is killed by $E=\delta/s=\partial_h+as\partial_s$.
The summands commute, and on this rational function field
$$
 E^p=a^p s\partial_s .
$$
Indeed $\partial_h^p=0$ and $(s\partial_s)^p=s\partial_s$ by checking
these derivations on generators. Thus the constants are killed by
$\partial_h$, as is $w$. The top coefficients used below are
polynomials of degree below $p$ in $h$ (even 1000 factors of degree
ten suffice), hence independent of $h$. If the top term drops,
the assertion holds with zero.

Write $q=as,\ D_0=\partial_X+v\partial_y+h\partial_v,\ L_0=D_0a/a$,
$H_0=b+L_0,\ z=q+b/2,\ K_2=8I_2$. Then
$$
 \mathcal D q=q^2+H_0q+ac,\qquad
 K_2=2\mathcal D z-z^2-2F_{*,h}/3=q^2+Jq+G ,
$$
$$
 J=b+2L_0+b_h/(3a),\qquad
 G=2ac+D_0 b-b^2/4-2c_h/3.
$$
On coefficients of $q^i$ the derivative is $D_0+(q/a)\partial_h$.
Let $Z=(\mathcal D K_2)^2-4K_2^3$. It has degree at most five in $q$, and
$$
 [q^5]Z=4(2H_0-J+J_h/a)
       =4(b+2b_h/(3a)+b_{hh}/(3a^2)+2a_v/a^2).
$$
This must be independent of $h$. For a nonconstant polynomial $b$ its own top
term dominates. Hence $b_h=0$.

Next
$$
 T=24I_3-\mathcal D K_2=z K_2-z F_{*,h}/3+2\mathcal D F_{*,h}/3-F_{*,v}
$$
by $I_3=b_3-b_1 b_2+b_1^3/3-\mathcal D^2 b_1/6$. Now $F_{*,h}=c_h$, and
$$
 [q^5]\left(T^2-K_2^3\right)=2(b/2-a_v/a^2)-J=-2L_0-2a_v/a^2 .
$$
This forces $a_v=0$, hence $a\in K(y)$ by the degree bound below $p$ in $v$.
Consequently $H_0,J$ and $f=[q^5]Z=4b$
are independent of $h$. Put $g=[q^4]Z$. The coefficient
$$
 g=(2H_0+J)^2+4(2ac+H_0J+D_0J+G_h/a)-12G-12J^2
$$
equals $-16ac+16c_h-8c_{hh}/(3a)$ plus a polynomial of degree
at most one in $h$. Finally $K_2 \mathcal D Z-(5/2)Z \mathcal D K_2$ has degree at most
seven with coefficient
$$
 [q^7]=D_0 f+5H_0f+5Jf-(5/2)(2H_0+J)f+g_h/a-g .
$$
The same polynomial comparison gives $g$ affine, then $c$
affine in $h$.

### The second partial at a mark

Hence $P=C_2 s^2+C_1s+C_0$ with $C_2,C_1$ independent of $h$
and $C_0$ affine in $h$. At any mark substitute
$$
 X=x+T,\quad y=y_x+TU_0,\quad v=U_0+TU_1,\quad
 h=2(U_1+TU_2),\quad s=6(U_2+TU_3),\quad Y_4=U_3+TU_4 .
$$
The coefficient of $U_2^2$ is exactly
$$
 -\tfrac32 C_2(x+T,y_x+TU_0,U_0+TU_1).
$$
Equivalently, the second Hasse partial in the free coordinate $U_2$
isolates $C_2$ with **zero loss of order**. The displayed polynomial
is therefore divisible by $T^{g_x}$. Substitute for $U_0,U_1$
the jets of $(f-y_x)/(X-x)$ at $x+T$. For every tight solution
$$
 \prod_{\rm marks}(X-x)^{g_x}\ \mid\ C_2(X,f,f'),\qquad
 \deg_X C_2(X,f,f')\le\Delta-2D+6.
$$
The left degree exceeds $\Delta+4$, since $U<A-D$.
Thus every such solution kills $C_2$ identically. Write
$a=N/M$ in lowest terms in $K[y]$. Then $M\mid B$ in
$K[y,v]$, and $C_2=(B/M)N$. Regularity gives $B(X,f,f')\ne0$,
hence $N(X,f)=0$. Its ordinate degree is at most $d-2$.
There are at most $d-2$ such words, by distinctness in $K$.
In particular a larger population forces $C_2=0$ identically.

## 4. Including every deficit

For the tight count take the maximum of the three alternatives
$$
 \max\{\lceil E_d L^3(12U+70)\rceil,\ d-2,\ \lceil L^4V(d,e,2)\rceil\}.
$$
They concern a single fixed equation. Taking $U=2600000$ gives
the last column above. To count all regular listed words use the
following different splits, with $\eta=A-D+4-U_d$.

| d | $U_d$ | $\lfloor(S-1)/M_d\rfloor-\eta$ | $E_d$ |
|---:|---:|---:|---:|
|24|10000000|67095|59392/9|
|25|8000000|525573|62464/9|
|26|5000000|45579|65536/9|
|27|3000000|625448|68608/9|

**Non-tight words.** Use [critical-product.md](critical-product.md) equations (1)–(3)
and the weight-11 support of [contact-deficit.md](contact-deficit.md),
$$
 (m,W,v_0,c_*,h_*)=(480000,355147,645868,66492,2256774).
$$
The surplus $S=mA Z-C_*$ is
$12156041765705604665816970470487405868$, where $Z$ counts
the supported monomials and $C_*$ is the sum of their discounted
degrees plus $n$ times the triangular rank. Let $M_d$ count
monomials and integers $i\ge1$ with the total degree, weight,
last exponent and grade caps reduced by $i(d,11,1,3d)$.
Grade is three times total degree plus twice positive-slot length.
Every $H$ has grade at least $3d$. **No secondary height
cut is used**, so no restriction such as $3\eta\ge D$ is needed.

Consider all source equations having order at least $m$ at every site.
For each $t=1,\dots,mA$, take the $K$-span of those with discounted
degree at most $mA-t$. The sum of these dimensions is at least $S$
by the source bound in [critical-product.md](critical-product.md).
If each generator had $t$ at most $\eta$ times its multiplicity of $H$,
every block $(i-1)\eta<t\le i\eta$ would be divisible by $H^i$.
Division embeds its spans into the reduced supports, giving
$S\le\eta M_d$, contrary to the table.

Choose a generator with $t>\eta i$, removing its full power $H^i$.
Its cofactor is proper. For any word with $u\ge U_d$ the cofactor's
summed contact is at least $mA-i(\Delta+\eta)$, exceeding its
discounted degree at most $mA-t-i\Delta$. Hence it vanishes on
all these words. Add to the tight count the
[regular proper section bound](primary-w-half.md#regular-proper-sections)
$$
 \left\lceil(8/3)(k+80)^3\phi(d,11;v_0,W)\right\rceil .
$$
The first direction has $d\ge12$ and the second caps are below
$k-2600$. Maximizing the sum over $d$ gives the stated totals.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/linear_denominator.py)
from the repository root with
`python3 -B scripts/probes/fourth_order_lists/linear_denominator.py`.
It checks the grading increments, triangle integrals by two methods,
determinant costs, cofactor counts with two evaluation parameters and
final comparisons. It does not construct the large determinants or
formalize the differential arguments in Lean.
