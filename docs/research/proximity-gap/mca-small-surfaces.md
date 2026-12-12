# One small interpolation equation for the exceptional surfaces at half rate

At length $n=2^{30}$ and rate $1/2$, **731,470,000 agreements suffice** for MCA safety at tolerance $2^{-128}$, for any injective grid over a prime field at least as large as the BLS12-381 scalar field and any positive interleaving width. This gives **342,271,824 safe errors** and **any first failure at least 342,271,825**, a gain of **51,000** over [the graph component count](mca-graph-components.md). This is a computer-assisted written argument using the campaign's written results cited below. See the [support argument](mca-eighth-minor.md) for existence of a failure throughout the sponsor field range. A matching failure and a Lean verification of this endpoint remain open.

Two changes matter. First intersect the order-two factor with the small third-order interpolant before testing the graph equation. The small equation now controls the shortened Taylor calculation on whole surfaces, including singular witnesses. Second, use a signed determinant on a single remaining third-order factor. Interpolating between adjacent integer Smith inequalities cancels its unknown weighted degree exactly. All factors left over have index at most four, allowing the third jet to be eliminated with a single power of the separant per step.

## 1. Inputs

Write $k=2^{29}$, $D=k-1$, $A=731470000$, $\gamma=A-D$ and $K=\mathbb F_p(X)$. Use [mixed orders](mca-mixed-orders.md) §§1–3 for projection to scalar witnesses, keeping the original nonjoint sets and marking $A$ hits per label, the backward Taylor charts, ordinary jets $U_j$ and scalar $Z$. In particular the projected pair still has no joint explanation on each retained original set. Let $t$ be jet degree, $c$ scalar exponent, $I$ derivative index and $\Delta$ the maximum of site degree plus $Dt$. Four caps at order $r$ bound $(c+t,t,I,\deg_{U_r})$.

* The strict order-two primary of that note §2 uses $(m,W,L,H)=(100000,45717,21597,1723000000)$, $V=136246$, with both extra caps $i+3j\le3L$ and $t+2(i+j)\le3V-2m$. The surplus is $6886986966568190064512734800$. Assign one strict irreducible factor $g$ to every witness by additivity of weight and local orders. It vanishes at its witness and $\Delta(g)<mA<p$. Pure scalar factors cost at most $H$ labels. Retain distinct jet-dependent factors, including orders zero and one. There are at most $V$ of them.
* The independent third-order interpolant $F$ uses multiplicity 67 and caps $B=(3500,91,35,8)$. Limit positive jet degree in layer $t$ to $\min(t,35,22+91-t)$. The layer proof of that note §3 applies by removing the common zeroth-jet power after recentering. The source dimension, one-site rank bound and surplus are $8217286868373536470$, $7651091439$, $1989991070891734$. Thus every witness kills $F$.
* The ordinary quotient profile $Q_1=(7500,183,71,15)$ uses multiplicity 135 without the layer clip. The corresponding three numbers by [capped rank](mca-capped-rank.md) §1 are $504482968389149710444$, $465943684019$, $4179747229308999788$.
* The signed profile is $Q_2=(28000,436,158,36)$. Its site orders will depend on the factor tested.

All factorizations can use primitive representatives over $\mathbb F_p[X]$ after discarding site content. Different primary factors need not be units at each other's witnesses. The tangent and persistence arguments below use the individual strict $g$ throughout.

## 2. Obtaining a second equation

Here are the two tests, applied to each fixed irreducible factor $f$ of $F$ of positive third-jet degree whenever needed. Collect any set of the selected witnesses at which $f=0$ and $f_{U_3}\ne0$ over $K$. No strictness for $f$ is assumed. Put $a=(h,d,w,l)$ for its actual caps, $\delta=\Delta(f)$, and $g_x$ for its order in the order-three chart at site $x$. Then for each marked set $J$,
$$
\sum_{x\in J}g_x\le\delta+\gamma .
$$
Indeed the chart of $(X-x)f_{U_3}$ has order at least $g_x$, and the evaluated separant is nonzero of degree at most $\delta-D$ by [adaptive contact](mca-adaptive-contact.md) §1.

For caps $C$ let $N(C)$ count scalar and jet monomials and $J(C)$ sum their jet degrees. Negative caps give zero. Apply [the graph component count](mca-graph-components.md) §2 at $Q_1$. Its quotient argument only requires the preceding contact inequality. Writing $s$ for the surplus of $Q_1$, the tests are

| lower corner $a$ | $\sum_{j\ge1}N(Q_1-ja)$ | $s-\gamma\sum_{j\ge1}N(Q_1-ja)$ |
|---|---:|---:|
| $(1351,1,3,1)$ |20939739379|104893022258174057|
| $(29,29,3,1)$ |20741736595|143424183644037833|
| $(3,3,9,1)$ |20456363601|198957508301640299|

Since $h\ge d$, $3d\ge w\ge3l$ and $l\ge1$, monotonicity gives a nonmultiple $H_f$ under $Q_1$ vanishing on the collected witnesses unless $a\le C_*=(1350,28,8,2)$. The second corner uses 29 because the analogous margin at 28 is $-1724082497016232$.

### Fractional site orders

For $a\le C_*$ and $5\le w\le8$ we instead produce a nonmultiple $H_f$ under $C=Q_2$. Use primes for evaluation at $C-a$, and put $b=N-N'$, $i=N'/b$. Denote by $R(q;\widehat C)$ the exact rank of [capped rank](mca-capped-rank.md) §1 at integer order $q$, dropping only the jet degree cap, with zero for nonpositive orders. For integer $g\ge0$ define
$$
L_g(q)=R(q;\widehat C)-R(q-g;\widehat{C-a})
$$
on integers and interpolate linearly between consecutive integers. For a positive integer $q_0$, put $y_g=(q_0-ig)_+$. The sufficient test is
$$
 b q_0 A-N'\gamma-D(J-J')> n\max_{g\ge0}L_g(y_g). \tag{1}
$$

Here is the determinant argument, spelling out the fractional step. If every vanishing polynomial in $C$ is divisible by $f$, evaluation has rank $b$ by cap additivity. Select $b$ independent rows $E$ and let $M$ be the multiplication matrix by $f$ from $C-a$ into $C$. As in [signed minor](mca-signed-minor.md) §1 the complementary maximal minors of $E,M$ have a common signed ratio $P(X)$ with the evaluation minor on top. It is nonzero and polynomial, since the multiplication map stays injective modulo every finite prime by primitivity. At infinity the top weighted part of $f$ gives an injective multiplication as well. Choose a nonzero minor of that top map with row set $S$. Its degree in the original matrix is $N'\delta+DJ'-D\sum_{v\in S} t(v)$, while the complementary evaluation minor has degree at most $D\sum_{v\notin S}t(v)$. Thus
$$
 \deg P\le D(J-J')-N'\delta.
$$

At $x$ use a unit multiplication minor, and let $v_x$ count selected rows marking $x$. For every nonnegative integer $q$ the corresponding square evaluation minor has image length modulo $(X-x)^q$ at most $(b-v_x)q+L_{g_x}(q)$. Indeed in the enlarged local image the specified products by $f$ of the reduced image at order $(q-g_x)_+$ inject by order additivity and are killed by every hit lift. Restricting columns can only reduce the image. This uses no equality for the space of all truncated multiples. Smith reduction gives
$$
 \operatorname{ord}_x P\ge v_x q-L_{g_x}(q).
$$
Take a convex combination of these **two inequalities on the same determinant** at the floor and ceiling of $y_{g_x}$. The result holds with $q$ replaced by $y_{g_x}$ and the interpolated $L$. Each selected row contributes at least $q_0 A-i(\delta+\gamma)$ on summing over its marked hits. Summing all orders and using $bi=N'$ cancels $\delta$, contradicting (1). The ordinary and divided jet conventions differ only by constant units in this argument.

### Exact test

For each integer $5\le w\le8$, $1\le l\le\lfloor w/3\rfloor$, $\lceil w/3\rceil\le d\le28$ and $d\le h\le1350$, the C++ verifier checks (1) for an integer $300\le q_0\le480$. It searches this interval at the first height for each triple and again whenever the previous choice fails. It tests every $g$ with $gN'<bq_0$, the remaining values contributing zero. There are **247108** shapes. The least floor of the margin in (1) divided by $b$ is **8875**, at $(h,d,w,l)=(781,19,5,1)$, $q_0=409$, $g=14$. The full population, degree sum and rank at 480 are $1145677641286,289991102330364,268502920632037$. The rank computation histograms $s+G$ from [capped rank](mca-capped-rank.md) (1), with $s$ the zeroth exponent. Only $s<480$ matters locally, and $s\le436$ suffices globally. The bound $H_{Q_2}-1350>480+158$ allows exact affine dependence on the scalar height in both histograms. The test covers every shape in the stated ranges with no assumption about how the degrees are distributed on the factor.

## 3. Small embeddings and exceptional surfaces

Write $[a,b,c]$ for the four-coordinate body on $(Z,U_0,U_1,U_2)$ with nonnegative exponents and caps $(c_{Z}+t,t,I)\le(a,b,c)$. For brevity use triples directly as classes. Write $(P,r)$ for the corresponding class on the product with the $U_3$ projective line, of line degree $r$. Set
$$
 P=(1723000000,136246,45718),\quad T=(3500,91,36),\quad
 Z_* = P+T+(28000,436,158)=(1723031500,136773,45912).
$$
The base bodies used here have $a\ge b\ge c$ with $c$ even. In the order $U_2,U_1,U_0,Z$, endpoint choices for the successive intervals give a common fan and additive support functions as in [mixed orders](mca-mixed-orders.md) §5. The origin chart is full affine space. The normalized four-volume is
$$
 3c^2(2ab-b^2-ac)+7c^4/8 .
$$
Mixed products are its polarization, with the fourfold finite difference divided by $24$. On the product take the coefficient of one line class. At each proper section one can retain the closures of just the desired affine components with multiplicity one since remaining classes are nef. This also allows a different section on each retained component under a common upper class. The indicated monomial embeddings have these same degrees, since the coordinate monomials give a birational map on the affine chart.

On any surface on which $F$ vanishes, use $(T,9)$ for the descent in [component descent](mca-component-descent.md) §§2–3. On a base surface where a nonzero coefficient of $F$ vanishes use that coefficient and $T$. For clarity, after each highest-jet partial, if the active order is $r$ and the current equation $E$, put
$$
 S=E_{U_r},\quad D_r=\partial_X+\sum_{j<r}U_{j+1}\partial_{U_j}.
$$
The polynomials $S,D_r E,S U_{j+1}$ for $j<r$ all fit the stated embedding, since one shift increases base index by at most one and line degree by at most one. At an order drop keep any inactive coordinates. Both embeddings have the integer decomposition property by filling $U_2$ slots evenly, filling first jets to the remaining index limits, then zeroth jets and scalars, and distributing the line exponent separately. Thus the shortened Taylor cut for $j$ common sites has degree at most $2(k-j)$ by the cited recurrence at the regular assignments. The proof acts on genuine polynomial witnesses and uses no differentiation of arbitrary points of the surface.

Explicitly, on a component of dimension $e$ and degree $d_0$ the regular count is at most $d_0 u^e$, $u=2kn/A$. Here the common sites are the intersection of the **full actual agreement sets** on this component after projection. Missing a mark alone would not imply a proper cut. With $j<k$ such sites, subtract the affine interpolation there and divide the message difference by their monic locator. The quotient has degree below $k-j$. Its Taylor coefficients are linear over $K$ in $1,Z$ and the derivatives of the message through order $k-j-1$. For each additional site the cleared Taylor test therefore has the stated degree bound. Some additional site has an actual miss and gives a proper cut retaining fraction at least $(A-j)/(n-j)$, with $2(k-j)(n-j)/(A-j)\le u$. With $k$ common sites an affine pair gives at most $n-A+1\le u$ labels, and dimension zero is immediate. Along a derivative chain remove terminal scalar roots once. Take the last identically zero equation before the first proper separant cut on each component. Charge the regular witnesses there and continue on the proper section for the rest. The separant is a hyperplane in the same embedding, so total degree does not increase. Thus for initial dimension at most two charge $d_0(u^2+u+1)$ plus the terminal scalar roots. The same proof works over $K$ on integral components, using geometric degrees for the inequalities.

### Which surfaces to retain

For each assigned jet-dependent $g$ write
$$
 Dg=(\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}+U_3\partial_{U_2})g.
$$
This vanishes at all its actual witnesses. Use one section in $P$ for the product of the distinct $g$ at the start of each separate account.

1. **All coefficients of $F$ divisible by $g$.** Their distinct $g$ divide one fixed nonzero coefficient $C_0$ of $F$. For order two, reserve regular witnesses for direct counting below. Cut the rest by $g_{U_2}$. For order at most one use $Dg$ in the base. These cuts are proper on the respective factors by irreducibility and the nonzero highest partial of degree below characteristic. In lower order, use the coefficient of the next free jet in $Dg$. Starting with the product of these factors in $T$, each second cut fits $T$. The resulting surfaces kill $C_0$ and have total $T$-degree at most $T^4$.
2. **Some coefficient survives.** Above each such $g$ intersect $g=0$ times the line properly with $F$ in $(T,8)$. Each resulting affine component is a threefold. Assign each witness to one component through its jet, even at intersections. On any where $Dg$ is proper, cut with it in $(P,1)$, padded to $(Z_*,44)$.
3. **$Dg$ is zero on the threefold.** Its base projection has dimension two or three. In dimension two the closure is the product of the projected closure and the line by dimension, so every coefficient of $F$ vanishes on the projected surface. For this $g$ fix one coefficient $C_g$ nonzero modulo $g$. The projected surfaces occur among components of the proper base cut $g=C_g=0$. In a separate base account this gives total $T$-degree at most $PT^3$, using one product of the $g$ and individual $C_g$. No multiplicity for the free line is needed since the base data are actual jets of the assigned messages.
4. **Dominant projection.** This is impossible for order below two since $Dg$ would vanish modulo $g$ and its next free jet has coefficient the nonzero separant. At order two, on $g_{U_2}\ne0$ the equation $Dg=0$ determines $U_3$. Thus the component is exactly the graph closure of [the graph component count](mca-graph-components.md) §2. There is at most one per $g$. Choose an irreducible $f\mid F$ vanishing there. It has positive $U_3$-degree, since a base factor vanishing there would be divisible by $g$, contrary to the surviving coefficient. Let $b_g$ be the first positive derivative order in $U_3$ for which $s_g=\partial_{U_3}^{b_g}f$ is generically nonzero on this graph. Existence follows since some coefficient of $f$ survives and the last exponent is below $p$. Write $e_g=\partial_{U_3}^{b_g-1}f$.

On a dominant component, charge singular assignments by including $g_{U_2}$ and $s_g$ in one proper product. For $b_g=1$ collect all remaining regular witnesses for the same $f$ across such graphs and apply §2 where applicable. Whenever $H_f$ is proper on the graph, include it in the product as well. Empty collections require no auxiliary or further count. The product is nonzero on the integral graph and fits $(Z_*,44)$ since its degree in $U_3$ is at most $7+36$ and its base caps fit by addition. Take its proper section on the graph closure. This step does not require that the separants be units at the points being removed.

Consequently all lifted surfaces in steps 2 and 4 together have $(T,9)$-degree at most
$$
 (P,0)(T,8)(Z_*,44)(T,9)^2=26 PT^2Z_*+44 PT^3.
$$
They lie on $F=0$ including the singular points, so use the **same** $F$ chain for all of them. The two base accounts and the lifted account have degrees
$$
 d_4=T^4+PT^3=246506679709452,\qquad
 d_5=17440555937044899600 .
$$
There is one terminal scalar equation each for $C_0,F$ and at most $V$ more for the $C_g$. With the original scalar factors the reserve is
$$
 E=H+3500(V+2)+\lceil(d_4+d_5)(u^2+u+1)\rceil
 =43328425215368290470869769284888538084 .
$$

## 4. The three-dimensional accounts

Every witness still to count is regular for its own strict order-two $g$. Apply the fixed-scalar rank and persistence of [fixed scalar tangents](mca-fixed-scalar-tangents.md) §§2–4 directly to $g$. The contact inequality for this assigned factor is strict and $\Delta(g)<p$. In particular the first two Taylor functions of orders $k,k+1$ have rank two at the retained points. If the order $k+2$ cut is improper on a remaining curve through such a point, the persistence proof over $K$ bounds it by $n-A+1\le k$ labels. Each terminal body used below contains the coordinate unit segments, so a varying affine coordinate supplies degree at least one to cover this cost. For doubled rational classes this follows using two distinct values of that coordinate in the doubled class. Equality of recurrences on the regular graph ensures the same differential test. All graph counts are over $K$ before any geometric degree comparison.

**Direct account in step 1.** Use $T'=(3500,91,38)$. The product of the $g$ here divides $C_0$, so start with one section $(T',0)$ and cut on each factor by its own $Dg$ in $(T',1)$. On the regular graph take the three terminal sections in $(kT',k)$ as in [quotient](mca-quotient.md) §5. In detail the separant and its total derivative have base degree at most one in $T'$, and the second total derivative with $U_3$ held fixed fits $(T',2)$ since two shifts raise base index by at most two. Starting at $U_3$, each cleared recurrence step adds at most one to each bidegree. This accounts for at most $4(T')^4 k^3$ labels.

**Two third-order equations.** Use the normalized product $\mathcal P(B,Y)$ of [the graph component count](mca-graph-components.md) §3. In the six coordinates through $U_4$ take caps on $(c+t,t,I,\deg_{U_3}+2\deg_{U_4},\deg_{U_4})$ on monomials. For $B=(h,v,w,l)$ write
$$
 E(B)=(h,v,w,l,0),\quad J(B)=(h,v,w+1,l+1,1),\quad
 L(B)=(h-1,v-1,w-2,l,1),\quad
 \mathcal P(B,Y)=E(B)E(Y)J(B)L(B)^3 .
$$
Here $E(B)$ denotes a body, distinct from the reserve. Use the common fan of the interior body $L(B)=(3499,90,33,8,1)$ as in [mixed orders](mca-mixed-orders.md) §5. The other bodies lie in the same closed chamber, including $L(C_*)=(1349,27,6,2,1)$ on its walls. For doubled lattice classes square the cutting equation. This contributes at least a factor of two in the intersection multiplicity at each cut, before retaining reduced components. Divide by two for that cut and use the original unsquared equations for the tangent and persistence arguments. For $b_g\ge2$ use $f,f_{U_3}$, which are coprime. For $b_g=1$ with $H_f$ identically zero on the graph use $f,H_f$, also coprime. Each assigned graph closure is a whole dimension-three component of the pair. Retain its reduced support, using the positive intersection multiplicity only for the degree inequality. On the free $U_4$ line prolong $e_g$ once, a proper cut with leading coefficient $s_g$. Its cleared Taylor recurrence agrees on the open graph with that of $g$ by differentiating the identity $e_g=0$. In particular the factor $f$ need not itself have strict contact.

For the polar and the $Q_1$ cases separately start with $F$, then use the appropriate second equation on each retained factor, as in that note. This costs $k^3(\mathcal P(B,B)+\mathcal P(B,Q_1))$. For the signed case start instead with each individual $f$ under $C_*$. There are at most eight by total third-jet exponent. Its single auxiliary works simultaneously on the graphs assigned to it. Thus add at most $8 k^3\mathcal P(C_*,Q_2)$. Graphs where the auxiliary is proper were included in §3.

**Small residual.** Now $b_g=1$ and $f=S U_3+R$ has $w\le4$, $h\le1350$, $d\le28$. In particular $S$ is independent of $U_2$. On the regular base $g=0$ the true third derivative is $-R/S$ as a function, since $f$ vanishes identically on its graph. Write $D_2=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}$. As in [adaptive contact](mca-adaptive-contact.md) §4 the derivative of order $3+j$ is $N_j/S^{j+1}$ with
$$
 N_0=-R,\qquad N_{j+1}=S D_2N_j-R\partial_{U_2}N_j-(j+1)N_jD_2S.
$$
The caps on $N_j$ are bounded by $(1350,28,4)+jY$ for $Y=(1349,27,2)$, because $S$ fits $(1349,27,1)$ and a shift costs one index unit. Use the single section in $P$ for the product of the corresponding distinct $g$, followed by three terminal sections in $(k+4)Y$ on each such component. There is no further factor for the number of $f$ since each $g$ chose only one. This costs $(k+4)^3 P Y^3$.

## 5. Arithmetic and scope

| Account | Multiplier |
|---|---:|
| $4(T')^4$ | 8597116808 |
| $\mathcal P(B,B)$ | 963409710159/8 |
| $\mathcal P(B,Q_1)$ | 1965229645375/8 |
| $8\mathcal P(C_*,Q_2)$ | 14102016672 |
| $P Y^3$ | 279205096078 |

Multiply the first four by $k^3$, the last by $(k+4)^3$ and add $E$. The total **146693966637918204315878441313623232356** is below the minimum label budget **154095187621958656428822154526901524485** by **7401220984040452112943713213278292129**.

Run the [full signed calculation](../../../scripts/probes/probe_mca_small_surfaces.cpp) and
[degree and rank checks](../../../scripts/probes/probe_mca_small_surfaces.py) from the repository root.

```sh
base=scripts/probes/probe_mca_small_surfaces
work=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined \
  -fno-sanitize-recover=all "$base.cpp" -o "$work/signed"
"$work/signed"
python3 -B "$base.py"
```

The C++ verifier uses signed 128-bit intermediates and histograms the capped ranks. The Python verifier calls the live campaign probes, independently resums the primary over every last exponent, checks the ordinary quotient by a second source and rank implementation, cross-checks the tightest signed example by Brion ranks, and computes the budget with two polarizations of the four-volume. It imports the campaign six-volume routine. The whole signed grid is checked by C++, with an independent Python check only for the tightest example. Exploratory scans are not inputs to the certificate.

The argument assumes the written interpolation, exact local rank, projection, geometric intersection, shortening and rank/persistence results identified above. The numerical checks do not prove those inputs. The geometric deductions, including the use of the same determinant at both integral orders, are written arguments.
