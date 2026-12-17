# Equal parameter fields at combined dimension 134

Put
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A,\quad g=A-D,\quad
 B=154095187621958656428822154526901524485 .
\]

**Theorem (written proof).** In characteristic zero or greater than \(n\),
on any injective grid of size \(n\), take \(M>B\) distinct messages of
degree at most \(D\) agreeing with the same word at \(A\) or more sites.
Mark any \(A\) hits per label. Let \(r,s\) be the affine dimensions of
the messages and the monic complementary locators. If \(r+s=134\),
then the ratio fields of the translated messages and locators coincide.

For positive finite widths the message field means the field obtained
after scalar packing with powers of a transcendental. The conclusion
holds for every marking. It leaves the common-field case, higher
dimension sums and the unrestricted first failure open.

Here is the idea of the harder inclusion. Project the messages to
two coordinates over the locator field. Taking determinants against a
generic message kills at least one dimension while keeping every label
distinct. The resulting scalar series has large degree. To use that
degree in a contraction argument, we show that an exceptional syzygy
would force four dimensions to disappear under a different determinant
projection. Losing four dimensions would already contradict the
elementary count.

## 1. Setup and the first inclusion

Use the following sublist upper bounds at combined dimension at most
[132](pp26-sandwich.md) and [133](combined-133-ceiling.md), respectively
\[
 C_{132}=140457559935390841199589537827082032850,\qquad
 C_{133}=152898657406538036626065937717686053889 .
\]
Here the second bound is rounded up from the stronger ceiling of
150469827954098399851709981857327777419. Pack any interleaving as above. This preserves marked hits and
distinctness. A drop in message dimension contradicts \(C_{133}\).
Extend constants to an algebraic closure \(k\), allowing further
extensions for independent generic choices. Translate the messages and
the received word by a fixed list member. Let \(U=\langle f_i\rangle\),
\(V=\langle L_i\rangle\), of dimensions \(r,m=s+1=135-r\).
The [binomial bound](shared-locator-rank.md) and
\(\binom{134}{54}<B\) give \(55\le r,s\le79\).
Write \(K_U,K_V\) for the ratio fields in \(k(X)\).

Suppose \(K_V\not\subseteq K_U\). Use the
[whole-fibre contraction and descent](pp26-distinctfields.md#1-inputs-and-whole-fibres)
of the locators over the message field. The rank \(\rho(a)\) after
evaluation on \(a\) generic fibres starts with \(\rho(1)\ge2\).
If \(\rho(4)\ge8\), it is at least \(\min(m,a+4)\) for \(a\ge4\).
Using the first four orders separately in the cited contraction gives
\[
 M\le\sum_{a=0}^{m-1}\binom{r+a-2}{a}(m-\rho(a))
 \le\binom{130}{r}+80\binom{r+2}{3}<B .
\]
If \(\rho(4)<8\), the first four positive increments include a one.
At that step descent gives an intersection of \(V\) with one
\(K_U\)-line of codimension \(1\le b\le3\). Indeed the excess over
the number of cuts at the first unit increment cannot exceed
\(\rho(4)-4\).

Apply the [exceptional chart count](pp26-distinctfields.md#counting-the-exceptional-locators-without-a-generic-finiteness-assumption)
with \(v=m-b\) inside coordinates \(x\) and \(b-1\) outside coordinates
\(\lambda\) in each of \(b\) charts. With several parameters the same
interpolation product has **total** degree at most \(r\) in \(\lambda\),
because each scalar denominator is affine linear in them. Equations
have degree at most two in \(x\) and at most \(r+1\) in \(\lambda\).
The affine chart dimension is \(m-1\), giving at most \(m\) choices
of slice dimension. For \(b=1\) there are no outside parameters,
so ordinary degree-two Bézout suffices. For \(b=2,3\) use shifted
1024th powers on \(x\), giving total degree at most \(2128\) and
\(1024^v\) lifts per isolated point. Counting inside labels by the
sublist ceilings, the two respective bounds are
\[
 C_{133}+80\cdot2^{79}<B,\qquad
 C_{132}+3\cdot80\cdot2128^{79}/1024^{77}<B.
\]
The latter uses \(2128^{m-1}/1024^{m-b}\le2128^{79}/1024^{77}\).
This proves \(K_V\subseteq K_U\).

## 2. Projected coordinates

Now let \(K=K_V=k(t)\) and suppose \(K_U\not\subseteq K\).
Thus the \(K\)-span of \(U\) has dimension at least two. By
[rational normalization](secant-rank.md), write
\(V=G\mathcal V\) with \(G\) a fixed rational function and
\(\mathcal V\subset S_c\) a base-point-free series of binary forms in
the parameter \(t\), dehomogenized when convenient. Put
\[
       h=\deg_X t,\qquad c=s+w,\qquad ch\le e,\quad h<g .
\]
The grid interpolation map \(H(L)=YL\bmod Z\) satisfies
\(H(L_i)=f_i L_i\), where \(Z\) is the grid vanisher. For any
\(K\)-linear functional \(\pi:k(X)\to K\), put \(p_i=\pi(f_i)\).
Then \(\ell_i=L_i/G\) satisfy
\[
     H_\pi(\ell_i)=p_i\ell_i,\qquad
     H_\pi(\ell)=\pi(H(G\ell)/G).                              \tag{1}
\]
Here \(H_\pi\) is \(k\)-linear on \(\mathcal V\).
Consequently the [diagonal filtration](locator-product-rank.md#simultaneous-diagonal-conditions)
and its binomial count hold on any distinct projected labels. Clear
common denominators and normalize the nonzero locator inputs by one
linear functional nonvanishing on that finite set. The proof needs
only (1), even when the projected messages have no given hit sets.
In particular **any projection retaining all labels has rank at least
\(r-3\)** on \(U\), since \(\binom{130}{65}<B\).

We also claim
\[
     \pi(U)\ne0 \quad\Longrightarrow\quad
     \dim_k\pi(U)\ge19.                                      \tag{2}
\]
Suppose \(a=\dim_k\pi(U)\) lies between 1 and 18. Group labels by \(p_i\).
For a class let \(j\) be the dimension of its locator span. Distinct
classes have disjoint spans by (1), since a nonzero vector cannot have
two multipliers. Each class has \(j<m\) because there are at least
two classes. At most one class has \(j>J=\lfloor m/2\rfloor\).
Its contribution is at most \(C_{132}\) since the message dimension
has also dropped by at least one.

There are at most \(\binom{a+m-j}a\) classes of dimension **at least**
\(j\). Impose \(j-1\) independent linear cuts on the ambient locator
space and choose a nonzero surviving vector from each qualifying class.
The identities (1) extend to the whole class span, so the projected
binomial count applies. Within a class of dimension \(j\) the original
binomial bound is \(\binom{r-a+j-1}{r-a}\) since differences are
in the kernel of the projection. Summing the increments of this
last bound from zero gives
\[
 M\le C_{132}+\sum_{j=1}^J T_a(j),\qquad
 T_a(j)=\binom{a+m-j}a\binom{r-a+j-2}{r-a-1}.
\]
For \(2\le j\le J\),
\[
 \frac{T_a(j-1)}{T_a(j)}
 =\frac{(a+m-j+1)(j-1)}{(m-j+1)(r-a+j-2)}\le\frac34.
\]
The ratio increases in \(a,j\), so only \(a=18,j=J\) needs checking.
Also \(T_a(J)\) increases up to \(a=18\), since
\((m-J)(r-a-1)\ge(a+1)(J-1)\) for \(a\le17\).
Thus \(M\le C_{132}+4T_{18}(J)<B\), proving (2).

In particular **every subspace of \(U\) of codimension at most 18
retains rank at least two over \(K\)**. Otherwise a functional
annihilating its \(K\)-line but nonzero on \(U\) violates (2).
The argument holds after extending constants as well.

## 3. At least seven missing locator dimensions

We prove \(w\ge7\) under the assumption \(K_U\not\subseteq K\).
Use the [locator-only quotient](pp26-maximal-support.md#1-a-quotient-using-only-the-locator-parameter).
On \(q\) distinct parameter sites, the messages are now vectors
of polynomials of degree at most \(d=q-c-2\), with \(d+2\) marked
hits per label. They retain dimension \(r\). Passage to vectors uses
division by a common rational factor followed by expansion in a
\(K\)-basis, so every \(K\)-linear functional on the vectors is a
projection as in (1). The locators are the same normalized \(\ell_i\)
up to scalars.

For the [cubic count](cubic-locator-quotient.md) pack these vectors by
distinct powers of a fresh transcendental. A scalar hit then gives a
true vector hit. Suppose \(w\le6\). We recall precisely the dichotomy
from Sections 2–4 of that count, which uses no prescribed dimension sum.
If \(d+1\ge r\), enlarge the packed difference space to dimension \(r\)
inside the degree allowance. For some \(0\le a\le\lfloor r/3\rfloor\),
put
\[
 \begin{aligned}
 H&=\lfloor(r+a)/2\rfloor+2,\\
 P_2&=r^2-\max\{\lfloor rH/2\rfloor,(H-1)^2+r-H+1\},\\
 J_a&=1+r+\lfloor P_2/2\rfloor+\lfloor P_2(r-H)/6\rfloor .
 \end{aligned}
\]
The labels with no large set contribute at most
\(\binom{r+c+3}r/J_a\) by the omitted-position products.
The fixed labels are covered by at most \(a+1\) families, each
agreeing on some set \(T\) of **true** hits with
\(d'=d-|T|\le r-a\). Indeed each minimal large set in the cited
proof has a vanishing space of dimension at most \(r-a+1\),
and the families supported trivially on the common union can be
charged to the maximizing set by true hits. If \(d+1<r\), take
just one fixed family with \(T=\varnothing\).

### Counting one such family on the vector quotient

Return to the vector messages. A singleton costs one and \(d'<0\)
allows at most a singleton. Otherwise subtract a member of the family
and divide differences by the vanisher of \(T\). They have degree at
most \(d'\) on the remaining \(c+d'+2\) sites. The received values
are translated and divided likewise. At every such site either a
label's locator vanishes or its vector equals these values. We keep
the original locator ambient space even for a family defined by
unmarked true hits.

Use affine vector message spaces with direction of dimension
\(z=r-b\) inside the divided original span, always of degree at
most \(d'\). Use locator spaces of dimension \(m-l\) inside
\(\mathcal V\). The family starts with its actual difference space
and \(l=0\). The ordinary binomial price at any stage is
\(\binom{134-b-l}{s-l}\), by the original list bound since common
division preserves affine dimensions. Stop at this price when
\(b\ge19\) or \(l\ge30\).

At any other node the message direction has \(K\)-rank at least two
by (2), after undoing the common division. Choose two generic
**constant** rows on the vector coordinate space. They retain rank
two over \(K\), since some coordinate minor is nonzero. The first
row alone, applied to all original undivided quotient vectors, retains
all label differences. Thus the two-row image of the current direction
has \(k\)-dimension \(z'\ge z-3\), by (1). The common division does
not affect this dimension.

For this space of polynomial pairs, all pairwise determinants span
at least \(z'-1\) dimensions. Indeed fix a nonzero pair \(u\), and
suppose its \(K\)-line meets the space in dimension \(j\). The scalars
\(\alpha\) with \(\alpha u\) in the space have dimension \(j\),
and the determinants against \(u\) span dimension \(z'-j\).
Products of these two scalar spaces have dimension at least
\(j+(z'-j)-1\) by increasing leading degrees after clearing
denominators. Both factors are nonzero. These products are determinants.

Consequently at most \(2d'-z+5\) sites can have vector evaluation
rank below two, since they are common zeros of at least \(z-4\)
independent forms of degree at most \(2d'\). At most \(w+l\) sites are
common zeros of the current locator space. There is a site outside
these exceptions, since
\[
 c+d'+2-(2d'-z+5)-(w+l)=s+z-d'-l-3\ge55-18-29-3>0 .
\]
At that site count the labels with zero locator by cutting the locator
space once. Count the others by two independent affine equations
on the messages, keeping just two if more hold. Empty branches
contribute nothing. Thus the numerical price satisfies
\[
 T(b,l)=T(b+2,l)+T(b,l+1)
\]
until the stated stopping boundary. Each branch remains inside the
original divided allowance. The binomial price bounds this recursion
from above by Pascal's identity. The recursion is nonincreasing in
\(b\) by backward induction. At the transition \(18\to19\), the
sum for \(T(18,l)\) is at least
\(\binom{114-l}{s-l}+\binom{114-l}{s-l-1}\), using the inductive
comparison at \(l+1\). This proves the boundary comparison as well.

The largest starting price \(T(0,0)\) is the sum at first exit after
ten two-equation cuts or thirty locator zeros. Bounding the first
sum by extending its range via Vandermonde's convolution gives
\[
 \begin{aligned}
 T(0,0)&=\sum_{j=0}^{29}\binom{9+j}9\binom{114-j}{s-j}
      +\sum_{j=0}^9\binom{29+j}j\binom{104-2j}{s-30}\\
 &\le\binom{124}s+\sum_{j=0}^9\binom{29+j}j\binom{104-2j}{s-30}
 =:T_* .
 \end{aligned}
\]
The convolution follows also by counting \(s\)-subsets of 124
positions according to the number of selected positions before the
tenth unselected one. Finally \(a+1\le27\), \(J_a\) is nonincreasing
and \(r+c+3\le143\). The maximum of
\[
             27T_*+\left\lfloor\binom{143}r/J_{\lfloor r/3\rfloor}
             \right\rfloor
\]
is \(105451942970601459523893983319905774114<B\) at \(r=71\).
This proves \(w\ge7\).

## 4. A determinant projection of large degree

We now choose two coordinates over \(K\) with a degree bound, using
the original message degree \(D\). Write \(t=a_0(X)/b_0(X)\) and
\(d_0=\lfloor D/h\rfloor\). As in the locator quotient, every message
expands in \(b_0^{d_0}X^j\), \(0\le j<h\), with coefficients polynomial
in \(t\) of degree at most \(d_0\), since \(D\le(d_0+1)h-1\).
Apply two generic constant rows to a basis of \(U\) in these coordinates.
The resulting two-by-\(r\) matrix has rank two over \(K\) and
separates all labels, even by its first row.

Let \(\kappa\subseteq K\) be generated by the ratios of the nonzero
two-by-two minors. The row plane has a basis over \(\kappa\) by
pivoting on any nonzero minor. If this field were constant a nonzero
constant row would be a projection of rank one on \(U\), violating
(2). Write \(\kappa=k(z)\) by Lüroth and \(\lambda=\deg_t z\).

Choose a polynomial row basis \(A(z),B(z)\) of degrees \(a\ge b\),
with independent leading coefficient vectors, generating the saturated
module of the plane in \(k[z]^r\). Indeed this intersection module is
free of rank two over the PID \(k[z]\). If leading vectors are dependent,
subtract a polynomial multiple of the smaller row from the larger to
lower its degree and repeat. The rows remain independent at every
finite point by saturation, since otherwise a nontrivial constant
combination could be divided by the vanishing linear factor. They
are independent at infinity by the leading coefficients.

Pull back the two homogeneous rows along \(z(t)\), to degrees
\(a\lambda,b\lambda\). The pullbacks are still independent at every
point, so generate the saturated module in \(k[t]^r\). Indeed rational
coefficients expressing a polynomial row in them have no finite poles
by local inversion of a nonzero minor. Their leading vectors are
independent as well, so the degree of a polynomial combination is the
maximum of the degrees of its nonzero terms. Since the original
degree-\(\le d_0\) matrix has rank two, we obtain
\[
                      a\lambda h\le D.                        \tag{3}
\]
Both new rows are \(K\)-linear coordinates on the original messages.
By (2), \(b\ge18\). A generic constant combination of the rows
separates all labels, as passing to this basis preserves the kernel
on every difference. Thus \(a+1\ge r-3\) by (1), and
\[
                 r+14\le a+b\le 2D/h<n .                     \tag{4}
\]

Write \(W\subset\kappa^2\) for the \(k\)-span of the resulting paired
labels \(v_i\), of dimension \(r_0\in[r-3,r]\). For a generic \(v\in W\)
form \(p_i=\det(v,v_i)\) and \(P_v=\det(v,W)\). All labels remain
distinct, since \(W\) has rank two over \(\kappa\) and there are only
finitely many differences to avoid. The projection kills \(v\) and
is \(K\)-linear on the original vectors, so by (1)
\[
                        r-3\le x:=\dim_k P_v\le r-1.           \tag{5}
\]
We claim its intrinsic degree is exactly \(a+b\).

View the two rows at each \(z\) as spanning a projective line
\(E_z\subset\mathbb P^{r-1}\). Their minors give a birational
parametrization of this family by definition of \(\kappa\).
For a generic column \(u\in k^r\) producing \(v=(Au,Bu)\), the
sections defining \(P_v\) are the coordinates of
\[
                 (Au)B-(Bu)A .
\]
They have no common zero, since a hyperplane \(u^\perp\) containing
a specified line imposes two conditions and the family varies in
one parameter. They give the point \(E_z\cap u^\perp\).

For generic \(z\), its line occurs just once in the parametrization.
If only finitely many other lines meet it, a generic hyperplane
avoids their intersection points. Otherwise all pairs of lines
meet, by closedness of incidence and irreducibility. A family of
pairwise intersecting lines lies in a projective plane or passes
through a common point. Indeed choose two distinct lines. A line
meeting both outside their plane must pass through their meeting
point, and then every line in the plane must pass through it too.
The planar alternative is impossible since the linear span of all
rows has dimension \(r_0>3\), as seen from their common kernel on
constant columns. In the concurrent case avoid the common point.
This proves generic injectivity of the point map. Its degree is
below the characteristic in positive characteristic by (4), so the
map is separable and birational. For example any nonconstant ratio
of its sections already has separable degree map by the same bound.
Hence \(P_v\) has ratio field \(\kappa\) and intrinsic degree \(a+b\).

## 5. Uniqueness of a small-growth field

For any nonconstant \(\rho\in K\) write
\(\delta(\rho)=\dim(\mathcal V+\rho\mathcal V)-m\).
We prove that **all** such \(\rho\) with \(\delta(\rho)\le2\)
generate the same field, allowing scalar extensions. The argument also allows the set of such functions to be empty.

The height \(H_\rho=\deg_X\rho\) satisfies
\[
                  g\le H_\rho\le e/\lfloor s/2\rfloor<2g .    \tag{6}
\]
For the upper bound use [the chain argument](pp26-curvature.md#2-excluding-every-growth-two-rational-pencil)
on the original \(V\). Multiplication by \(\rho\) loses at most two
dimensions per step, so a chain through power \(\lfloor s/2\rfloor\)
exists and coprimality gives the bound. For the lower bound, if
\(H_\rho<g\), multiply the original locators by numerator and denominator
on the original grid. [Plane separation](secant-rank.md#1-first-remove-linear-series-of-small-degree)
gives \((r+1)M\le\binom{136}r\), impossible since the plane ambient
dimension is at most \(m+2\).

Put \(F=k(\rho)\). The rank of \(\mathcal V\) over \(F\) is at
most two, since restriction to a generic whole fibre has rank at
most \(\delta(\rho)\). Indeed multiplying by \(\rho-\alpha\) gives
an \(m\)-dimensional kernel subspace on that fibre for
\(\mathcal V+\rho\mathcal V\). This rank is exactly two, since
rank one would give \(K=F\), contrary to \(h<g\).
Any \(F\)-line meets \(\mathcal V\) in at most
\(\lfloor e/H_\rho\rfloor+1\le42\) dimensions. To see this, multiply
back by \(G\) and represent the elements in a subspace of the line
by one common factor times rational functions in \(\rho\).
Clearing denominators and removing the common divisor in that
parameter leaves a base-point-free system. Its pullback degree is
at most \(e\) as in Section 1 of the secant argument, whether or
not the system is birational.

Let \(\sigma\in K\) be another growth-at-most-two function.
The subspace of \(\mathcal V\) carried back into it by multiplication
by \(\sigma\) has dimension at least \(m-2>42\). Thus it spans
\(F\mathcal V\) over \(F\), so \(\sigma\) preserves this two-dimensional
space. If \(\sigma\in F\), (6) makes it fractional linear in \(\rho\).
Otherwise \(F(\sigma)/F\) is quadratic and \(F\mathcal V\) is a line
over \(F(\sigma)\). Indeed multiplication on the two-dimensional
space gives the degree bound and allows division by any nonzero
field element. The ratios of \(\mathcal V\) then give \(K=F(\sigma)\).
By symmetry \(K\) is also quadratic over \(k(\sigma)\). It remains
to rule out this pair of distinct quadratic subfields.

In this case \(h\ge g/2\), hence \(c\le83\) and
\(7\le w=c-s\le28\). Let \(D_0=\mathcal V^\perp\subset S_c^*\), of
dimension \(w\), with \(A^*\) denoting contraction by a binary
form \(A\). Write \(\rho=B/A\) with coprime quadratics, choosing
the denominator to cut a generic fibre by a fractional linear
change. Such changes preserve the growth dimension, by clearing the
denominator. The [pencil identity](pp26-secantgain.md) gives
\[
 \delta(\rho)=2+\dim(A^*D_0+B^*D_0)-w .
\]
Here \(A^*\) is injective on \(D_0\), because the evaluation of
\(\mathcal V\) at the two roots of \(A\) has rank two by the generic
fibre argument over \(F\). It follows that
\(B^*|_{D_0}=A^*T\) for an endomorphism \(T\) of \(D_0\).

Apply the characteristic polynomial of \(T\), homogenized in \(A,B\),
to get a nonzero form \(P\) of degree \(2w\) with \(P^*D_0=0\).
Indeed \((A^{w-j}B^j)^*\) on \(D_0\) is \((A^w)^*T^j\) by the
commuting contractions, and \(B/A\) is nonconstant. Thus \(D_0\)
comes from functionals on the divisor \(Z_0=(P=0)\), including
all multiplicities. This means exactly that it annihilates
\(P S_{c-2w}\), the kernel of restriction to \(Z_0\).

Choose an affine chart containing \(Z_0\) and denominators for both
quadratic functions avoiding \(Z_0\). The functionals in \(D_0\)
on its coordinate ring are stable under the dual multiplication
by both resulting functions. Indeed \(c-2\ge2w-1\), so restrictions
from degree \(c-2\) onto this length-\(2w\) divisor are surjective.
Contraction by either denominator, a unit there, is therefore injective
on \(D_0\). The preceding pencil identity for each function gives
the asserted stability by dividing the relation between numerator
and denominator contractions on that ring.

The algebra of the two functions on \(Z_0\) has codimension at most
one. In fact they generate \(K=k(t)\), so their irreducible
bivariate relation has degree two in each variable, by the two
field degrees. All relations are multiples of it, by primitivity
and polynomial division over the fraction field. For \(j\ge2\)
the bidegree-at-most-\((j,j)\) expressions therefore have dimension
\((j+1)^2-(j-1)^2=4j\) as rational functions. Clearing denominators
gives a codimension-one space in \(S_{4j}\). For large \(j\) its
restriction to \(Z_0\) has codimension at most one, and the denominators
are units there. As \(\mathcal V\) is base-point-free it contains a
section restricting to a unit. The product of this unit with the
algebra is annihilated by \(D_0\) by stability. This gives
\(w\le1\), a contradiction. This proves the uniqueness assertion.

## 6. A syzygy would force a projection killing four dimensions

Use independent generic cuts on \(P_v,\mathcal V\) in the \(t\)
parameter, denoting the product dimensions by \(R(i,j)\). Equations
(4), (5) and \(w\ge7\) imply
\[
           R(2,j)\ge j+\min(j,10),\qquad
           R(i,2)\ge i+\min(i,8).                             \tag{7}
\]
Indeed the projected series has at least \(a+b-(x-2)\ge17\)
residual roots in its own parameter and the locator series has at
least \(c-(m-2)\ge8\). Apply the
[generic-root argument](secant-rank.md#2-generic-roots-of-a-birational-series),
lifting one point per selected root. Both series have intrinsic
degree below the characteristic in positive characteristic.

We claim \(R(3,3)=9\). The two pencil bounds give \(R(3,3)\ge8\)
and \(R(3,4)\ge10\) by integral concavity. If \(R(3,3)=8\),
[rank-one descent](pp26-curvature.md#3-rank-one-descent-and-the-sharp-concavity-profiles)
on the locator cuts produces a syzygy direction
\((\phi_1,\phi_2,\phi_3)\) for a basis of the generic three-dimensional
cut of \(P_v\). Its scalar multipliers landing in \(\mathcal V^3\)
form a space of dimension \(m-2\). Consequently any ratio of two
independent linear combinations of the \(\phi_i\) belongs to \(K\)
and has growth at most two, by multiplying this entire space by
the two combinations. At least two independent combinations exist
by independence of the three basis elements.

By Section 5 all such ratios generate a single field \(F=k(\rho)\).
In fact the \(\phi_i\) span just two dimensions. Otherwise there
are ratios \(R,S\) to a common denominator with \(1,R,S\)
independent. Then \(S\) is a non-affine fractional linear function
of \(R\), and \(R+S\) has degree two in \(R\), contradicting the
same-field assertion for \(R+S\). Thus the syzygy gives a pair
\(u,\rho u\) in the cut, with \(u\ne0\). In particular \(F\subseteq
\kappa\) by the ratios of \(P_v\).

We may keep \(\rho\) fixed independently of the generic \(v\) and
cuts. Choose a first instance over an extension, include its coefficients
in the constants, then repeat with fresh generic parameters. Ranks
at fresh generic parameters are unchanged, and Section 5 applies over
the common extension. A fractional linear change replaces a pair by
two constant linear combinations spanning the same pair space.
After fixing \(\rho\), the subspace
\(\{u\in P_v:\rho u\in P_v\}\) loses one dimension per generic
message cut until exhausted, as each required pair of zeros is just
one scalar zero. Hence its dimension is at least \(x-2\). We have
\[
         \dim_k(P_v+\rho P_v)\le x+2,\qquad
         \dim_F F P_v\le2.                                   \tag{8}
\]
The second assertion again follows by restriction to a generic
whole fibre, as in Section 5.

### Lifting the pair to the two-row space

Write \(M_F=FW\subset\kappa^2\), of dimension \(t_0\) over \(F\).
For generic \(v\in W\), (8) says \(\det(v,M_F)\) has dimension
at most two over \(F\). This holds for **every** \(v\in M_F\):
choose an \(F\)-basis from \(W\) and use the polynomial minors of
the determinant map over \(F\). Vanishing for generic constant
combinations of a spanning set implies identical vanishing. For
two \(\kappa\)-independent vectors the kernels \(M_F\cap\kappa v\)
are disjoint. Thus \(2(t_0-2)\le t_0\), giving \(2\le t_0\le4\).

* If \(t_0=2\), all Plücker ratios belong to \(F\) by writing
  columns in an \(F\)-basis of \(M_F\). Then \(\kappa=F\), contrary
  to (3), since \(a\ge r-4\ge51\) and \(H_\rho\ge g\).
* If \(t_0=3\), the generic determinant kernel is \(Fv\).
  Indeed for two independent vectors their disjoint kernels cannot
  both have dimension at least two. Rank two somewhere gives rank
  two generically.
* If \(t_0=4\), choose \(\kappa\)-independent \(u_1,u_2\in M_F\).
  Their kernels each have dimension two and together exhaust \(M_F\).
  Hence \(M_F=Iu_1\oplus Ju_2\) for \(F\)-spaces \(I,J\subset\kappa\)
  of dimension two containing 1. Taking determinants against
  \(u_1+u_2\) gives \(\dim_F(I+J)\le2\), so \(I=J\). Taking them
  against \(u_1+\alpha u_2\) for \(\alpha\in I\) gives
  \(\alpha I\subseteq I\). Thus \(I\) is a field by finite
  dimensionality. Plücker ratios then lie in \(I\), hence
  \(\kappa=I\) is quadratic over \(F\).

For the two remaining cases set \(W'=W+\rho W\). For generic
\(v\in W\), its polynomial components in \(z\) have exact degrees
\(a,b\) and no common zero, by the hyperplane argument of Section 4.
If \(\eta v\in W'\) for \(\eta\in\kappa\), then the pole divisor
of \(\eta\) is bounded by that of \(\rho\) on the \(z\)-line.
At a finite point use the component which is a unit there.
At infinity use the exact degree of a component and the bound of
that degree plus the pole order of \(\rho\) on the corresponding
component of \(W'\). For \(t_0=3\) we already know \(\eta\in F\),
so \(\eta\) is a linear combination of 1 and \(\rho\), since pulling
back pole divisors preserves the order inequality. For \(t_0=4\)
the degree of \(\rho\) on the \(z\)-line is two, allowing at most
three dimensions of \(\eta\) by clearing its pole divisor.

Thus the kernel of \(\det(v,-)\) on \(W'\) has dimension at most
three, and its image has dimension at most \(x+2\) by (8).
Since \(x<r_0\), this yields \(\dim W'\le r_0+4\).
The subspace
\[
        W_3=\{u\in W:\rho^j u\in W\quad(0\le j\le3)\}
\]
then has codimension at most twelve in \(W\). Indeed if \(S\subset W\)
is the previous chain subspace, its next step pulls back
\(\rho W\cap S\) under multiplication by \(\rho\), losing at most
four dimensions since \(\rho W+S\subset W'\).

By (2) the space \(W_3\) retains rank two over \(\kappa\). Otherwise
a nonzero determinant coordinate annihilating its line and nonzero
on \(W\) would have rank at most twelve on the original \(U\).
Thus one can choose \(u\in W_3\) avoiding proportionality to every
nonzero label difference. The projection \(\det(u,-)\) keeps
every label distinct but kills the four independent vectors
\(u,\rho u,\rho^2u,\rho^3u\) of \(W\). This violates (5)'s lower
bound, which holds for every separating projection by (1).
The claimed \(R(3,3)=9\) follows.

## 7. Contraction and verification

Use (7), \(R(3,3)=9\) and the [integral propagation argument](pp26-secantgain.md#3-a-rank-formula-and-its-path-count)
with the indices exchanged. The simultaneous lower profile is
\[
 L(i,j)=
 \begin{cases}
 i+j-1&\min(i,j)=1,\\
 j+\min(j,10)&i=2,\\
 i+\min(i,8)&j=2,\\
 i+j+\min(i+j-3,j+4,8)&i,j\ge3 .
 \end{cases}
\]
The filtration (1) and [degreewise contraction](pp26-sandwich.md)
use degree zero \(j\), degree one \(ij-L(i,j)\), and ordinary Pascal
contraction in all higher orders. The sum of this numerical majorant
satisfies
\[
 F(i,j)=F(i-1,j)+F(i,j-1)-(L(i,j)-L(i-1,j)-1),
 \quad F(1,j)=j,\quad F(i,1)=1 .
\]
Here the difference is taken after substituting the degree-one
majorant. It does not compare increments of the actual ranks to
increments of their lower bounds.

Put \(t_*=x+m\) and
\[
 C_i(b)=\sum_{j=3}^b\binom{t_*-i-j}{x-i}
       =\binom{t_*-i-2}{x-i+1}-\binom{t_*-i-b}{x-i+1}.
\]
A unit cost at \((i,j)\) removes \(\binom{t_*-i-j}{x-i}\)
paths. The row-two cost \(\min(9,j-1)\) leaves the first two terms
below by the hockey-stick identity. For \(i\ge3\), the column \(j=2\)
costs one through row eight. From \(j=3\) onward, row three costs
two through column eight and one at column nine. Subsequent rows
through seven cost one up to column \(11-i\). Therefore
\[
 \begin{aligned}
 M\le F(x,m)
   ={}&\binom{t_*-2}{x-1}+\binom{t_*-11}x
       -\sum_{i=3}^8\binom{t_*-i-2}{x-i}\\
    &-C_3(8)-C_3(9)-\sum_{i=4}^7 C_i(11-i).
 \end{aligned}
\]
Over \(55\le r\le79,\ r-3\le x\le r-1,\ m=135-r\) the maximum is
\[
             149419111506811486334358879571507720698<B
\]
at \(r=68,x=m=67\). This contradiction proves \(K_U\subseteq K_V\)
and finishes the proof.

### Reproduction and scope

~~~sh
python3 -B scripts/probes/probe_pp26_fieldrigidity.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeFieldRigidity.lean
~~~

The Lean module proves the two-projection dimension bound, the bound
after enlargement, the chain inequality in arbitrary ambient dimension,
the four-dimensional kernel contradiction, the spare-site arithmetic
and the numerical comparisons. Its axiom reports use only the standard
three axioms. The Python verifier checks all 25 dimension splits,
450 small-coordinate ranks, the binary first-exit sum, all cubic
comparison cells, and 75 projected bounds against the full graded
recurrence. The geometric arguments, class estimates, choice of
generic projections and application to actual lists are written
proofs. No finite sample of subspaces is used to assert a generic rank.
