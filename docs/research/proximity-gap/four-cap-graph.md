# Four caps on a quadratic Taylor graph

Let $k=2^{28}$, $n=2^{30}$, $p\ge P_{\rm BLS}$ prime and
$k<A\le n$ with $7(A-k)\ge n$. Work in the
[packed scalar setting](finite-taylor-graph.md#counting-on-the-graph)
over $K=F(X)$. Suppose an irreducible order-four equation $H$ has
total jet degree at most 23, derivative weight at most 11 and
last degree two. Let $t$ be the total degree of a jet monomial and
$x$ its degree in the four positive slots. Assume also
$\deg_{t+4x}H\le40$.

The number of degree-below-$k$ polynomial trajectories with at least
$A$ agreements on the regular open $H=0$, $H_{Y_4}\ne0$ is at most

$$
 \boxed{\frac{1735712590226863259722256937536339459299515979181}
              {11390625000}<29348\,k^4.}
$$

This written estimate concerns a single retained equation. Any
deletion, exceptional or singular charges are separate. We bound
the ordinary degree $e$ of the finite Taylor graph through $c_{k+400}$
including the powers of $Y_0$ through 2401. The displayed bound is
below $2^{254}<p$, so the [graph counting argument](finite-taylor-graph.md#counting-on-the-graph)
applies once the degree bound has been proved.

## The filtration

Integrality gives a further cap $t+3x\le35$. For $x\le4$ use
$t\le23$, and for $x\ge5$ subtract $x$ from $t+4x$. Keep the four
caps in the order $(t,t+3x,t+4x,w)$, where $w$ is derivative weight.
Use $\epsilon=1/100$ to put the filtration direction strictly inside
a chamber. In the notation of [finite Taylor graphs](finite-taylor-graph.md#differentiation-and-vanishing)
write $z=Y_4$, $S=H_z$, $R=\mathcal P H$, $B=H_{zz}$,
$U=\mathcal P S$, $W_1=R_z$, $Z=\mathcal P R$.
Use the symbol of each form also for its assigned cap vector.

| Form or level | Total | $t+3x$ | $t+4x$ | Weight |
|---|---:|---:|---:|---:|
| $H$ | $23+\epsilon$ | 35 | 40 | 11 |
| $S$ | $22+\epsilon$ | 31 | 35 | 7 |
| $R$ | $23+\epsilon$ | 38 | 44 | 12 |
| $E$ (also $U,W_1$) | $22+\epsilon$ | 34 | 39 | 8 |
| $B$ | $21+\epsilon$ | 27 | 30 | 3 |
| $Z$ | $23+\epsilon$ | 41 | 48 | 13 |

Indeed $\mathcal P$ raises the caps by at most $(0,3,4,1)$ and
$\partial_z$ saves $(1,4,5,4)$. Thus $B+R=S+E$ and $B+Z=2E$.
Adjoin $t_1=BR/S$ at cost $E$ and filter polynomials in the slots
and $t_1$ at level $l$ by the componentwise cap $lE$.
The [quadratic ladder recurrence](separant-ladder.md#why-adjoin-several-fractions)
increases the level by at most one under
$\mathcal V=S\mathcal P-R\partial_z$. In particular
$(\mathcal PB)R$, $BZ$, $t_1 W_1$ and $t_1(U-t_1)$ fit $2E$,
and $H_{zzz}=0$.

Set $L=k+1000$, $h=k+396$. As in the finite graph proof, after
multiplying the coordinates including one by $S^h$, all fit level
$L$. In fact $N_j=S^j c_{4+j}$ fits the caps of $z$ plus $jE$,
$0\le j\le h$, and $(L-h)E$ covers the added powers of $Y_0$.
Use the same formal word construction before deformation. Each
raising or last partial prepends a letter with the indicated cap
change. Discard words with a negative suffix cap or ending in three
last partials. All discarded words vanish on specialization. With
$u=R/S$ set
$$
 T_0=U-Bu,\qquad Q_0=W_1-Bu,\qquad
 F_0=Z-(U+W_1)u+Bu^2 .
$$
The [weighted recurrence](finite-taylor-graph.md#differentiation-and-vanishing)
gives weight at least $j$ for $N_j$ with weights $(3,1,1,2)$ on
$(S,T_0,Q_0,F_0)$ and coefficients polynomial in the symbols,
slots and $u$. Thus each cleared coordinate has weight at least
$h$. Both presentations are identities after clearing $S$, so
independent substitutions for the word symbols preserve them.
No derivative of a generic substitute is taken.

## Cover and boundary

Over an algebraic closure use $Y_i=V_i^M$, $M=36000$, and multiply
all assigned caps by $M$. Replace the finitely many word symbols
by independent generic polynomials in the covered slots in their
scaled caps. Homogenize using four slack variables $a,b,c,d$
with degrees the first, fourth, second and third unit vectors,
respectively. The remaining degrees are
$$
 \deg V_0=(1,1,1,0),\qquad \deg V_i=(1,4,5,i)\quad(1\le i\le4).
$$
Filling each slack uniquely identifies a cap space with a graded piece.

Use the open subset of affine nine-space where the cone generated
by the nonzero coordinates' degrees contains $E$. The
[verifier](../../../scripts/probes/fourth_order_lists/four_cap_graph.py)
checks every independent four-column basis by Cramer's rule.
There are 22 containing $E$, all with strictly positive coordinates
for $E$. This suffices since any conic representation can be reduced
to independent columns and completed to a basis. Hence the open
is a union of coordinate patches, each scaling orbit has dimension
four, and every complementary support has closed cone missing $E$.
The nonzero absolute determinants have least common multiple 360.
After scaling by $M$ every nonnegative basis representation used
here gives integral monomial exponents.

On this open, $S,R,E,Z$ all have available monomials, meaning the
corresponding generic coefficients can prescribe any value at
the point. The only supports without an available $H$ are
$$
 \{a,d,V_0,V_2\},\qquad \{a,V_0,V_1,V_2\},\qquad
 \{a,d,V_0,V_1,V_2\}.
$$
The exceptional strata have dimension at most five. In particular
$H$ and the pair $H,S$ cut in codimensions at least one and two
on the open. Away from these strata this follows by independent
values, and on them the strata already have codimension at least
four. These bounds are for generic coefficients by taking the
incidence set in points and coefficients and bounding its generic
fibre. They give Koszul exactness in positive degrees there by
regularity of the ambient ring.

Now consider the five homogeneous equations
$$
                  H=S=R=W_1-U=BZ-U^2=0 .                     \tag{1}
$$
On the exceptional strata $S=R=0$ alone leaves dimension at most
three, too small for a scaling orbit. Elsewhere if $B=0$, also
$U=W_1=0$. The five independent values $H,S,R,U,W_1$ exclude
every stratum of dimension at most eight by the same orbit argument,
even when $B$ is structurally absent. On the full support $B=0$
costs one more condition, excluding it too. For $B\ne0$ the five
conditions are independent using $H,S,R,W_1,Z$. This again excludes
all proper coordinate strata. In the affine chart $a=b=c=d=1$
each of these five forms can prescribe arbitrary first derivatives
conditional on its value, since the scaled caps include one and
all linear monomials. With $B\ne0$ singularity would impose a
further condition on the five-dimensional chart. Thus the generic
zeros there are finite and simple, and on the open (1) has exact
Koszul complex in positive degrees.

For all three complexes the positive homology is finitely generated
and supported on the complementary coordinate subspaces. Its pieces
of degree $MsE$ vanish for large $s$. Indeed the intersection of
their coordinate ideals has a power annihilating each module.
Filter by successive multiplication by those ideals, repeated
sufficiently often. Every quotient has finitely many homogeneous
generators over a coordinate subspace ring. Each fixed shift of
$MsE$ eventually misses that ring's cone. This proves the assertion
also for any fixed shifts.

Consequently the quotient dimensions on the diagonal are the
respective backward differences of the ambient count. For (1)
the dimension equals the number of affine zeros for large $s$.
The kernel of restriction to the simple orbit closures is supported
on the complement by reducedness on the open, so its pieces vanish
as above. A homogeneous form on each orbit is determined by its
value on the affine representative. Conversely fixed affine point
separators homogenize to every sufficiently large diagonal degree
using the four slacks. This proves surjectivity.

## Hilbert calculation

For caps $(T,C,D,W)$ write $\alpha=(C-T)/3$, $\beta=D-C$,
$\rho=D/5$. At $E$ these equal $4-\epsilon/3,5,39/5$, with
$W=8$. We use only a neighborhood of this ray. In the scaled
diagonal degrees and all shifts by scaled vectors from the table,
$\alpha,\beta,\rho,W$ are multiples of twelve. For positive-slot
length $x$ the exact number of choices in slot zero is
$$
 T+1-x-3(x-\alpha)_+-(x-\beta)_+
             +4(x-\rho)_++(x-\rho-1)_+ .
$$
This follows by clipping $1+\min(T-x,C-4x,D-5x)$ at zero.

For integral $s\ge0$, summing $(x-s)_+$ over positive-slot
exponents of weight at most $W$ gives the coefficient of $q^W$ in
$$
 \sum_{i=1}^4
 \frac{(-1)^{i-1}q^{i(s+1)+i(i-1)/2}}
 {(1-q)(1-q^i)^2\prod_{j=1}^{i-1}(1-q^j)
                    \prod_{j=1}^{4-i}(1-q^j)} .
$$
Indeed expand $\prod_{i=1}^4(1-yq^i)^{-1}$ in partial fractions
in $y$, then sum the length weights against $(q^i)^x$ and include
the slack factor $(1-q)^{-1}$. Each denominator factor divides
$1-q^{12}$. On the shifted diagonal the coefficient indices have
fixed residues and each is eventually positive or negative with
strict leading sign. Expanding after clearing to powers of
$1-q^{12}$ therefore gives a common polynomial in the caps for
all shifts at large levels. The degree-five part of this excess
count is $P(W,s)/5!$, with
$$
 P(W,s)=\sum_{i=1}^4
 \frac{(W-is)_+^5}{i^2\prod_{1\le j\le4,\ j\ne i}(j-i)} .
$$
Only the pole at one has order six. Similarly the number of
positive-slot choices has leading term $W^4/(24\cdot4!)$.
Thus the normalized degree-five part of the ambient count is
$$
 V=\frac{5TW^4-(25/12)W^5}{24}
          -3P(W,\alpha)-P(W,\beta)+5P(W,\rho).
$$
Use its polynomial on the chamber at $E$ for every polarization,
even in directions lying outside that chamber. Write $\Phi$ for
the symmetric five-linear form with diagonal $V$. The verifier
also recomputes each polarization by fifth differences of exact
lattice counts at levels 2000 and 3000.

Set $T_0'= \Phi(H,E,E,E,E)$, $T_1'=\Phi(H,S,E,E,E)$ and
$J=\Phi(H,S,R,E,2E)$. The one- and two-equation quotients at
level $s$ have leading terms $M^5T_0's^4/4!$ and
$M^5T_1's^3/3!$. The fifth difference for (1) gives exactly
$M^5J$ affine zeros. By [leading coefficient reduction](separant-ladder.md#leading-coefficients-of-monomials-in-the-fractions),
the constant power of $t_1$ uses the first quotient and every
positive power uses the second at the residual level, since
$St_1=BR$ preserves assigned caps. Summing gives a ladder
dimension at level $l$ at most
$M^5(T_0'+T_1')l^4/4!+O(l^3)$.

## Subtracting jets and specializing

Lift each simple zero to $u=U/B$. Since $t_1=Bu$ and $B$ is
a unit here, locally use $H=R-Su=0$ in the six affine variables.
Adding
$$
     S,\qquad T_0=U-t_1,\qquad Q_0=W_1-t_1,\qquad
     BF_0=BZ-(U+W_1)t_1+t_1^2
$$
and eliminating $u$ recovers (1) with an invertible pivot.
Transversality gives a smooth fourfold with these four regular
parameters. As $S$ is a parameter this germ lies in the closure of
the open graph. Multiplication of $F_0$ by a unit preserves its
weighted ideal. Each displayed parameter fits the ladder level
given by its local weight $3,1,1,2$, respectively.

At every point take the quotient by parameter monomials of weight
at least $rh$. Its length is $(rh)^4/(6\cdot4!)+O(r^3)$ by counting
monomials in completed regular coordinates. All these quotients
are reached simultaneously from level $rL+O(1)$. Multiply each
lower-weight parameter monomial by a fixed affine separator of
its point. The shared parameters vanish at all points. At the
chosen point the product agrees with the monomial up to higher
weight and elsewhere it has strictly higher weight. This triangular
matrix has identity diagonal blocks, proving surjectivity with an
offset independent of $r$. Every product of $r$ cleared coordinates
vanishes in the quotients, even after multiplication by any cover
residue $\prod V_i^{a_i}$ with $0\le a_i<M$. These residues also
cost only a bounded level offset.

Finally compare the rank of these products and their residue
multiples with the actual graph. Clear any remaining denominators
by a common power of $S$. At ordinary degree cutoff $N$ containing
all resulting columns, append multiples of $H$ through multiplier
degree $N-M(23+\epsilon)$. These appended columns have constant
rank by injectivity. Generically $H$ has exactly the stated scaled
total degree because the pure slot-zero power is available, and
$H,S$ are coprime by the affine codimension check. Hence the
rank increase computes the generic rank modulo $H$ with $S$
inverted. Specialization cannot increase it by the minors criterion.
On the actual cover a degree drop may permit further multiples,
and localization can only lower the rank further. The actual
residue multiples give $M^5$ independent copies by freeness under
the power substitution, preserved by quotient and localization.
Multiplication by the clearing factors is invertible on the open.

The actual degree-$r$ graph space has dimension $er^4/4!+O(r^3)$
because one is among its coordinates. The generic ladder bound
less the simultaneous quotient lengths therefore gives, after
cancelling $M^5$,
$$
 e\le(T_0'+T_1')L^4-Jh^4/6.
$$
The exact triple $(T_0',T_1',J)$ has common denominator
$4860000000000$ and numerators
$(95720459165283923,86297526126907523,236350412640207646)$.
This gives the claimed bound. Run the verifier with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/four_cap_graph.py
~~~
