# Why unmarked sites obstruct a finite Hermite cutoff

The [signed dimension argument](mca-signed-dimension.md) uses an
auxiliary degree large enough for simultaneous Hermite interpolation.
A tempting improvement is to lower this degree and save the number
of missing coefficients on columns with high value exponent. This
fails even at the half-rate length, over every smooth sponsor grid
with a subgroup domain or its coset. Below, each row has an actual
nonjoint agreement set. The equation in the example is reducible
and has order zero in the positive jets. This refutes a proposed
general dimension lemma. It leaves open refinements using strict
assignment to an irreducible differential equation.

## The proposed correction

Use an auxiliary cutoff $H_0$. At one row a dual functional on the
marked Taylor coefficients is given by the sum of residues against
a rational function $u_i$ with poles only at that row's marks, of
orders at most $q_y$. Killing polynomial row outputs of degree below
$H_0$ requires degree at infinity (numerator minus denominator) less
than $-H_0$. Killing the local marked images makes
$c=E^{\mathsf T}u$ polynomial, where E is the matrix of the retained
independent evaluations. Indeed testing the individual columns
against local powers detects every principal part.

A column of jet degree t has $\deg c_j<Dt-H_0$. Order columns by
increasing t and keep the last monomial of f times each inner
monomial as a pivot. Its coordinate is determined by earlier ones
using $c(fm)=0$. When earlier coordinates vanish one can replace
the value jet Y by $Y-L_y(Z)$ in the current column without
changing its c entry. For value exponent s, **marked** summands
then have order at least $s-q_y$. If that held for the whole sum
when positive, each nonpivot would save at least

    min((Dt−H₀)₊, Σ_y (s−q_y)₊)

in the dimension of the common annihilator. With $H_0=D$, $q_y=1$
and $\delta=dD$ this would add the sum of these savings to

    M A − D(J−J′) + Kδ − Σ_y [R(1)−R′(1−g_y)].                 (1)

To see the sign, polynomial coefficients of degree below $H_0-Dt$
give $(H_0-Dt)_+$ parameters. The inner term is
$(H_0-D(d+t'))_+$. The difference between these counts and the
signed lengths is the total degree allowance for the nonpivot
entries of c. Subtracting an upper bound for the common annihilator
leaves exactly the proposed saving. But at an unmarked row $u_i$
is only regular and the centered value can be a unit. In fact the
corrected comparison can be positive when no proper section exists.

## Three groups on a smooth domain

Let $n=4m=2^{30}$ and $D=2m-1$. On a multiplicative subgroup or
coset of size n, the map $x\mapsto x^m$ has four values with m
preimages each. Call three values a, b and c. Reserve 48 sites
in the fourth fiber and let C be $X^{47}$ times the product of
$X-y$ over the other $m-48$ sites of that fiber. Thus $\deg C=m-1$.
Use the three messages

    P₁ = 0,    P₂ = C(X)(X^m−a),    P₃ = C(X)(c−a)(X^m−b)/(c−b).

Each has degree at most D. Give each message sixteen scalar labels in
successive groups 1–16, 17–32 and 33–48. On the first three fibers
set the received line constant at the coincident pair's value,
respectively for pairs (1,2), (1,3) and (2,3). At a root of C on the grid
set the received line to zero. At the reserved site assigned to
label z from group i set the received line to $P_i(y)+Z-z$.

Each label has at least $3m-47=805306321$ hits, counting the two
pair fibers, the common roots and its reserved site. Keep exactly
$A=727690000$ marks per label, including its reserved site and
otherwise only hits with zero slope. These marks alone are nonjoint.
The slope word is zero on more than D of the marks and one at the
reserved site. Extra agreements can be ignored.

Take the outer space of $Z^aY^t$ with $a+t\le16$, $t\le3$ and
$f=\prod_{i=1}^3(Y-P_i)$. Its multiples are f times scalar polynomials
of degree at most 13. On division by f the remainder still has total
degree at most sixteen and Y-degree at most two. In fact the remainder
must vanish for any section vanishing on the rows. To prove this let
$Q(Z,Y)$ be such a remainder over the rational function field.
Its restriction at $Y=P_i$ is a common constant times the monic
polynomial of that group's sixteen labels, since its leading $Z^{16}$
coefficient is independent of Y. Its $Z^{15}$ coefficient is affine
in Y. The three label sums are 136, 392 and 648. A nonzero leading
coefficient would imply $P_3=2P_2$, impossible at the first fiber.
Thus all restrictions vanish identically. Three distinct Y values
force $Q=0$.

Consequently $N=62$, $K=14$, $M=48$, $J=88$, $J'=0$ and
$\delta=3D$. The rank $R(1)$ is seventeen, from the scalar powers.
At all but the 48 reserved sites f has positive chart order.
At a reserved site the line has slope one so f has chart order
zero and the inner rank is fourteen. Expression (1) is therefore

    48·727690000 − 46(2m−1) − (17·4m−48·14) = −8020552242.

The fifteen nonpivots of degree two would each save D, since
$n>D$. The proposed corrected surplus is $32511423>0$,
contradicting the exact kernel just proved. The obstruction survives
without involving derivative columns. It says nothing about a budget
violation, since 48 labels are far below B.

[The Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaDualObstruction.lean)
proves the three-group rank assertion in `full_rank` over any field
with the stated degree bounds and nonaffine label sums. Apply it to
the rational function field and ordinates $0,P_2,P_3$. The theorem
`signs` checks the two integer margins. The grid construction and
the interpretation of the proposed dual estimate are written here.
