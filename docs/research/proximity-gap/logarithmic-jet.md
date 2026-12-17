# A logarithmic derivative for a linear factor in the second jet

For a separant with one linear factor in the second derivative, **two
polynomial divisibility tests** suffice to bound the whole regular
population on the equation. They let us replace the third derivative
by a logarithmic derivative. The change of coordinates takes place
in the function field, so even solutions on which its inverse is
undefined are counted. This is a written result with exact checks.

## Hypotheses and conclusion

Take one centre on an injective grid of length $n=2^{30}$ over a
prime field $p\ge P_{\rm BLS}$, any positive finite width and the
[packed field](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
$F$. Put $K=F(X)$ and
$$
 k=2^{29},\qquad D=k-1,\qquad A=722375000,\qquad L=k+4 .
$$
Use $y=Y_0,v=Y_1,h=2Y_2,s=6Y_3$ for the ordinary jets. Let
$$
 H=B Y_4-(C_2s^2+C_1s+C_0)/24
$$
be primitive over $F[X]$ and irreducible in the Hasse jets over $K$.
Use the following restrictions.

* The exact jet degree is $24\le d\le27$, the exact weight for weights
  $(0,1,2,3,4)$ is eleven, and the discounted degree $\Delta$ for
  weights $(1,D,D-1,\ldots,D-4)$ including $X$ is at most $31275506287$.
* $B=EP$, where $P=Mh-N$ and $E,M,N\in K[y,v]$ with $EM\ne0$
  and $\gcd(M,N)=1$. The $C_i\in K[y,v,h]$ have respective
  $h$-degrees at most $0,2,3$ in the order $C_2,C_1,C_0$.
* Put $D_0=\partial_X+v\partial_y+h\partial_v$,
  $T=D_0P$ and $A_*=D_0M+T_h$. Require
  $$
  \begin{aligned}
    P&\mid MC_1-2C_2T,\\
    P^2&\mid C_2T^2-MC_1T+M^2 C_0+EP(MD_0T-A_*T).
  \end{aligned}
  $$
  Either check can be done in $K(y,v)[h]$. Primitivity of $P$
  and Gauss's lemma give divisibility in $K[y,v,h]$.

Count distinct packed polynomials $f$ of degree at most $D$ satisfying
$H(X,j_4 f)=0$ identically, regular in the sense that
$B(X,f,f',f'')\ne0$ in $K$, and having at least $A$ agreements.
For each choose $A$ marked hits and put
$$
 u=\Delta+A-D+4-\sum_{\rm marks}g_a
$$
using the [forward orders of this factor](saturated-contact.md#1-a-sharp-contact-inequality).

| Population on this fixed equation | Upper bound |
|---|---:|
| $u<A-D$ | 110492080451826223737661327399002128640 |
| All regular listed words | 111529704321333818221755722412824543488 |

Both bounds are below the [residual requirement](residual-synthesis.md)
$146759943553630590310599705471681762236$. The test imposes no
variance, grade, minimum positive-slot length or determinant hypothesis.

## Clearing the logarithmic derivative

Work on the original graph over $K$, with free coordinates $y,v,h,s$
on $B\ne0$ and trajectory derivation
$$
 \mathcal D=D_0+s\partial_h+
 \frac{C_2s^2+C_1s+C_0}{EP}\partial_s.
$$
In its function field put
$$
 z=\mathcal D P/P,\qquad J=Pz-T,\qquad R=EM,\qquad
 \mathcal V=R\mathcal D.
$$
Since $\mathcal D P=Ms+T$, the inverse substitution is $s=J/M$.
On coefficients in $K$, $\mathcal V$ acts by $R\partial_X$.
The other images are $\mathcal V y=Rv,\ \mathcal V v=Rh$,
$\mathcal V h=EJ$. Using
$\mathcal D^2P=M\mathcal D s+A_*s+D_0T$ gives
$$
 \mathcal V z=\frac{\mathcal N}{P^2}-Rz^2,\qquad
 \mathcal N=C_2J^2+MC_1J+M^2C_0+EP(A_*J+MD_0T).
$$
The quadratic coefficient of $\mathcal N$ in $z$ is $C_2P^2$.
The linear one is $P(MC_1-2C_2T)+EP^2A_*$. Its constant
coefficient is the second dividend in the test. This proves both
the equivalence with regularity of $\mathcal D z$ at $P$ over
$K(y,v)$ and polynomiality of $\mathcal V$ on $K[y,v,h,z]$.

For a concrete example take $E=M=1$, $P=h-y$ and
$$
 C_2s^2+C_1s+C_0=(s-v)^2+Ph+P^2(v^7+y^{d-2}).
$$
Here $T=-v$, $A_*=0$, $D_0T=-h$ and $\mathcal V z=v^7+y^{d-2}$.
The numerator modulo $P$ is $(s-v)^2$, so the equation is primitive
and irreducible. Its weight is eleven and its degree is $d$.
Adding one to $C_0$ preserves these degree and irreducibility
conditions but makes the second divisibility test fail.

## Three simultaneous degree bounds

Each row gives a grading and the maximum increase on applying
$\mathcal V$ or multiplying by $R$ or $\mathcal D R$.

| $y$ | $v$ | $h$ | $z$ | Increase |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | $d-2$ |
| 0 | 1 | 2 | 1 | 6 |
| 0 | 0 | 1 | 1 | 1 |

In either of the first two rows write $b$ for the grade of $P$,
$a$ for the grade of $h$, and $j$ for that of $z$. Then $M$ has
grade at most $b-a$ and $D_0$ raises grade by at most $j$.
Thus $T,J$ have grade at most $b+j$, and $A_*$ at most $b-a+j$.
The caps on $EP$ are $(d-1,7)$. Those on $C_2,C_1,C_0$ are
$(d-2,5),(d-1,8),(d,11)$. Consequently all five terms in
$\mathcal N$ have grade at most $2b+d-2$ in the first row and
$2b+7$ in the second. Division by $P^2$ subtracts $2b$ by
additivity, and $\partial_z$ subtracts $j$.

In the last row $T,J$ have degree at most two, $A_*$ at most one,
and $D_0T$ at most three. Thus $\mathcal N$ has degree at most
four and its quotient at most two. Finally $R$ has caps
$(d-2,5,0)$ and $\mathcal D R=D_0R$ has caps $(d-2,6,1)$.
This proves the claimed increments also for $Rz^2\partial_z$,
$R D_0$ and $EJ\partial_h$.

For $c_i=\mathcal D^i y/i!$, the recurrence
$$
 (i+1)R^{i+1}c_{i+1}=
 \mathcal V(R^i c_i)-i(\mathcal D R)R^i c_i
$$
puts $R^i c_i$ in $K[y,v,h,z]$ with caps
$(1+i(d-2),6i,i)$ through $i=k+3<p$. Let $\ell=mL$.
Products of at most $m$ coefficients through this index, all
multiplied by $R^\ell$, therefore have caps
$$
 \ell(e,6,1),\qquad e=d-2+1/L.
$$
Indeed the sum of indices is at most $\ell$, leaving a nonnegative
power of $R$, and the starting factors $y$ cost at most $m$ in the
first grading.

## Counting in the original coordinates

Take any finite set of $N_0$ such solutions with $u<A-D$.
Their marked orders sum to more than $\Delta+4$. Since
$p>\max(k+3,\Delta+4)$, the [rank identity](saturated-contact.md#2-detecting-the-kernel-with-only-r-rows)
makes $c_k,\ldots,c_{k+3}$ local parameters on the original graph at
each solution. These functions vanish there by the degree bound on $f$.

The product span considered above **before multiplication** has dimension
at least $N_0m^4/24+O(m^3)$. Indeed the coordinates $c_0=f(X)$ are
distinct in $K$. Choose a polynomial in $c_0$ of degree at most $N_0-1$
for each point taking value one there and zero at every other point.
Multiply each by all monomials of degree at most $m-N_0+1$ in the
four parameters. In a putative relation take the smallest parameter
degree occurring and pass to that homogeneous part in each local ring.
Only the corresponding separator survives and distinct monomials of
that degree are independent in the associated graded polynomial ring.

**This also counts solutions with $M=0$ in $K$.** Independence holds
in the original function field. The rational substitution $s=J/M$
is a field isomorphism, and multiplication by the same nonzero
$R^\ell$ is injective on that field. Neither operation requires evaluating
the inverse substitution or the cleared functions at the points.

For the upper bound divide exponents by $\ell$. Write $H_0,Z$
for the scaled exponents of $h,z$. They vary in the unit triangle
$H_0,Z\ge0,\ H_0+Z\le1$. The scaled $v$ exponent varies from zero
to $W=6-2H_0-Z$ and the scaled $y$ exponent from zero to
$e-H_0$ minus the scaled $v$ exponent. The latter maximum is
nonnegative throughout. Comparing the leading lattice volume with
the lower dimension gives
$$
 N_0\le24L^4\int W(e-H_0-W/2)\,dH_0\,dZ=L^4(60e-170).
$$
The means of $W,H_0W,W^2$ on the triangle are $5,19/12,151/6$.
This proves the first bound, maximized at $d=27$.

## All deficits and a separate determinant alternative

Use the [all-grade cofactor calculation](linear-denominator.md#4-including-every-deficit)
with the following splits. It applies to any last-linear factor with
these degrees. Only the complementary population uses this step.
The direct bound above covers $u<U_d$ because $U_d<A-D$.

| $d$ | $U_d$ | Cofactor margin | Direct bound plus cofactor |
|---:|---:|---:|---:|
| 24 | 10000000 | 67095 | 96457183183423847562629917765494869248 |
| 25 | 8000000 | 525573 | 101481356896060504449005185981271427328 |
| 26 | 5000000 | 45579 | 106505530608697161335380454197047985408 |
| 27 | 3000000 | 625448 | 111529704321333818221755722412824543488 |

For clarity, set $\eta=A-D+4-U_d$ and use support
$(480000,355147,645868,66492,2256774)$ in order, weight, degree,
last exponent and grade. The source surplus $S$ and mass $M_d$
with shifts $i(11,d,1,3d)$ for $i\ge1$ give the positive margins
$\lfloor(S-1)/M_d\rfloor-\eta$ shown above. Every degree-$d$
factor has grade at least $3d$. The [cofactor argument](critical-product.md#one-cofactor-for-all-choices-of-hits)
therefore puts all words of $u\ge U_d$ on one proper section, since
their summed contact is at most $\Delta+\eta$. Its
[regular section charge](primary-w-half.md#regular-proper-sections) is
$$
 \left\lceil (8/3)(k+80)^3\phi(d,11;645868,355147)\right\rceil .
$$
Here $d\ge12$, the section caps are below $k-2600$,
$6A\ge n$ and $10(A-k)\ge n$.

For comparison, suppose a fixed equation with the base field,
degree, weight and discounted degree hypotheses has $B$ independent
of $s$. Assume also the minimum positive-slot length six on weight
eleven from [movable branches](movable-branches.md). If any of the
three shifted determinants there is nonzero at $U_d$, the
[four-coordinate bound](movable-branches.md#cubic-growth-at-every-grade)
applies directly. That count uses only nonvanishing and $B_s=0$
once nonvanishing is known. If all three vanish, the direct bound in
this note applies **provided** the displayed factorization, coefficient
caps and divisibilities hold. Taking the larger of those two prices
for $u<U_d$ and adding the cofactor once gives at most
$123458550372281546404779943183774056448$. The alternatives concern
one fixed equation. No implication from determinant vanishing to
divisibility or classification of residues is assumed or proved.

## Replay

The [standalone check](../../../scripts/probes/fourth_order_lists/logarithmic_jet.py)
verifies the numerator expansion, grading inequalities, moments,
margins and charges. It uses the source surplus and masses as numeric
inputs. The [cofactor probe](../../../scripts/probes/fourth_order_lists/movable_branches_population.py)
recomputes the underlying support counts. Neither check establishes
that a given unknown equation satisfies the test.

    python3 -B scripts/probes/fourth_order_lists/logarithmic_jet.py
    python3 -B scripts/probes/fourth_order_lists/movable_branches_population.py
