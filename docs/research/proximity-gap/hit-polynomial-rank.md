# Hit polynomials in the Hermite determinant

At half rate and **722,000,000 marked hits per message**, consider
all ordinary equations on the listed order-four jets in the
[Primary support](hermite-half.md#increasing-primary-multiplicity).
For every nonconstant polynomial $G$ in the four positive slots,
at least **132,311,264** of these equations are independent modulo
$G$ over the function field. If $G$ involves the last slot this
rises to **662,275,792**. The tested polynomial can have singular
points and need not vanish on all or even any of the list.

This addresses the [full-span example](hermite-hilbert-obstruction.md).
The raw rank test loses the dependence of the local substitutions
on the marked sites. Here we retain the polynomial degree of a
Taylor form after substitution. This excludes the example's full
evaluation rank on its quadratic even down to **705,770,380** hits
with a larger support. These are necessary conditions on actual
lists. They give no new unrestricted first-failure integer.

## Degrees of successive images

Use the [Hermite trajectory setup](hermite-trajectory-rank.md#the-matrix-and-the-local-ranks)
at order four, with a nonempty finite list of polynomials $f$ of
degree at most $D\ge4$ over $F$, and exactly $A>D$ selected hits
$I_f$ per word on $n$ distinct sites with a common received word.
Use $K=F(X)$. Positive interleaving width is allowed by
[scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Let $V$ be the $K$-span of the support in $Y_0,\ldots,Y_4$, of
dimension $Z$ and total degree cap $v$. Write $w_\beta=\sum i\beta_i$,
$c_\beta=D|\beta|-w_\beta$, and use the enlarged free local rank
bound $R(m)$ at positive order $m$. Put
$$
 \gamma=A-D+4,\qquad S=mAZ-\sum_\beta c_\beta-nR(m).
$$
Let $H_f=\prod_{a\in I_f}(X-a)$ and let $C_{H_f}$ be truncated
multiplication by its Hasse jet, so
$(C_{H_f}U)_i=\sum_{a=0}^i H_f^{[i-a]} U_a$.
For a word and an order $j$, take as one block of rows the
coefficients of the homogeneous form
$$
 B_{f,j}(Q)=[\text{degree }j\text{ in }U]\,
 H_f^{-m}Q(X,j_4 f+C_{H_f}U).
$$
On the polynomial coefficient module $\mathcal C$ satisfying free
forward contact $m$ at every site, all block entries of the output
are polynomials in $X$. At a hit $a$, both $f-y_a$ and $H_f$ contain
$X-a$. Their truncated jets give the free chart with integral
parameters by the product rule, as in [hit-polynomial division](moving-conormals.md#a-common-family-and-hit-polynomial-division).
The coprime hit factors give the full divisibility.

On the monomial basis of $V$, use the degree of a rational function
at infinity, namely numerator degree minus denominator degree.
The coefficient of $U^\alpha$, $|\alpha|=j$, in column $\beta$
has degree at most
$$
 c_\beta-mA+j(A-D)+w_\alpha\le c_\beta-mA+j\gamma .
$$
Indeed using $U_a$ in slot $i$ replaces degree at most $D-i$ by
degree at most $A-i+a$.

Order blocks arbitrarily, including enough to make the map injective.
One word through order $v$ suffices since $C_{H_f}$ is invertible
over $K$. At block $b$ of order $j_b$ let $W_b$ be its image over
$K$ on the joint kernel of preceding blocks, and write $r_b=\dim W_b$.
Let $h(W_b)$ be the maximum degree of its primitive Plücker coordinates.
These are the maximal minors of a basis matrix of the image after
clearing denominators and removing the common polynomial factor.
Use height zero for the zero space. Then
$$
                 S+\sum_b h(W_b)\le\gamma\sum_b j_b r_b. \tag{1}
$$

Indeed $\mathcal C$ contains the product of all site factors to
power $m$ times the free module. Its rank is $Z$ and its basis
determinant has degree at most $nR(m)$ by the
[local codimension bound](hermite-trajectory-rank.md#recovering-small-polynomial-coefficients).
Intersect it successively with the kernels. At each step the
quotient is isomorphic to the polynomial image, free over $F[X]$
and of rank $r_b$ by passage to $K$. Lifting quotient bases gives
one basis of $\mathcal C$ adapted to the filtration. Its output
matrix is block triangular. The diagonal block at $b$ spans $W_b$,
and its maximal minors are a common polynomial multiple of the
primitive coordinates by coprimality. Select $r_b$ rows there giving
a minor of degree at least $h(W_b)$. The determinant on all selected
rows therefore has degree at least $\sum_b h(W_b)$. Factoring out
the basis determinant and using the entry bounds gives at most
$nR(m)+\sum c_\beta-mAZ+\gamma\sum j_b r_b$, proving (1).

## Compulsory dimensions at a polynomial

Use caps $(v,W,c,C)$ on total degree $t$, derivative weight, last
degree and grade $3t+2x$, where $x$ counts positive slots with
multiplicity. Take any nonconstant $G\in K[Y_0,\ldots,Y_4]$ with
the corresponding four degrees $(d,w,q,\mu)$. Write $V_i$ for the
support space after subtracting $i(d,w,q,\mu)$ from the caps, and
$Z_i=\dim V_i$. Let $J$ be the last nonempty index. Each degree is
additive by multiplying highest graded parts over a domain.

Call $f$ a solver when $G(j_4 f)=0$. Let $r_i'$ and $u_i$ be the
ordinary evaluation ranks on $V_i$ for all words and for nonsolvers
respectively. Set $s_i=r_i'-u_i$. Let $p_i$ be the dimension of the
image of the all-word evaluation kernel on $V_i$ in $K[Y]/(G)$.
There is no restriction on degrees of coefficients in $X$ here,
unlike the [bounded-degree layers](hermite-layers.md). A multiple
$GQ\in V_i$ vanishes on the list exactly when $Q\in V_{i+1}$
vanishes on the nonsolvers. Thus
$$
 p_i=Z_i-r_i'-Z_{i+1}+u_{i+1},\qquad
 \sum_{i=0}^J p_i=Z-r_0'-\sum_{i=1}^J s_i. \tag{2}
$$
Also $p_i\le p_0$ by inclusion.

At a solver $f$ let $P_f$ be the first nonzero homogeneous part of
$G(j_4 f+U)$ and $t_f=\deg P_f\ge1$. Define $h_f$ as the maximum
degree of the primitive polynomial coefficients of $P_f(C_{H_f}U)$.
Choose the order in (1) as follows.

1. Take the ordinary blocks on all words. Their combined rank is
   $r_0'$ since each evaluation is scaled by a nonzero element of $K$.
2. For each $i=1,\ldots,J$ in order, choose a set $T_i$ of $s_i$
   solvers giving an evaluation basis on $V_i$ modulo the nonsolver
   rows. For each such $f$ take its block at order $it_f\le id\le v$.
3. Complete to rank $Z$ with unused blocks of orders at most $v$.

Every block in step 2 contributes at least one dimension. Indeed take
$Q\in V_i$ zero on the nonsolvers and earlier members of $T_i$ but
nonzero at $f$, possible by the relative independence. Then $G^iQ$
belongs to $V$ and vanishes on all earlier blocks. At a solver
selected in an earlier layer its order is at least $it_{f'}$,
strictly above the order then used. At an earlier solver in the same
layer the extra zero of $Q$ suffices. The present block contains the
line spanned by $P_f(C_{H_f}U)^i$. If its rank is one its height is
exactly $ih_f$, by primitivity of powers and additivity of degree
in $X$. Its net contribution on the right of (1) after subtracting
height is then $i(t_f\gamma-h_f)$.

By (2), all dimensions beyond one per step-2 block, including those
in step 3, total exactly $\sum_i p_i$. This identity allows
nonsolvers and arbitrary multiplicities at singular jets.

## Equations omitting the value slot

Suppose $G$ omits $Y_0$. Then
$$
                         h_f\ge t_f A. \tag{3}
$$
Start with primitive integral coefficients of $P_f$. At every
finite prime away from $H_f$, truncated multiplication is invertible
modulo that prime. At a root of $H_f$ the four positive output slots
are independent linear forms because the subdiagonal entries are
$H_f'\ne0$ there. Hence substitution into a nonzero polynomial in
just these slots preserves nonvanishing modulo every finite prime.
No new content occurs. In a monomial of highest derivative weight
only diagonal substitutions can contribute to the same output
monomial, since all others lower weight. Its coefficient therefore
gains the factor $H_f^{t_f}$, proving (3).

Every rank-one contribution in step 2 is now at most $-it_f(D-4)$.
A block of rank $r\ge2$ costs at most $it_f\gamma r\le
2dJ\gamma(r-1)$ after dropping its height. Each completion dimension
costs at most $v\gamma$. Discarding the negative terms yields
$$
 S\le\gamma\max(v,2dJ)\sum_{i=0}^Jp_i
 \le\gamma\max(v,2dJ)(J+1)p_0. \tag{4}
$$

For the rest of the numerical comparisons take $n=2^{30}$,
$D=2^{29}-1$ and prime characteristic at least $P_{\rm BLS}$.
At $A=722000000$ the Primary parameters are
$(m,W,v,c,C)=(2480,1843,3317,401,11681)$ and
$S=166489840945840043469739$. Using $dJ\le v$ in (4) gives bounds
$40856506,73515122,337218619$ for $J\le v,W,c$ respectively.
In fact $w\ge d$ since all slots used have positive weight.
For every fixed $d$ the coefficient in (4) increases with $J$.
It suffices to maximize $\max(v,2dJ)(J+1)$ over $1\le d\le W+1$
with $J=\min(\lfloor W/d\rfloor,L)$, using $L=W$ generally and
$L=c$ if $q\ge1$. Larger $d$ also gives $J=0$. The maxima are
$6796984$ and $1357920$. This yields the first two entries below.

| Additional condition on $G$ omitting $Y_0$ | Lower bound on $p_0$ |
|---|---:|
| None | 132,311,264 |
| $q\ge1$ | 662,275,792 |
| $q\ge1,\ d\le4$ | 674,437,237 |
| $(d,w,q,\mu)=(2,6,1,10)$ | 880,271,978 |

The last two rows use $2dJ\le8c$ and $(d,J)=(2,307)$ respectively.
In particular no nonconstant polynomial omitting the ordinate
divides all the ordinary equations.

## Keeping the negative terms when every word solves the equation

Continue to omit $Y_0$ and now assume $u_i=0$ because every word
solves $G$. Put
$$
 M=\max(v\gamma,dJ(A+\gamma)),\qquad
 \mathcal L=\sum_{i=1}^J Z_i .
$$
Assign each selected block in step 2 a contribution $-i(D-4)$.
This is an upper bound at rank one. At higher rank the additional
amount needed is at most
$$
 it_f\gamma r+i(D-4)\le dJ(A+\gamma)(r-1),
$$
using $r\le2(r-1)$ and $2\gamma+D-4=A+\gamma$.
Thus $S\le M\sum_i p_i-(D-4)\sum_{i=1}^J i s_i$.
Now $s_i=Z_i-Z_{i+1}-p_i$ by (2). Telescoping gives
$$
 S+(D-4)\mathcal L
 \le\sum_{i=0}^J (M+(D-4)i)p_i,\qquad
 p_i\le\min(p_0,Z_i-Z_{i+1}). \tag{5}
$$

For $G=Y_2Y_4-\lambda Y_3^2$ with $\lambda\ne0$, the Primary
calculation gives
$$
 Z=50822371600969,\quad Z-Z_1=640161521829,\quad
 J=307,\quad \mathcal L=3156320494289292 .
$$
At $A=722000000$, $M=614073201481$. Using $p_i\le p_0$ alone
gives $p_0\ge8675437566$. Using all layer caps and integer bisection
in (5) gives
$$
 p_0\ge10909201760,\qquad r_0'=Z-Z_1-p_0\le629252320069 .
$$
By contrast the finite full-span example on this quadratic attains
$Z-Z_1$ since its only ordinary equations in the support are
multiples of $G$.

More generally, if every trajectory solves this quadratic and
$r_0'=Z-Z_1$, then $p_0=0$, forcing $S+(D-4)\mathcal L\le0$.
Here are the first integers $A$ violating that inequality.

| $(m,W,v,c,C)$ | First excluded $A$ |
|---|---:|
| $(2480,1843,3317,401,11681)$ | 707,234,576 |
| $(240000,206550,323100,39750,1128600)$ | 705,773,114 |
| $(4800000,4131000,6462000,795000,22572000)$ | 705,770,380 |

All total caps are within the [finite density range](hermite-hilbert-obstruction.md#a-quadratic-with-many-polynomial-solutions).
These exclusions require the common quadratic as well as its full
quotient rank. Numerical rank equality alone does not imply that
the words solve the quadratic.

## Allowing the ordinate and measuring exceptional solutions

Return to arbitrary $G$ and arbitrary lists. Suppose $p_0=0$, so
every ordinary supported equation is divisible by $G$. Then all
$p_i=0$. By (2) each step-2 block has rank one and no completion
is needed. Every choice of relative bases therefore satisfies
$$
 S\le\sum_{i=1}^J i\sum_{f\in T_i}(t_f\gamma-h_f). \tag{6}
$$

Call a solver smooth if $t_f=1$. Take its gradient at the jet,
scaled to a primitive polynomial row $N=(N_0,\ldots,N_4)$.
Suppose some nonzero polynomial $b\in F[X]$ of degree at most $D$
is a variation, meaning $\sum_l N_l b^{[l]}=0$. Then
$$
                         h_f\ge A-D . \tag{7}
$$
Indeed let $s$ be the last nonzero index of $N$. The coefficient
at index $s$ of $N C_{H_f}$ is $N_s H_f$. Common content cannot
occur off the roots of $H_f$ by invertibility and primitivity.
At a root $a$ its order is at most $\operatorname{ord}_a N_s+1$.
If the extra unit is used, the row vanishes there. The independent
positive rows of the specialized matrix force
$N_1(a)=\cdots=N_4(a)=0$, so $N_0(a)\ne0$. Evaluating the
variation equation gives $b(a)=0$. At most $D$ sites can consume
this extra unit. Thus total content degree is at most $\deg N_s+D$,
and removing it from $N_s H_f$ proves (7).

Let $\mathcal E$ contain exactly the singular solvers and the
smooth solvers without such a variation. Put
$$
 \rho=r_0'-\operatorname{rank}_V(\text{words outside }\mathcal E).
$$
Choose the relative bases by taking nonexceptional solvers first.
At most $\rho$ exceptional solvers are needed per layer, since
restriction from $V$ to $V_i$ induces a surjection on row spans
modulo the rows outside $\mathcal E$. Each nonexceptional pivot
costs at most $4i$ by (7), hence together they cost at most $4vZ$.
Exceptional ones cost at most $id\gamma$ each. When $G$ involves
$Y_4$, use $J\le c$ and $dJ\le v$ to get
$$
 S\le4vZ+\gamma\rho\,v(c+1)/2 .
$$
If all solvers are smooth use $c(c+1)/2$ in place of $v(c+1)/2$
since $t_f=1$. The respective Primary requirements at $722000000$
hits are **$\rho\ge1348869011$** and **$\rho\ge11157602264$**.
This is relative evaluation rank, so a large exceptional population
whose evaluations are dependent on the other words will not suffice.

## Reproduction and scope

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/hit_polynomial_rank.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/hit_polynomial_rank.py

It recomputes [triangular ranks](triangular-contact.md), support
moments and the sum $\mathcal L$ by counting monomials together
with a positive layer index. On Primary it separately counts all
308 nonempty layers and checks the bisection boundary. The three
agreement crossings are checked on both sides.

As a finite check of the relative rank accounting, the verifier
also uses order two, the words $0,X,X^2$ and $G=Y_1Y_2$. These
give a double point, a smooth point and a nonsolver. One can
mark $\{0,1,2\},\{0,3,4\},\{0,5,6\}$ respectively with a common
received word. At centres $8,16,24$ the hit polynomials are units,
so each homogeneous row block has unchanged span under truncated
multiplication and scalar division. The verifier tests these spans
using Taylor coefficients directly, at total caps 2 through 7 over
the primes $101,65537,2147483647,P_{\rm BLS}$. This checks the
pivot and completion dimensions. The polynomial height bounds and
the determinant argument are written proofs.
