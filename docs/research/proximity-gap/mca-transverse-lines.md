# When a common quotient breaks into three directions

On the BLS grid with $n=2^{30}=256m$ and $k=128m$, there is a
single received pair with more than the budget $B$ of distinct bad
labels at **$132m$ agreements**. Fix the witnessing messages as in
the construction below. Even after deleting **any $2^{40}$ labels**,
the remaining population has all of the following properties.

* There is no common agreement site. The homogeneous residual gcd is one.
* Its [message-ratio field](mca-sampling-capacity.md) is exactly $K(X)$.
* Its residual space spans **exactly three dimensions** over $K(X^{m/4})$.
  In particular two fixed multipliers of arbitrary degree do not suffice
  to explain the population by cyclic or dihedral grid quotients of
  degrees between $m/2$ and $2m$, even after arbitrary affine subtraction.
* If the multipliers must have degree below their respective quotient
  degrees, at least sixteen fixed terms are necessary. Even if the
  multipliers and quotient maps vary with the label, at least eight
  such terms are necessary.

This is a written counterexample with [finite counts](../../../scripts/probes/probe_mca_transverse_lines.py)
and the earlier [BLS derivative separation certificate](mca-derivative-pole.md).
The [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaTransverseLine.lean)
checks the MCA event and the addition of a line of such events to a
population on the same received pair. The construction of the polynomials
and the field and rank arguments are external.

## The idea

A message can win in two ways. It can already explain almost enough
sites where the challenge is invisible, and let one extra site choose
the challenge. Or it can move along a line as the challenge changes,
so that a large set of observations sees a whole family of perfect
explanations. One more site can then select just one member of that line.

The surprise is that the **same individual site** can select a member
of every line and also serve the first population. The constraints
for different lines appear incompatible until we write the ordinary
received word as a rational function. The slope of each line will be
a root locator. Interpolating the intercept for just one slope gives
a polynomial remainder that works for every slope. There are three
places where the slopes have to match, each for its own reason.
Matching at the poles gives polynomial intercepts. Matching at infinity
keeps the degree small. Matching on the extra grid sites lets the lines
use the same received pair. The derivatives at the poles, by contrast,
need to distinguish the lines.

This illustrates a limitation of the [quotient classification](mca-weighted-jets.md).
The trivial field index can survive a very large deletion. A useful
inverse theorem might instead extract a large structured subpopulation,
or bound the cost of explaining the whole population by several directions.
The result concerns the specified witnesses at $132m$ agreements.
It leaves reselection of witnesses open and does not reach the
$132m+2452$ agreement case just before the [known crossing](mca-phase-collisions.md).

## The ordinary received word

Normalize to the subgroup and write $Y=X^m$, $s=m/4$, $z=X^s$.
Let $\zeta$ have order 256. The two poles are the fibers $Y=\pm1$.
Reserve also the four fibers $W$ defined by $Y^4=-1$. Call the other
sites ordinary. For masks $T$ write $L_T(Y)=\prod_{y\in T}(Y-y)$.

Choose one sign in each pair $\zeta^{\pm j}$ with
$$
           j\in J=\{1,\ldots,127\}\setminus
                   (\{32,64\}\cup\{92,\ldots,103\}) .
$$
There are 113 pairs. Retain those masks for which the negative
indices have even cardinality and sum zero modulo 256. Their number is
$$
              C=20282409603651670423947245320288 .
$$
The elementary counting rule starts with one empty subset at state
$(0,0)$ and for each index $j$ adds a copy translated by $(j,1)$
in $\mathbb Z/256\times\mathbb Z/2$. A sign change from positive
to negative multiplies the locator values at $0,1,-1$ respectively
by $\zeta^{-2j},-\zeta^{-j},\zeta^{-j}$. Thus the three values are
common. Fix one retained mask $T_0$.

Outside the 226 fibers of the pairs, the two poles and $W$, there
are 24 other fibers. Use eighteen complete fibers and all but one
point $\alpha$ of a nineteenth as the zeros of a monic polynomial
$H$ of degree $19m-1$. Leave the other five fibers free of these
zeros. Put
$$
 D=Y(Y^2-1),\quad A=H L_{T_0}(Y),\qquad
                 (u,v)=(A/D,0)\quad\text{on ordinary sites}.
$$
The primary messages
$$
                 f_T=H(L_{T_0}-L_T)(Y)/D
$$
are polynomials of degree below $k$ by the three common values and
monicity. Each agrees on the $113m$ sites over its mask and the
$19m-1$ zeros of $H$. At either pole their values are pairwise
distinct. Indeed they are proportional, up to translation, to the
derivatives of the locators. At fixed occupancy the largest different
binary digit on an affected path separates the signed sums. The
[BLS certificate](mca-derivative-pole.md) applies since the half
differences of signs are integral and in $[-1,1]$, including when
the unused indices have sign zero.

## Interpolating many lines at once

Write $\xi=\zeta^4$ of order 64. For $1\le j\le24$ choose a sign
$\epsilon_j$ and form
$$
            C_e(X)=\prod_{j=1}^{24}(Y^4-\xi^{\epsilon_jj}).
$$
Require even negative count and negative index sum 22 modulo 64.
The same recurrence with modulus 64 gives $L=131298$ choices.
The $C_e$ agree at $Y^4=0,1,-1$ by the sign change formula. They
are monic of degree $96m$ with all lower terms of degree at most
$92m$. Their possible roots lie in the 192 fibers indexed by the
signs of $j,64-j,64+j,128-j$ for $1\le j\le24$, all in the primary
pairs. At either pole their derivatives in $X$ are pairwise distinct.
Here one can apply the same signed sum argument to the indices $4j$
of the order-256 tree at the positive pole, then the chain rule for
$X^{4m}$. The common factor in the chain rule is nonzero.

Choose a monic locator $R_0$ of degree $32m-1$ within the remaining
34 primary fibers and the five free ordinary fibers. These contain
156 complete $z$-fibers of size $s$. Use all but one point $b_i$
on each of 128 such fibers, then 127 points $c_i$ on eighteen further
fibers. Take 110 points on one of these eighteen and one point on
each of the others. Choose the fiber carrying 110 points above a
$Y$ with $Y^4\ne1$. Also require
$\alpha+\sum c_i-\sum b_i\ne0$ by adjusting one singleton, since
at most one choice fails. This works since $128(s-1)+127=32m-1$
and at most eight of the available $z$-fibers have $Y^4=1$.

For each choice $e$ put $R_e=R_0 C_e$. These are squarefree of degree
$k-1$ and all their roots are ordinary, disjoint from the zeros of $H$.
Choose one $e_*$ and interpolate $P_*$ of degree below $k-1$ through
$u$ on the roots of $R_{e_*}$. Define
$$
          B_0=(A-DP_*)/R_{e_*},\qquad
          P_e=(A-B_0R_e)/D .
$$
The first quotient is a polynomial of degree $4m$, since $\deg A=132m-1$.
The difference $C_{e_*}-C_e$ is divisible by $D$, including the
order-$m$ zero at the origin. Therefore
$$
           P_e=P_*+B_0R_0(C_{e_*}-C_e)/D
$$
is polynomial. The added term has degree at most
$4m+(32m-1)+92m-3m=125m-1$. Both $P_e$ and $R_e$ are common on
$W$, since $D$ is nonzero there. Set $(u,v)=(P_e,R_e)$ there.

At a pole $x$ the values $R_e(x)$ are common and nonzero. Since
$A(x)\ne0$ also $B_0(x)\ne0$. Differentiating the identity
$D(P_e-P_{e'})=B_0R_0(C_{e'}-C_e)$ gives
$$
  D'(x)(P_e(x)-P_{e'}(x))=B_0(x)R_0(x)(C_{e'}'(x)-C_e'(x)).
$$
Thus the intercepts are pairwise distinct at each pole.

## A pole site selects one point on every line

On a pole site $x$ choose $v(x)$ nonzero and different from the common
$R_e(x)$. As a function of $u(x)$ the selected labels are
$$
     t_{T,x}=(f_T(x)-u(x))/v(x),\qquad
     t_{e,x}=(u(x)-P_e(x))/(R_e(x)-v(x)).
$$
Within either group the slopes agree and the intercepts differ.
Between groups the slopes differ because $R_e(x)\ne0$. Thus at most
$CL$ choices of $u(x)$ give a coincidence within this site. Earlier
sites forbid at most $2m(C+L)^2$ more. Their sum is less than the
BLS prime even using $C\le2^{113}$ and $L\le2^{24}$. Choose greedily.

The label $t_{T,x}$ gives one additional hit for $f_T$. A joint
second polynomial would be zero on the ordinary marks and nonzero
at $x$, impossible. For $t=t_{e,x}$ use the message $P_e+tR_e$.
On the $k-1$ roots of $R_e$ the identity defining $P_e$ gives
$P_e=u$ and $v=R_e=0$. On $W$ both rows agree with $(P_e,R_e)$.
Together with $x$ this gives $(k-1)+4m+1=132m$ hits. The common
sites determine $R_e$ as the only possible second polynomial, which
fails at $x$. This is the [affine line event](../../../ArkLib/Research/ProximityGap/Frontier/McaTransverseLine.lean).

The two populations have sizes
$$
        2mC=170141183460469231731687253671730479104,\qquad
        2mL=1101407453184 .
$$
After $2^{40}$ arbitrary deletions the primary count alone is above
budget. At least 1,895,825,408 additional labels remain. In particular
at least two extra lines still have repeated labels, and one has more
than 113 labels. Write $V$ for the residual space of the survivors.
A repeated primary message supplies a difference with zero change in
the polynomial and nonzero change in the scalar. It follows that
$V$ contains **all message differences**, by using a multiple of this
one difference to cancel the scalar change. Hence $V$ contains the
direction $R_e$ of each repeated line and the difference of any two
of their intercepts.

## Why even the ratio field loses the symmetry

First the primary differences recover $K(Y)$. Here is an explicit
argument. Use these signed indices for three switches
$$
    I=(1,-2,-3,4),\qquad J'=(1,-5,-6,10),\qquad E=(7,-8,-11,12).
$$
Each has sum zero, so reversing all signs of a switch preserves the
phase. The difference of its two degree-four locators is a nonzero
constant multiple of $D$, by their three common values in $Y$.
The switch $E$ is disjoint from the other two. Compare the two
message differences obtained by flipping $E$, before and after
flipping $I$. Their ratio gives $L_I/L_{\bar I}$, where the bar
reverses all signs. Likewise we obtain $L_{J'}/L_{\bar J'}$.
For each comparison start with the indicated signs on the union
of its two switches. There are more than $2^{40}$ disjoint copies
of each configuration, since even after fixing signs on all indices
1 through 12 the [subset count](../../../scripts/probes/probe_mca_transverse_lines.py)
on the other indices exceeds $2^{40}$ in every phase. Thus intact
copies remain. The first ratio has degree four in $Y$, while
$$
      \frac{L_I/L_{\bar I}-1}{L_{J'}/L_{\bar J'}-1}
$$
has degree three, by cancellation of the one shared factor in the
two reversed locators. The index in $K(Y)$ of the field generated
by these functions divides both degrees. This proves $K(Y)\subseteq
K(V/V)$.

Now divide a surviving $R_e$ by a nonzero primary difference $Hq(Y)$.
The result is not invariant under $X\mapsto-X$. Indeed each
almost-full $z$-fiber has exactly one point missing from the roots
of $R_0$, and $C_e,H,q(Y)$ are invariant under negation.
Every nontrivial subgroup of the cyclic dyadic Galois group of
$K(X)/K(Y)$ contains negation. This proves $K(V/V)=K(X)$.

To check the gcd, $R_e$ has degree $k-1$, so there is no common
zero at infinity. At each of its roots over a primary pair, surviving
primary masks choose both signs, by the count with any one sign fixed.
Some primary difference is therefore nonzero there. On the five free
fibers a difference obtained by flipping $E$ is nonzero because it
is a nonzero constant times $H$ times the locator of the unchanged
mask. This exhausts all roots of $R_e$. Thus the homogeneous gcd is
one. In particular no common agreement is possible, since it would
annihilate $V$ there.

## The dimension over the quotient field

Over $K(z)$ all messages lie in the span of
$$
                         H,\quad R_0,\quad B_0R_0 .                  \tag{1}
$$
The primary differences, a slope $R_e$ and a difference of intercepts
give all three directions in the $K(z)$-span of $V$. To show
independence divide by $R_0$. For some nonzero $J_0(z)$,
$$
   H/R_0=J_0(z)N_0(X)/Q_0(X),\qquad
   N_0=\prod_{i=1}^{128}(X-b_i),\quad
   Q_0=(X-\alpha)\prod_{i=1}^{127}(X-c_i).
$$
These polynomials are coprime, nonproportional and of degree $128<s$.
They are independent over $K(z)$ by the basis $1,X,\ldots,X^{s-1}$.
Suppose $B_0$ belongs to the span of $1,H/R_0$. Then
$$
                  B_0 Q_0=U(z)Q_0+V_0(z)N_0 .
$$
The coefficients on the left in the indicated basis are polynomials
in $z$ of degree at most 16 since $\deg B_0=16s$. Solving a nonsingular
two-by-two minor of the **constant** coefficient vectors of $Q_0,N_0$
shows that $U,V_0$ are also polynomials of degree at most 16. Evaluating
at each $c_i$ forces $V_0$ to vanish at eighteen distinct $z$ values.
Thus $V_0=0$ and $B_0=U(z)$.

This is impossible on any $z$-fiber above $Y=1$. On this fiber
$B_0=A/R_{e_*}$ is a nonzero constant times $N_0/Q_0$, since the
factors depending on $z$ have neither zeros nor poles there. A
nonconstant ratio of degree 128 with no poles there cannot be constant
at $s>128$ distinct points. This proves the claim about (1).

Every grid cyclic or dihedral quotient of degree in $[m/2,2m]$ is
invariant under rotations of order $s$, so lies in $K(z)$. If after
subtracting $F+tU_1$ every message has an expression as a sum of
two fixed multipliers times functions of such quotients, then $V$
has dimension at most two after extension of scalars to $K(z)$.
Thus three is sharp even with arbitrary multiplier degrees. The
three functions in (1) suffice already with coefficients in $K(Y)$,
corresponding to an allowed quotient.

## Short multipliers

For $f\in K(X)$ write $f=\sum_{i=0}^{s-1} X^i f_i(z)$ and define
$\rho(f)=\dim_K\langle f_i(z):0\le i<s\rangle$. It is subadditive
and invariant under multiplication by a nonzero element of $K(z)$.
A polynomial of degree below $2m=8s$ has $\rho\le8$, by expanding
each $f_i$ in $1,z,\ldots,z^7$. Hence each term with a multiplier
shorter than its quotient degree contributes at most eight, even
if its outer function is rational.

On each almost-full $z$-fiber the coefficient vector of $R_0$ evaluated
at that $z$ is proportional to the vector of
$(X^s-b_i^s)/(X-b_i)$. These 128 vectors are independent by Vandermonde.
Thus $\rho(R_e)=\rho(R_0)\ge128$. With $r$ fixed short multipliers
this forces $8r\ge128$, since $R_e$ belongs to $V$.

For individually varying multipliers suppose $r\le7$. On a repeated
primary message and a surviving extra line with more than 113 labels
each, the expressions after affine subtraction have rank at most
$8r$ at those labels. Expand their coefficient functions in a common
finite $K$-basis. Every minor of size $8r+1$ along either line is
a polynomial in $t$ of degree at most $8r+1$. It vanishes identically,
so its leading coefficient vanishes. Thus the two directions after
subtraction, $-U_1$ and $R_e-U_1$, have rank at most $8r$. Their
difference has rank at most $16r<128$, a contradiction.

## Any three repeated lines already lose the quotient

There is a stronger conclusion just for the additional population.
Any subfamily of those labels retaining two labels on each of three
distinct lines already has ratio field $K(X)$, even with no primary
messages. Thus every such subfamily of size greater than
$L+2(2m-1)=16908512$ has that property.

The rational function to look at is $\Phi=B_0/D$. Away from its
poles, every line has the form
$$
                    A/D+R_e(t-\Phi).
$$
At each ordinary site all lines therefore intersect at the same
parameter, but the parameter can vary with the site. With two
labels on a line we can interpolate both intercept and slope.
Taking differences between lines puts $R_i-R_j$ and
$P_i-P_j=-\Phi(R_i-R_j)$ in the residual space, even in the absence
of a repeated primary message. With three lines the ratio field
therefore contains both $\Phi$ and
$$
            G(X^{4m})=\frac{C_i-C_j}{C_i-C_l}.
$$
The latter is nonconstant. If the three distinct locators were
affinely collinear, choose an inverse pair where two masks differ
and evaluate at the sign chosen twice. Two of the three values
vanish and one is nonzero, impossible on
an affine line of three distinct points.

The poles of $\Phi$ are zero and infinity of order $m$ and the
$2m$ simple poles at $X^{2m}=1$. Indeed $B_0$ is nonzero at every
root of $D$ by the polynomial identity. We will use its expansions
at zero and infinity. Put $U_0=N_0/Q_0$ and $\lambda=\alpha+
\sum c_i-\sum b_i\ne0$. By construction
$$
               \Phi = \frac{A}{DR_{e_*}}-\frac{P_*}{R_{e_*}} .
$$
The first term is $U_0(X)$ times a function of $z$ and has a pole
of order $m$ at both ends. The second term is regular at both.
Consequently at infinity $\Phi$ has expansion
$c X^m(1+\lambda/X+O(X^{-2}))$, $c\ne0$.

Take a Lüroth generator $\psi$ of the field generated by $\Phi$ and
$G(X^{4m})$. Change the target coordinate of $G$ so that it has a
zero of order $a\ge1$ at infinity. Since $a\le24$, multiplying
$G(X^{4m})$ by $\Phi^{4a}$ and subtracting its nonzero limiting
constant gives a function of order exactly one at infinity, by
$4a\lambda\ne0$. Thus $\psi$ is unramified there. Every other
point in its fiber has to be a pole of $\Phi$ of order at least $m$.
Only zero qualifies, and its order is exactly $m$, so it too would
be unramified. The generator therefore has degree at most two.

If the degree is two its involution is $X\mapsto c'/X$, with
$(c')^{2m}=1$ by the simple poles. Invariance gives a contradiction
even from the first $s$ coefficients at the ends. Indeed express
$\Phi(X)$ and $\Phi(c'/X)$ at infinity, each as a function of $z$
times $U_0(X)$ or $U_0(c'/X)$ plus a regular term. After division
by $X^m$ the two functions of $z$ start with nonzero constants
and have corrections of order at least $s$. It follows that
$U_0(X)-c''U_0(c'/X)$ vanishes to order at least $s$ there for
some nonzero $c''$. The rational difference has degree at most
256, hence vanishes identically. The involution would preserve
the poles $\{\alpha,c_1,\ldots,c_{127}\}$ of $U_0$. It permutes
$z$-fibers and would have to preserve the unique one carrying
110 poles. Its $Y$ value $y$ would satisfy $y^2=(c')^m$, hence
$y^4=1$, contrary to our choice. This proves the stronger conclusion.
