# Two repeated sums force a polynomial relation between the received rows

The [common denominator argument](mca-common-denominator.md) used a
constant quotient. A first attempt to go further failed because the
quotient varies with the site. This note retains that variation in a
second polynomial variable. It is possible to eliminate this variable
using two different repetitions of a sum of agreement sets.

## Statement

Let $G$ be $n$ distinct finite sites, with message dimension $k$.
The received rows $u,v$ have minimal common degree $d$ as in
[(1) of the preceding note](mca-common-denominator.md#the-degree-being-measured).
Take $1\le r\le n-k$ and put
$$
                         g=d-r-1\ge0 .
$$
Fix a minimal certificate. For each bad scalar under consideration,
choose a witness with exactly $k+r$ agreements marked. Such a subset
exists by retaining $k$ sites and one failure of the degree-below-$k$
interpolant for $v$. Discard the labels with identically zero residual,
at most $d$ by the preceding note. Write $S_t$ for the remaining
witnesses. They are distinct, since two different mixtures interpolable
on the same set give a joint explanation there.

Call an unordered pair $\{i,j\}$ repeated if some different unordered
pair $\{a,b\}$ satisfies
$$
                  1_{S_i}+1_{S_j}=1_{S_a}+1_{S_b}
                   \qquad\text{in }\mathbb Z^G.                    \tag{1}
$$
The four labels are necessarily distinct. Suppose that $\{i,j\}$ and
$\{i,l\}$ are both repeated with $j\ne l$.

**Theorem.** At least one of the following holds.

1. For some polynomials $a,b$ of degrees at most $3g$, not both zero,
   the row $au+bv$ agrees everywhere on $G$ with a polynomial of
   degree below $k+3g$. The ratio $[a:b]$ as a rational function is
   unique among such relations when $d>6g$.
2. Over the algebraic closure some constant linear combination with
   nonzero coefficient vector has single-row degree at most
   $\lfloor d/2\rfloor+g$.

The first possibility also allows common roots of $a,b$ on $G$.
Dropping the common factor could lose the relation at those sites.

## Why use the error locator here?

Use homogeneous forms with grid points on the affine chart, and put
$V=L_G$ and $N=n-k$. Work over the algebraic closure and choose a
linear form $T$ whose root avoids both the grid and $D$. Let $U_j$
of degree $n-1$ interpolate $T^N$ times the two received rows. For
the certificate numerators $A_j$ the homogeneous identities are
$$
        D U_j=T^N A_j+VQ_j,\qquad
        \deg D=d,\quad\deg A_j=k+d-1,\quad\deg Q_j=d-1.
$$
The twist by $T^N$ matches the degrees without introducing a shared
root at infinity. Minimality implies $\gcd(D,Q_0,Q_1)=1$. A common
factor would divide both $A_j$ and could be cancelled from the two
identities, including on the grid. Minimality is preserved over an
extension by row reduction of the linear certificate equations, fixing
one nonzero denominator coefficient to one.

For a marked set $S_t$ put $E_t=L_{G\setminus S_t}$ and let $f_t$ be
the message. We have
$$
 A_0+tA_1-D f_t=L_{S_t} C_t,\qquad
             E_t(Q_0+tQ_1)\equiv-T^N C_t\pmod D,                 \tag{2}
$$
where $C_t$ is a nonzero binary form of degree $g$. The second identity
follows by factoring $L_{S_t}$ from $U_0+tU_1-T^N f_t$ *before*
reducing modulo $D$. This avoids cancelling possible zero divisors.

Whenever homogeneous $a,b$ of the same degree $w$ satisfy
$D\mid aQ_0+bQ_1$, we also have $D\mid aA_0+bA_1$ since $T$ is
coprime to $D$. Write $P=(aA_0+bA_1)/D$. Then
$$
          T^N P=aU_0+bU_1-V(aQ_0+bQ_1)/D.
$$
Thus $P$ has degree $k+w-1$ and represents $au+bv$ everywhere on
the grid, even at roots of $D$. Existence of a nonzero polynomial
relation of these degrees descends to the original field by row
reduction, as above.

## Two equations on the same denominator

Write $Y=(Y_0,Y_1)$ and $p_i=Y_0+iY_1$. For each repetition (1) the
two products of error locators are identical. By (2) the form
$$
            R=C_a C_b p_i p_j-C_i C_j p_a p_b
$$
of bidegree $(2g,2)$ in site and $Y$ satisfies $D\mid R(X,Q_0,Q_1)$.
Here we cancel the common power of $T$, which is a unit modulo $D$.
The form is nonzero, since its two constant quadratics in $Y$ have
disjoint roots. Write $R'$ for the equation from the second repetition.

### Exploiting the shared label

The first approach was to take the resultant in $Y$. The determinant
has degree $8g$, and divisibility by $D$ would force it to vanish
when $d>8g$. That overlooks some information in the choice of the
two pairs. We specifically chose the first label to be the same.

Write the second repetition as $(i,l)$ against $(c,e)$. Set
$h=(a-i)(b-i)$ and $h'=(c-i)(e-i)$, both nonzero. The combination
$$
                  h' C_l R-h C_j R'
$$
vanishes at $Y=(-i,1)$, since both contributions there equal
$-hh'C_i C_j C_l$ before subtraction. Hence
$$
                 h' C_l R-h C_j R'=p_i (a_0Y_0+a_1Y_1)
$$
for forms $a_0,a_1$ of degree $3g$. Write $H=a_0Y_0+a_1Y_1$.
We claim $D\mid H(X,Q_0,Q_1)$ even if $p_i(Q_0,Q_1)$ is a zero
divisor modulo $D$.

For this, first regard the cofactors as indeterminates. The same
identity holds formally, since the cancellation at $(-i,1)$ is
formal. Replace each $C_t$ by $-E_t p_t(Y)$. Both quadratics become
identically zero by the product equalities. Hence so does the
substituted $H$, by cancelling $p_i$ in a polynomial ring. Now
evaluate at $Y=(Q_0,Q_1)$ and reduce modulo $D$. By (2) the resulting
identity is $T^{3N}H(X,Q_0,Q_1)=0$ modulo $D$, since $H$ is cubic
in the cofactors. This proves the claim. If $H$ is nonzero, the
translation above gives the first alternative.

For uniqueness take two relations of degrees at most $3g$. Multiplying
by the adjugate gives a common denominator of degree at most $6g$ with
numerator degrees below $k+6g$ if the determinant is nonzero. When
$d>6g$ minimality rules this out. This proves uniqueness of the ratio
and does not force the two polynomial pairs to have identical common
factors.

### If the combination is zero

In this case the equations are proportional over the rational function
field. The first belongs to the span of $p_i p_j,p_a p_b$, the second
to a span containing $p_i p_l$. These two constant planes are distinct.
Otherwise the common plane would be spanned by $p_i p_j,p_i p_l$, so
everything in it would be divisible by $p_i$, contrary to $p_a p_b$.
Their intersection is therefore a constant line, since extending the
field preserves matrix rank. Thus $R=J(X)P(Y)$ with $\deg J=2g$ and
$P$ a nonzero constant quadratic.

Over the algebraic closure write $P=P_1 P_2$ with linear factors.
After allocating at most $2g$ degrees of $D$ to $J$, some
$P_i(Q_0,Q_1)$ shares a factor $E$ of degree at least
$\lceil (d-2g)/2\rceil$ with $D$. Multiply the constant coefficient
vector of $P_i$ by $D/E$ and apply the translation. This gives the
second alternative and completes the proof.

## When the relation gives a scalar list

There is a more useful conclusion in the nonconstant case.
Take a base field of size greater than $n+d$ so that $T$ can be
chosen over it. Suppose $d>7g$, and suppose the elimination above produces a
nonzero $H$ with nonconstant ratio. Let $M$ and $K$ refer to the
retained family and its pair sums. We obtain a scalar list whose
agreement count is unchanged. Its dimension is $k+\delta-s$ for
integers $1\le s\le g$ and $0\le\delta\le3g-s$. At least
$$
              M-n-d-\frac{2(K+Mg)}{M-1}                            \tag{3}
$$
labels give members of this list, with at most $\max(1,\delta)$
labels per member. When $\delta=0$ no such labels are possible,
so the expression in (3) must be nonpositive.

### The degree of the ratio

For this proof change coordinates to $W=p_i,Z=Y_1$. Divide $R,R'$
by $h,h'$ respectively and write the results as
$$
 R_1=A W^2+B WZ-IJ Z^2,\qquad
 R_2=A' W^2+B' WZ-IK' Z^2
$$
where $I=C_i,J=C_j,K'=C_l$. Here $A,B,A',B'$ have degree $2g$.
Write
$$
 U=K'A-JA',\qquad V'=K'B-JB',\qquad \Delta=AB'-BA'.
$$
Thus $U W+V'Z$ is proportional to $H$. The following degree-$7g$
form avoids an extraneous factor in the resultant,
$$
                   \mathcal F= V'\Delta+I U^2.
$$
Indeed direct expansion gives
$$
\begin{aligned}
 \mathcal F W^2
   &= V'(B'R_1-BR_2)+I(UW-V'Z)(UW+V'Z),\\
 \mathcal F Z^2
   &= \Delta Z(UW+V'Z)-U(AR_2-A'R_1).
\end{aligned}
$$
Evaluate at $(Y_0,Y_1)=(Q_0,Q_1)$. By the previous proof $D$
divides both left sides, and $\gcd(D,Q_0+iQ_1,Q_1)=1$. Thus $D$
divides $\mathcal F$, which vanishes identically by degree. Now
$R_1(-V',U)=-J\mathcal F$ in the $W,Z$ coordinates. This makes the
primitive root of $H$ a root of $R_1$.

In the original coordinates write $H=H_0(aY_0+bY_1)$ with $a,b$
coprime of degree $s$. Set $p_t^*=b-ta$. The forms $p_t^*$ are
nonzero and pairwise coprime since $s>0$ and the ratio is nonconstant.
Denote the opposite labels in (1) by $a_*,b_*$. Evaluating $R$ at $(b,-a)$ gives
$$
                C_{a_*} C_{b_*} p_i^* p_j^*= C_i C_j p_{a_*}^* p_{b_*}^*
$$
Consequently $p_i^*p_j^*\mid C_i C_j$, so $s\le g$.

### The cost of missing a factor

Put $D_1=\gcd(D,aQ_0+bQ_1)$ and $Q=D/D_1$, of degree $\delta$.
Since $Q\mid H_0$, $\delta+s\le3g$. Coefficients can be taken over
the base field. Indeed $H$ was formed using the base-field cofactors
and labels. Use the translation with $(Qa,Qb)$ for the polynomial $P$, so that
$$
 Q(au+bv)=P\text{ on }G,\qquad DP=Q(aA_0+bA_1),\qquad
 \deg P<k+\delta+s
$$
where the degree inequality is in affine coordinates.

Every collision quadratic vanishes at $(b,-a)$ modulo $D_1$.
In fact the projective pairs $(Q_0,Q_1)$ and $(b,-a)$ are proportional
by a unit in each local quotient along $D_1$, by coprimality.
Each evaluation has degree $2g+2s$, strictly below $d-\delta$.
It is therefore identically zero. Consequently
$p_i^*p_j^*\mid C_i C_j$ for **every** repeated pair.

For any label $i$ with $p_i^*\nmid C_i$ choose a root of $p_i^*$
where the required multiplicity is missing. Every partner $j$ of
$i$ in a repeated pair must have this root in $C_j$. Different
$i$ choose distinct roots, so each $j$ can account for at most
$g$ such partners. At most $K$ pairs are unrepeated. If $W_0$
counts the labels missing a factor, the pairs incident to these
labels number at least $W_0(M-1)/2$ and at most $K+Mg$. Finally
at most $n+d$ labels have $p_i^*$ meeting the grid or the divisor
of $D$. This leaves (3).

### Decoding one scalar row

For a surviving $t$ define
$$
        g_1=\frac{P-Qa f_t}{b-ta},\qquad g_0=Q f_t-tg_1.
$$
These are polynomials of homogeneous degree $k+\delta-1$. Indeed
$DP=Q(aA_0+bA_1)$ from the construction of $P$. Thus
$$
       D(P-Qa f_t)=Q\big((b-ta)A_1+a L_{S_t}C_t\big).
$$
The denominator divides the right side and is coprime to $D$.
On $S_t$ the pair equals $(Qu,Qv)$ because $b-ta$ is nonzero
there. Also $a g_0+b g_1=P$ identically.

Fix one resulting pair, if any. Every other differs by $(-b,a)w$
with $\deg w<k+\delta-s$. At a grid site subtract the fixed pair
from $(Qu,Qv)$ and divide the second coordinate by $a$ if possible,
otherwise the first by $-b$. This defines one scalar word. Each
$w$ agrees with it on its entire marked set. If the dimension is
nonpositive this means only the zero polynomial can occur.

Two labels producing the same pair imply $Q\mid g_0,g_1$ by
subtracting $g_0+t g_1=Q f_t$. After division these are messages
of degree below $k$. As in the zero-residual count, each further
failure of joint explanation charges a different grid root of $Q$,
including for the two labels used to obtain the division. Thus the
multiplicity is at most $\max(1,\delta)$. For constant $Q$ even
one surviving label would give a joint explanation.

## How many repetitions are needed?

If there are $M$ retained labels and at most $K$ distinct sums of two
indicator vectors, the repeated pairs form a graph with at least
$\binom M2-K$ edges. More than $M/2$ edges force a vertex of degree
at least two, exactly the hypothesis used above.

For instance at $n=256,k=16$, $34$ agreements and $q\ge2^{254}$,
any over-budget pair of minimal degree $d=20$ or $21$ satisfies the
theorem. Here $r=18$, $g=1$ or $2$, and $K\le\binom{323}{68}<2^{236}$
while $M>2^{125}$. At production length the same counting applies if
the marked agreement sets are a fixed disjoint padding set together
with 34 of 256 fixed disjoint blocks. For the eighth-rate parameters
$m=2^{22}$, $k=32m$ and $m-1$ padding sites these give $r=3m-1$.
For $3m\le d<18m/5$ the uniqueness condition holds for this pattern,
even if the messages have no power-map structure.

There is no proof here that arbitrary witnesses at production length
must have such a pattern. For $d\le6g$ even the existence of the
first relation follows from dimension counting alone. Indeed
$2(3g+1)>d$ coefficients suffice to impose the $d$ residue conditions.
This is one reason large common degree is still a serious obstruction.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaRepeatedSums.lean)
checks the product congruence and the elimination dichotomy on an
affine chart with the shared label translated to zero and its residue
coprime to $D$. The formal substitution removing that coprimality
hypothesis, the degree translations and the homogeneous argument are
written proofs. The [probe](../../../scripts/probes/probe_mca_common_denominator.py)
checks the numerical comparisons. On 128 sites over the field of
65,537 elements, it constructs 87 labels with 39 agreements at common
degree 24. Altering one unused site raises the minimum common degree
to 25. Marking only 38 of each label's agreements gives 197 different
repeated sums. This exercises nonconstant cofactors, a grid root, and
a pole at infinity in the same example.
