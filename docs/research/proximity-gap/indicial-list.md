# Missing pivots in the coefficient equations at infinity

Consider regular polynomial solutions of **one fixed differential
equation** that agree with a received word in at least $A$ places.
Writing the message coefficients in descending order gives cheap
equations for the first coefficients. Contact at the agreement sites
limits how many of the diagonal entries of the linearized equations
can vanish. If the missing entries all occur late, the resulting
bound can even be independent of the block length.

The numerical examples below are conditional charges for such
populations. They establish neither the existence of a suitable
interpolant nor a global first-failure threshold. The last section
gives an irreducible quadratic equation for which every selected hit
is saturated and the first $r$ pivots are all missing.

## Setup

Let $1\le r\le D<A\le n$ and let $F$ have characteristic zero or
characteristic $p>A+r$. Use $n$ distinct sites in $F$ with received
symbols $y_a$. One can pack interleaved rows into coefficients of
an indeterminate over the original field, preserving joint hits and
distinctness. Put $k=D+1$ and let $j_rf$ denote the Hasse derivatives
$f^{[i]}$ for $0\le i\le r$, where $f^{[i]}(X)$ is the coefficient
of $T^i$ in $f(X+T)$.

Fix a nonzero $H\in F[X,Y_0,\ldots,Y_r]$ of total jet degree
$d\ge1$ and set
$$
 \Delta=\max_{X^bY^\alpha\ \mathrm{in}\ H}
        \left(b+\sum_{i=0}^r(D-i)\alpha_i\right).
$$
A regular solution is a polynomial $f$ of degree at most $D$
satisfying $H(X,j_rf)=0$ identically with
$H_{Y_r}(X,j_rf)\ne0$ as a polynomial. Write a prospective message as
$f(X)=\sum_{j=0}^D x_jX^{D-j}$ and put
$$
 C_i(x_0,\ldots,x_D)=[X^{\Delta-i}]\,H(X,j_rf)\qquad (i\ge0).
$$
Take coefficients at negative exponents to be zero throughout.
All these equations vanish on solutions. Assign $x_j$ weight $j$.
Then
$$
                  \deg C_i\le d,\qquad \mathrm{wt}(C_i)\le i.
                  \tag{1}
$$
Indeed selecting $x_j$ in derivative slot $l$ gives the multiplier
$\binom{D-j}{l}X^{D-j-l}$ when nonzero, spending $j$ powers of $X$
relative to the maximum in that slot. The term of $H$ may already
start below $\Delta$, which can only reduce the weight available.

## The locator and the variation operator

Fix a regular solution and choose a set $E$ of $A$ of its hits.
Use the [forward contact](saturated-contact.md#1-a-sharp-contact-inequality)
$g_a$ given by the order in $T$ after the substitution
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_i=U_{i-1}+TU_i\quad(1\le i\le r)
$$
with independent $U_i$. Put
$$
 P=\prod_{a\in E}(X-a),\qquad J=\prod_{a\in E}(X-a)^{g_a},
 \qquad s=\deg J .
$$
Write $A_i=H_{Y_i}(X,j_rf)$ and
$\mathcal L_f(v)=\sum_i A_i v^{[i]}$. For any polynomial $v$,
the perturbation $f+\epsilon Pv$ still hits at each $a\in E$ over
$F[\epsilon]/(\epsilon^2)$. Substituting the jet of
$(f+\epsilon Pv-y_a)/(X-a)$ for the free variables at $a+T$ shows
that the coefficient of $\epsilon$ is divisible by $T^{g_a}$.
Thus $J\mid\mathcal L_f(Pv)$.

By the Hasse product rule,
$$
 \mathcal L_f(Pv)=J\sum_{i=0}^r Q_i v^{[i]},\qquad
 Q_i=\frac{\sum_{j=i}^r A_j P^{[j-i]}}{J}\in F[X].
 \tag{2}
$$
Indeed substituting $v=1,X,\ldots,X^r$ successively proves divisibility
of the numerators since the Hasse derivative matrix is triangular
with ones on its diagonal.

Define the actual degree shift $M$, its loss $e$, and the unused
contact allowance $t$ by
$$
 M=\max_i(\deg A_i-i),\quad
 e=\Delta-D-M,\quad t=\Delta+A-D+r-s .
$$
Here $\deg0=-\infty$. A derivative in slot $i$ removes weight
$D-i$, so $e\ge0$, and regularity gives $M\ge-r$. Equation (2)
implies
$$
              \deg Q_i\le M+A-s+i=t-r-e+i.
$$
Since $Q_r=A_rP/J\ne0$, we have $t\ge e$. Moreover $Q_i=0$ for
$i<r+e-t$.

## Missing pivots

The indicial polynomial of the linearization at infinity is
$$
 I_f(Z)=\sum_{i=0}^r \big([X^{M+i}]\,A_i\big)\binom Zi .
$$
The binomial polynomials are independent since $r!$ is invertible.
By the definition of $M$ some coefficient is nonzero. Hence
$I_f\ne0$ and $\deg I_f\le r$. For $m\ge0$,
$$
 [X^{M+m}]\,\mathcal L_f(X^m)=I_f(m).
$$
Write $\rho_f$ for the number of integers $0\le m\le D$ with
$I_f(m)=0$. These count the missing diagonal pivots after the
shift by $e$.

**Missing-pivot lemma.** At every regular solution with the chosen
hits,
$$
                         e+\rho_f\le t .                   \tag{3}
$$

To see this, compare coefficients at degree $M+A+z$ in (2) for
$v=X^z$ with $z=0,\ldots,r$. Terms of $P$ below its monic leading
term cannot reach this degree. Since $J$ is monic and the bounds on
$\deg Q_i$ hold simultaneously, interpolation at these distinct
arguments gives the polynomial identity
$$
 I_f(A+Z)=\sum_{i=0}^r \big([X^{M+A-s+i}]\,Q_i\big)\binom Zi .
$$
If $b=r+e-t>0$, the right side is divisible by $\binom Zb$.
The $b$ roots $A,\ldots,A+b-1$ of $I_f$ are distinct and disjoint
from $0,\ldots,D$ even in positive characteristic. Hence
$\rho_f\le r-b=t-e$. If $b\le0$, the ordinary degree bound
$\rho_f\le r$ suffices.

The derivative of $C_{j+e}$ in $x_j$ at $f$ is $I_f(D-j)$.
Its derivatives in $x_l$ for $l>j$ vanish since
$\deg\mathcal L_f(X^{D-l})\le M+D-l$. Thus the nonmissing rows
and corresponding columns give a triangular minor with nonzero
diagonal. If $t\le u\le D$, for $0\le i\le D-u$ this gives
$$
             \operatorname{rank}d(C_0,\ldots,C_{i+u})_f\ge i+1 .
             \tag{4}
$$
Indeed columns $0$ through $i+u-e$ have at most $u-e$ missing
pivots. The hit sets, shifts and missing indices may all vary
between solutions.

If $t=0$ then $e=\rho_f=0$ and $I_f(Z)$ is a nonzero scalar
multiple of $\binom{Z-A}r$. In this case at most $d$ solutions
are possible. Each has $x_0$ a simple root of $C_0$, and by (1)
$C_j$ is affine linear in $x_j$ for $j\ge1$ with no later variables.
Its nonzero pivot determines $x_j$ uniquely once the earlier
coefficients are fixed.

## Turning prefix ranks into a list bound

Let $\mathcal T$ be any finite population of regular solutions with
at least $A$ hits. Suppose for some $0\le u\le D$ and nonnegative
integers $W_i$ that at every target $f\in\mathcal T$,
$$
 \operatorname{rank}d(C_0,\ldots,C_{W_i})_f\ge i+1
                       \qquad(0\le i\le D-u).
$$
Set $B_0=Dn/A$ and $R=(n-D)/(A-D)$. We claim
$$
 |\mathcal T|\le\frac1{D!}[UV^D]\,
       \prod_{i=0}^{D-u}(dU+W_i V)\,(RU+B_0 V)^u .        \tag{5}
$$

Work over an algebraic closure. At step $i$ take a linear combination
of $C_0,\ldots,C_{W_i}$ whose differential is independent of the
$i$ preceding choices at every target. At each target the forbidden
coefficients form a proper subspace by the rank assumption. A finite
union of such subspaces cannot cover the coefficient space.

For $1\le j\le D$ substitute $x_j=\lambda_j+z_j^j$, choosing shifts
away from all target values of $x_j$. Keep $x_0$ unchanged. This
finite map has $D!$ distinct lifts of every target, with invertible
differential there. Compactify the lifted space in
$\mathbb P^1\times\mathbb P^D$ with hyperplane classes $U,V$.
The first variable is $x_0$ and the second group is
$z_1,\ldots,z_D$. By (1) the selected equations can be homogenized
to classes $dU+W_iV$.

Use the multiprojective Bézout calculation in the ring with
$U^2=V^{D+1}=0$ and $\deg(UV^D)=1$. Intersect successively,
keeping components containing target lifts. At every lift the
independent gradients of each initial subsequence give a regular
intersection of the expected codimension, so the next section is
proper on every retained component. Each proper section multiplies
the cycle class by its divisor class. Dropping components and
multiplicities only lowers the coefficients because the multidegrees
are nonnegative, as seen by intersecting with general linear spaces
in the two factors. Thus the remaining $u$-dimensional components
have summed class bounded coefficientwise by the product in (5).

For the final $u$ cuts use [pinned incidence](pinned-incidence.md#the-incidence-lemma)
with descending coefficients. On any retained positive-dimensional
component let $a$ evaluations agree identically with the received word
on the affine part. Then $a\le D$, since $D+1$ such evaluations
determine a polynomial and the lift is finite. Those $a$ evaluations
and the first $D+1-a$ descending coefficients determine every other
evaluation affinely. Indeed the difference of two candidate
polynomials has degree below $a$ and $a$ roots. After lifting, an
additional agreement on this component therefore costs at most
$U+(D-a)V$. Each of the $n-a$ further sites gives a proper section
or an empty affine intersection. Each target occurs at least $A-a$
times among these sections.

Induct on the component dimension, starting with the degree for
dimension zero. Counting the target lifts on each section and
dividing by $A-a$ costs at most one factor $RU+B_0V$ per step,
since
$$
 \frac{n-a}{A-a}\le R,\qquad
 \frac{(D-a)(n-a)}{A-a}\le B_0 .
$$
The first ratio is nondecreasing in $a$. The second inequality uses
$(D-a)A\le D(A-a)$ and $n-a\le n$. These bounds hold afresh on every
child component. Taking the top coefficient and dividing by $D!$
proves (5).

## Two conditional charges

**Small unused allowance.** Suppose every target admits $A$ hits
with $t\le u$, where $1\le u\le D$. By (4) take $W_i=i+u$. Then
$$
 |\mathcal T|\le
 \frac{B_0^u}{(u-1)!}
 \left(d\sum_{j=u}^D\frac1j+\frac{uR}{B_0}\right).
 \tag{6}
$$
The factorial is important. The product of the weights from $u$
through $D$ is $D!/(u-1)!$. Choosing the unique $U$ term in one of
the coefficient equations gives the reciprocal sum, and choosing it
in one of the $u$ incidence factors gives $uR/B_0$.

**A long initial run of pivots.** Suppose every target has $e=0$
and $I_f(D-j)\ne0$ for $0\le j<L_0$, where $1\le L_0\le D-r$.
Use $u=r$ in (5). Take $W_i=i$ for $i<L_0$ and $W_i=i+r$ afterward.
The first range follows from the prescribed pivots, the second
from $\rho_f\le r$ and triangularity. No small-$t$ assumption is
required. The first factor is $dU$, so all others must contribute
their $V$ terms. Omitting the weights from $L_0$ through $L_0+r-1$
gives
$$
 |\mathcal T|\le
 \frac{dB_0^r}{\prod_{j=0}^{r-1}(L_0+j)}
 \le d\left(\frac{Dn}{AL_0}\right)^r .                  \tag{7}
$$
In particular if $L_0\ge\alpha D$ for fixed $\alpha>0$, the latter
bound is at most $d(n/(\alpha A))^r$.

### Half-rate examples

Take $n=2^{30}$, $D=2^{29}-1$ and $A=n-524287967+1=549453858$.
This is one error below the [field-uniform construction](pole-palette.md).
The minimum sponsor budget is
$154095187621958656428822154526901524485$.
For (6) use the rational upper bound 22 for the harmonic sum,
since $H_D\le1+\log D<1+29(7/10)<22$. The first five terms
of the exponential series at $7/10$ already exceed two.

| $u$ | $d$ | Ceiling using 22 | Fits the minimum budget |
|---:|---:|---:|---|
| 3 | 1000000 | 12703056620464582770914805737678859 | Yes |
| 4 | 32 | 142159364635384702225148361641119697731 | Yes |
| 4 | 128 | 568637458442994158737891971363395927581 | No |

For $u=4,d=128$ even (6) with the exact harmonic sum exceeds
the budget. Each of the 27 blocks $2^j\le i<2^{j+1}$ for
$j=2,\ldots,28$ contributes more than $1/2$ to the sum, and
$27/2$ already suffices for this comparison.

For (7) take $r=41$, $d=1000$ and round the specified fraction
of $D$ up to obtain $L_0$.

| Fraction | $L_0$ | Ceiling from (7) | Fits the minimum budget |
|---:|---:|---:|---|
| 26% | 139586437 | 823767242704294226230218958226242550382 | No |
| 27% | 144955146 | 175306315917965757014456523269161300269 | No |
| 28% | 150323856 | 39466861446172947759934040532326134455 | Yes |
| 30% | 161061274 | 2332064844491152947238800704480427746 | Yes |

Each row concerns the regular solutions of one equation satisfying
the specified hypotheses. An excessive charge gives no lower bound
on the actual list size. The [order restriction](band-rank-orders.md)
for a particular interpolation test supplies no order-41 equation.
Applying these numbers to the whole list would require constructing
the equations, establishing the rank or contact conditions, and
accounting for all remaining solutions.

## Saturation does not force a long pivot prefix

Take $2\le r\le D$ and $A-D\ge r$. Choose $A$ distinct **nonzero**
sites and let $P$ be their monic vanisher. With $\Theta=X\,d/dX$,
define
$$
 \mathcal L(v)=P^{r+1}
 \prod_{\ell=0}^{r-1}\big(\Theta-(D-\ell-A)\big)(v/P),
 \qquad
 H(X,j_rv)=\mathcal L(v)+P^{r-1}v^2 .
 \tag{8}
$$
Use the zero received word, the regular solution $f=0$ and the
chosen sites as $E$. All selected hits are saturated. Nevertheless
the first $r$ coefficient equations vanish identically.

**Polynomial coefficients and irreducibility.** After $j$ operators,
multiply by $P^{j+1}$ and write the numerator as
$\sum_i B_{j,i}v^{[i]}$, starting with $B_{0,0}=1$ and taking absent
slots as zero. The next numerator has coefficients
$$
 B_{j+1,i}=XP(B_{j,i}'+i B_{j,i-1})+
 \big((A-D+j)P-(j+1)XP'\big)B_{j,i}.
$$
Thus $\deg B_{j,i}\le jA+i$ and $B_{r,r}=r!X^rP^r$. At a chosen
root $a$ the recurrence gives $B_{r,0}(a)=r!(-aP'(a))^r\ne0$
and $B_{r,i}(a)=0$ for $i>0$. Any content of $H$ divides
$P^{r-1}$ from its quadratic term and is excluded by these unit
values. Over $F(X)$ the polynomial is linear in $Y_r$ with
nonzero scalar leading coefficient. Hence it is irreducible there
and primitive over $F[X]$. Its linearization at zero is
$\mathcal L$ with nonzero separant $B_{r,r}$.

**Contact and degree.** Near a chosen root $a$, set $T=X-a$
and write the formal function as $v=Tu$ with the jets of $u$ free.
Then $v/P$ is regular there, and every Euler operator preserves
regularity. The first term of (8) therefore has contact at least
$r+1$, as does the quadratic term. Equivalently one may apply the
operators in the localized jet algebra with
$\partial_X u^{[i]}=(i+1)u^{[i+1]}$ through the required order.
The last free variable has coefficient $T B_{r,r}$ of order
exactly $r+1$. Thus $g_a=r+1$ and the separant order is $r$.
The degree bounds above are attained by the last slot, whereas
the quadratic term has degree $(r-1)A+2D$ in the grading of
$\Delta$. Consequently
$$
 \Delta=rA+D,\quad M=rA,\quad e=0,\quad
 s=(r+1)A,\quad t=r.
$$

**Missing pivots.** For $v=X^m$, the leading Laurent term of
$v/P$ at infinity is $X^{m-A}$. Each Euler factor acts diagonally
on the Laurent modes, giving
$$
                 I_f(m)=\prod_{\ell=0}^{r-1}(m-D+\ell).
$$
Its roots in the message range are $D,D-1,\ldots,D-r+1$.
For a general message the Euler product kills every mode from
$D-A$ down to $D-A-r+1$. Multiplication by $P^{r+1}$ thus leaves
degree at most $\Delta-r$, and the quadratic term has deficit
$A-D\ge r$. This proves $C_0=\cdots=C_{r-1}=0$ as polynomial
identities. Equality holds in (3).

Finally, evaluating (8) at any chosen root leaves just
$B_{r,0}(a)v(a)=0$, since $r\ge2$. Every solution of degree at
most $D$ therefore has $A>D$ roots and is zero. The example rules
out deducing a long initial run of pivots from saturation alone,
even when counting the solutions by another method is easy.

## Reproduction

Run the [arithmetic verifier](../../../scripts/probes/fourth_order_lists/indicial_list.py)
from the repository root with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/indicial_list.py
~~~

It computes both tables with integers and fractions, checks the
bidegree products directly through degree twelve and expands the
Euler operators for $D=8,A=15$, orders two through six. These are
controls for the written proof. The population bounds are not
end-to-end Lean certificates.
