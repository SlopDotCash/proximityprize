# A lower bound on distinct critical sites for every half-rate pencil

Keep the [logarithmic tangent notation](half-successor-log-tangent.md)
at $n=2^{30}$, $m=n/4-1=268435455$. For a pencil $T$ of degree $m$
let $c$ count its distinct critical points over the algebraic closure
outside $\mu_n\cup\{0,\infty\}$. In addition to the three full simple
fibers, suppose there are $r\in\{m-1,m\}$ further grid contacts with
a moving target of degree $\rho\in\{1,2\}$. Then
$$
             c\ge 134217717+(r-m+1)+3(2-\rho).
$$
In particular at the first prime and **268,435,457 errors**, the
necessary counts are **134,217,717** for six double overlaps,
**134,217,718** for five doubles and **134,217,721** for a triple.
These restrictions apply even to indecomposable pencils.

## Raising the coefficient degree

Take the outer map to have degree one, absorbing the inverse chart
change in the moving target $R$. Make the marked values finite and
choose the target chart so that $T$ is finite on the grid. Let
$P(z)$ be the monic cubic cutting out the three marks and $M(x,z)$
the cross-multiplied equation $z=R(x)$. Use the logarithmic tangent
$B$ from the linked proof. The facts used are its exact degree
$n+m+c$, triple contact at simple marked sites, coincidence $B=T$
everywhere on the grid, and order at least $e-1$ for its differential
at every critical point of $T$ of local degree $e$. All four follow
from the local calculation there. Also $B\notin K(T)$ by the boundary
residue argument there, since $m$ is odd and $m\nmid n$.

Set $h=(m-1)/2=134217727$. Take polynomials $A,C$ of bidegrees at
most $(h,5),(h-\rho,2)$, and put $G=zA+PMC$. Require the coefficient
of $z^6$ in $G$ to vanish. Require $(z-a)^3$ to divide $G-aA$ at
each mark $a$. The constant condition at each mark holds automatically.
Thus there are at most $7(h+1)$ linear equations on
$6(h+1)+3(h+1-\rho)$ coefficients. Their kernel has dimension at least
$2(h+1)-3\rho$.

Evaluate $G-BA$ along $(x,T,B)$ using common homogeneous degrees.
The sections have degree $h+5m+n+m+c$. Every section vanishes
to order at least three at the $3m$ marked sites and at least once
at each of the $r$ other contacts. Thus the dimension of the image
is at most $h+6m+n+c+1-9m-r=h+5+c+m-r$.

## No identity survives

A nonzero pair in the evaluation kernel gives $B=G(x,T)/A(x,T)$.
Indeed a form of $x$-degree below $m$ vanishing on the graph is
identically zero, so $A(x,T)=0$ would force both $A=G=0$, hence
$C=0$. After canceling common factors let the actual bidegree
bounds be $(a,d)$ with $a\le h,d\le5$. Here $a>0$ because
$B\notin K(T)$.

The [partial determinant argument](half-successor-log-tangent.md#small-moving-representations)
works at this higher height. After cancellation the triple contacts
still hold on the graph. Successively dividing out the three orders
at each mark works because the $m$ sites are simple and $a<m$.
The determinant with respect to $x$ is nonzero by $0<a<p$ and
coprimality, and is divisible by $P^3$. After this division its
bidegree is at most $(2a-2,2d-9)$. It cannot vanish identically
on the graph since $2a-2<m$. Its pullback contains the ramification
divisor of $T$, disjoint from the marked fibers. Therefore
$$
             2m-2\le 2a-2+(2d-9)m\le 2h-2+m=2m-3,
$$
a contradiction. Comparing dimensions now gives the asserted bound.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfCriticalCount.lean)
checks the dimension argument from the rank estimates and the
determinant inequality on a hypothetical kernel element. The
pullback orders and geometric estimates are written. This count
is compatible with the [velocity restrictions](half-quartet-velocities.md)
and with the total ramification $2m-2$. It does not decide existence.
