# One equation of order three cuts the repeated factors of order four

At $n=2^{30}$, every injective grid over a prime field of size at least
the BLS12-381 scalar prime, and every positive width, the following
are **safe** error counts for list budget $\lfloor p/2^{128}\rfloor$.
The bounds use a written geometric argument, exact computations of
the rank bounds, and separate Lean checks.

| Rate | Safe through | Gain over the first [prefix bounds](pinned-incidence.md) | First failure at least |
|---|---:|---:|---:|
| 1/2 | 348,314,199 | 270,974 | 348,314,200 |
| 1/4 | 595,175,583 | 334,020 | 595,175,584 |
| 1/8 | 757,723,817 | 298,114 | 757,723,818 |
| 1/16 | 863,968,926 | 236,153 | 863,968,927 |

## Why the two orders help one another

The first approach to order four tried to rule out a common hypersurface
by proving the space of interpolants was large. The
[common factors and surfaces](kernel-common-factor.md) show why that
step needs additional information. Instead consider **two different
interpolation problems on the same received word**. Use order four
to bound everything except the regular solutions of a small repeated
factor. Use order three to supply one more equation for just these
regular solutions. That equation may be large. It contributes only
one factor of its degree, and it is automatically coprime to each
remaining factor because it has no fourth variable. The regular
Taylor recurrence comes from the small factor.

This also explains the choice of parameters. We can afford to ask
for much higher multiplicity in the order-four problem, at the price
of giving up some of its radius. At order three we ask for **no**
mixed partials. Its full cutoff is available. The estimates meet
where order three can just furnish an equation. This removes the
exceptional case at the counts above. At the larger error counts
of the [earlier reduction](codimension-two-jets.md), that equation
is still missing.

## Input to the two counts

Let $A=n-\text{errors}$, $D=k-1$, $k=n/\mathrm{den}$. Pack the
rows into an indeterminate as in the [compression proof](frobenius-jet-lists.md).
All equations in the counts are over the function field in $X$
over the resulting coefficient field. Keep the original $m,W,v,L,b$
and full partition support of the [order-four calculation](codimension-two-jets.md#interpolation-and-notation).
Increase $l$ as below. For order three, use the
[tilted support](hilbert-slices.md#an-additional-inequality-on-the-derivative-exponents),
with parameters indexed by 3, last cap $c$ and extra bound $B'$.

| Rate | $l$ | $m_3$ | $W_3$ | $v_3$ | $c$ | $B'$ | $L_3$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 47 | 136080 | 81199 | 182639 | 22087 | 193740 | 98716191202318 |
| 1/4 | 66 | 221032 | 180295 | 393631 | 46626 | 436313 | 105778453378757 |
| 1/8 | 92 | 204000 | 206694 | 480310 | 51426 | 487797 | 64467673425545 |
| 1/16 | 92 | 180300 | 220164 | 563546 | 52488 | 515184 | 37822053507337 |

The [verifier](../../../scripts/probes/fourth_order_lists/cross_order.py)
checks both strict surpluses by the two rank formulas. The cutoffs give
$$
          L+(l-1)(A-D)\le mA,\qquad L_3\le m_3 A.
$$
In particular we have a nonzero $Q_3$ through order three vanishing on
every listed jet. We also have the order-four multiplicity locus
of the codimension-two argument. Both statements apply to every
received word. For the second one, the full order-four kernel and
its basis are unchanged when we adjust $A,l$ with $L$ fixed.

## A bound off the exceptional regular solutions

We give the precise rounding and relaxation used by the code. Put
$$
 w_i=10+ib,\quad w=w_4,\quad M=\prod_{i=0}^4 w_i,\quad
 J=10v+bW,\quad U=\lceil 2J/l\rceil,\quad V=\lfloor 2v/l\rfloor .
$$
Define
$$
 D_0=w+k(b+2J),\qquad R=w+k(b+2U),\qquad E=w+k(b+U),
 \qquad C=E^2(E+3k(U+b)).
$$
Use
$$
\begin{aligned}
 Z={}&J^3(D_0^2+JD_0+J^2)\\
     &+U^2(C+U(R^2+UR+U^2))\\
     &+w(UC+VU^2R^2)+MV(V+1)(2kV)^2.
\end{aligned}
$$
The cost off regular solutions of the exceptional factors is at most
$2 Z(n/A)^3/M$. Here are all changes from the
[codimension-two proof](codimension-two-jets.md#the-second-equation-on-each-factor).

1. Work with $2J/l$ before rounding. In its cofactor estimate, for
   $x\le1/2$ the upper bound $l^3/(54(l-3)^2)$ may now exceed one.
   It is at most **two** for these parameters. Thus the second
   equation obeys $x^2 j'\le 2(2J/l)$. This at most doubles the
   two-equation term. Singular solutions of an exceptional factor
   go into this term as well, using its last partial as the second
   equation as in [the singular-site count](exceptional-hits.md#what-is-left-after-the-initial-cuts).
2. Use the [prefix calculation](pinned-incidence.md#how-to-apply-the-lemma)
   throughout. Each $P_s$ for $s\le3$ is replaced by $(n/A)^s$,
   bounded above by $(n/A)^3$. In the retained-coordinate argument
   use $D_0$. For both orders the graph and ordinary bounds using
   jet degree at most $U$ are at most $C$ and $R$ respectively
   before the incidence factors. For order three the lift denominator
   is $M/w$. Enlarge the remaining unweighted degree $1+2k(V-1)$
   to $2kV$. Even for a linear factor in this last step the uniform
   degree allowance $V\ge2$ permits $c=2(V-1)$ in the ordinary prefix
   estimate.
3. Increase $2J/l$ to its ceiling in all positive terms after the
   factor summation and double all contributions. These are exactly
   the three lines of $2Z$, corresponding to the small components,
   the proper intersections, and the lower-order equation.

## The last proper intersection

For each remaining factor $G$ put $x_G=\deg_w G$. Then
$$
           \sum_G x_G \le j=10\lfloor v/l\rfloor+
                            b\lfloor W/l\rfloor
$$
since the product of the $G^l$ divides every nonzero order-four
interpolant. Write $j'=10v_3+bW_3$ and $e(x)=\max(10,x-10-3b)$.

Each $G$ involves $Y_4$, so the nonzero $Q_3$ is coprime to $G$.
After transcendental specialization, algebraic closure, and the
finite weighted power substitution, their intersection has dimension
at most three and sum of degrees at most $x_G j'$. Indeed the original
equations are coprime in a polynomial ring over a field, dimension
is unchanged by field extension and the finite surjection, and
Bézout bounds the degrees. The case of a nonzero constant $Q_3$
is empty. On the open part with $G_{Y_4}\ne0$ the graph estimate
from the prefix calculation gives a bound of
$$
      x_G j' e(x_G)^2\big(e(x_G)+3(x_G+b)\big)(kn/A)^3/M
$$
words after dividing by the $M$ lifts. There is no contribution here
from the degrees of the partials of $Q_3$. Every counted word is
regular for $G$. The shifts in the power substitution can be chosen
away from the finitely many coordinates under consideration.
The argument also works if the auxiliary equation $Q_3$ depends on
$G$ and only holds on words assigned to that factor.

The coefficient multiplying $x_G$ is nondecreasing in $x_G$. Thus a
bound for the **entire** list is
$$
        \frac{(n/A)^3}{M}\left(2Z+
         k^3 j j' e(j)^2\big(e(j)+3(j+b)\big)\right).
$$
The four values are strictly below the BLS budget.
[CrossOrderBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/CrossOrderBudget.lean)
proves the aggregation inequality and checks the cutoffs, surplus
inequalities for the supplied numbers, and the four final comparisons
after clearing denominators. The actual dimensions and geometric
arguments use the written proofs. This is not a formal proof of
the prize statement.

At one more error, retaining the same support and replacing $L_3$
by $m_3(A-1)$ makes each computed source surplus nonpositive. The
rank bound is an upper estimate, so this is a limit of the certificate.
The [local relation argument](contact-relations.md) gives a way to
recover some of that rank on individual factors.
