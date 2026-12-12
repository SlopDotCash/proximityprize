# Newton prices from finite coefficient minima

The local estimates in [the Newton comparison](newton-half.md) and
[its extension](newton-prices-half.md) admit an elementary proof
over the original coefficient field. No local roots, projective
changes of variable, or complete fields are required. In particular,
the argument works at a zero of any leading coefficient. The same
enumeration and the same numerical certificates apply.

## The finite sequence at a mark

Let $F(X,Y)$ be a primitive group of ordinate degree $d>0$. At
a site $(a,y)$ write
$$
 F(X,y+Z)=\sum_{j=0}^d A_j(X)Z^j,\qquad
 b_j=\operatorname{ord}_a A_j.
$$
Omit zero coefficients when taking minima. Some $b_j=0$ by
primitivity. Choose a common integer $S>0$ divisible by every
integer from one through the largest group degree, including
degree-one groups. The two verifiers use the least common multiples
through thirteen and fifteen respectively.

For $0\le i<S$ let $x_i$ be the **largest** minimizing $j$ for
$Sb_j+(i+1)j$. The minimizing inequalities at two different slopes
give $x_i\ge x_{i'}$ when $i<i'$. Any crossing of two distinct
lines $Sb_j+t j$ occurs at an integer $t$, since the nonzero
difference of their indices divides $S$. Thus $x_i$ is the unique
minimizer on the whole open interval $(i,i+1)$. It minimizes also
at both endpoints by continuity, with the prescribed choice at
the right endpoint.

Set $x_{-1}=d$ and $x_S=0$. Make a list with $x_{i-1}-x_i$
copies of $i/S$ for $0\le i\le S$. It has length $d$. The
multiplicity times the corresponding value is an integer. Indeed,
at an interior drop both indices minimize at $i$, giving
$$
 b_{x_i}-b_{x_{i-1}}=(x_{i-1}-x_i)i/S.
$$
The endpoint multiplicities already have the required integrality.
Since $b_{x_0}=0$, at a slope $\tau$ strictly between $i/S$
and $(i+1)/S$ the unique least mixed term has exponents
$$
 u=b_{x_i}=\sum_{v<\tau}t_v v,\qquad j=x_i=\sum_{v>\tau}t_v
$$
where $t_v$ counts occurrences in the list. The same formula
holds at an internal mesh point with no drop, as the minimizer
there is unique. Hence the verifier enumerates every possible
list and tests every required face. A degree-one group gives the
single value one at a marked root and zero otherwise. Its parameter
exponent is zero on every open interval.

In a product choose the face at the same slope in each factor.
All other nonzero terms have larger mixed weight, so the resulting
coefficient is the product of the selected coefficients. The same
reasoning works at a tie when one consistently takes the largest
ordinate exponent. This proves the contact tests of the verifier
after adding the scalar content order and subtracting the marked
degree-one contributions.

## Coefficient prices

Put $P_x(j)=\sum_{i=0}^{S-1}(x_i-j)_+$. For every nonzero
coefficient,
$$
                         P_x(j)\le S b_j.                     \tag{1}
$$
Indeed the minimum $H(t)=\min_k(Sb_k+tk)$ starts at zero and has
slope $x_i$ on $(i,i+1)$. At the number $l$ of indices with
$x_i>j$ one has $P_x(j)=H(l)-lj\le Sb_j$.
In fact the inequality holds at every positive integer mesh
size without the divisibility condition. A direct induction gives
$$
 \sum_{i<l}(x_i-j)_+\le S b_k+l(k-j)
 \quad(k\ge j,\ A_k\ne0).
$$
For step $l+1$ use the previous inequality at $k$ if $x_l<j$,
and otherwise at $x_l$, then compare its cost at $l+1$ to that
of $k$. Taking $l=S$ and $k=j$ gives (1).

In particular, at a hit of a message $f$, each term
$A_j(X)(f(X)-y)^j$ has order at least
$\sum_i x_i/S=\sum_v t_v v$ by (1). This proves the evaluation
charge for each group left after polynomial roots are discarded.

## Pair prices from the Sylvester matrix

For a second primitive group $G$ of degree $e$ let $z$ be its
sequence. Use the Sylvester determinant in the translated variable.
Its value is unchanged by simultaneous translation: the changes of
basis on the multiplier spaces and the target of the Sylvester map
are triangular with diagonal entries one.

Assign row $r$ the price $P_{x+z}(r)$. A column of the shifted
polynomial $Z^k F(X,y+Z)$, $0\le k<e$, receives price $P_z(k)$.
For a nonzero entry at row $r$ one has $r\ge k$ and
$$
 P_{x+z}(r)\le P_z(k)+P_x(r-k)
       \le P_z(k)+S\operatorname{ord}_a A_{r-k}.
$$
For a column from $G$ interchange $x,z$. Thus each nonzero
permutation product in the determinant pays all row prices minus
all column prices. At one index $i$, writing $x=x_i,z=z_i$, the
difference is exactly
$$
 \sum_{r<d+e}(x+z-r)_+
 -\sum_{k<d}(x-k)_+-\sum_{k<e}(z-k)_+=xz.
$$
This follows by subtracting the triangular numbers since
$x\le d,z\le e$. Therefore
$$
 S\operatorname{ord}_a\operatorname{Res}_Y(F,G)\ge
 \sum_i x_i z_i.
$$
The right side divided by $S$ is exactly the enumerated pair price.
It is an integer: each drop of one sequence contributes an integer
multiple of its location divided by $S$ when expanding both
sequences as sums of indicator functions of initial intervals.
More explicitly, the dot product divided by $S$ is the sum over
distinct values $v,w$ of $t_v t'_w\min(v,w)$, integral term by term.

## The leading term in the diagonal estimate

Take $G=F_Y$ with nominal degree $d-1$. Assume $d$ is nonzero
in the field, as here. The sequence $z_i=(x_i-1)_+$ satisfies
(1) for this derivative since $P_z(j)=P_x(j+1)$ and its
$j$th coefficient is $(j+1)A_{j+1}$. No claim about the derivative
being primitive is necessary.

The final row $2d-2$ of the Sylvester matrix has only leading
coefficients as possible nonzero entries, namely $A_d$ and $dA_d$.
For either entry the coefficient price used in (1) is zero. Thus
this row supplies the additional order of $A_d$ in every nonzero
permutation product. Dividing that row by $A_d$ gives a polynomial
determinant $D_F=\operatorname{Res}(F,F_Y)/A_d$, unchanged by
ordinate translation. It satisfies
$$
 S\operatorname{ord}_a D_F\ \ge\ \sum_i x_i(x_i-1).
$$
The charge is exactly the diagonal entry in the verifier, since
$\sum_i x_i/S$ is an integer. This division is a polynomial identity,
so evaluation at a zero of $A_d$ costs no extra hypothesis.

## Global degrees

For weights $(1,D)$ write $\deg_{(1,D)}F=dD+E_F$ and similarly
for $G$. Before translation every nonzero $j$th coefficient of $F$
has degree at most $E_F+(d-j)D$ in $X$. In a Sylvester permutation
the sum of the coefficient indices equals the sum of the row
indices minus the sum of the column shifts, namely $de$. Thus
$$
 \deg_X\operatorname{Res}(F,G)\le deD+eE_F+dE_G.
$$
For $G=F_Y$ the derivative coefficient at $j$ has degree at most
$E_F+(d-1-j)D$. In the divided determinant the last row contributes
degree zero, saving the entire bound $E_F$ of that leading entry,
even if $\deg_X A_d<E_F$. Hence
$$
 \deg_X D_F\le d(d-1)D+(2d-2)E_F .
$$
This explains why merely subtracting the actual degree of the leading
coefficient from a coarse resultant bound could lose precision.
Coprimality between groups and squarefreeness within them ensure
the resultants used here are nonzero. Summing the local estimates
gives exactly the pair and discriminant budgets of the Newton duals.

## Lean boundary

[NewtonSylvester](../../../ArkLib/Research/ProximityGap/Frontier/NewtonSylvester.lean)
proves the local determinant inequalities on coefficient profiles,
including the extra leading order for the derivative.
[NewtonProfile](../../../ArkLib/Research/ProximityGap/Frontier/NewtonProfile.lean)
constructs the right-endpoint minima and proves (1) and the
determinant bounds directly from them.
[NewtonFace](../../../ArkLib/Research/ProximityGap/Frontier/NewtonFace.lean)
addresses multiplication at a minimizing slope and the weight-eight
contact test on actual products.

## What the arbitrary-degree Lean estimates cover

[NewtonMesh](../../../ArkLib/Research/ProximityGap/Frontier/NewtonMesh.lean)
derives the integrality of each interior drop and its parameter
contribution from consecutive minimizing inequalities. If the two
indices differ by $d>0$ and the mesh denominator $S$ is a multiple
of $d$, then
$$
 (i+1)d\le S(b_{x_{i+1}}-b_{x_i}) < (i+2)d.
$$
The left inequality uses minimality at $i+1$, and the strict
right inequality uses the larger-index tie rule at $i+2$.
Only the left endpoint is a multiple of $d$. Iteration recovers
every parameter exponent from the earlier drops, with initial
order zero under primitivity. The same module bounds the profile
area by the scaled evaluation multiplicity of a hitting message,
provided the evaluation polynomial is nonzero.

[NewtonBudget](../../../ArkLib/Research/ProximityGap/Frontier/NewtonBudget.lean)
sums the pair and diagonal charges over any finite set of sites
with an arbitrary received ordinate at each site. Its hypotheses
are weighted coefficient degree bounds, minimizing diagrams and
nonvanishing of the appropriate resultant. In the diagonal case the
ordinate derivative must also have the expected degree. The proof
uses the final row of the Sylvester matrix for both the local
multiplicity and the global weighted degree saving. No numerical
bound on the number of rows or the ordinate degree is hardcoded.

For the [quintic cubed](newton-quintic.md), the narrowest row in the
seven-degree comparison, Lean now checks the local estimate and the
strict aggregate second moment from the factorization, degree, contact
and tightness hypotheses.

The remaining steps include passing from the formal drop identities
to an exhaustive enumeration of the grouped profiles, checking the
specific numerical duals inside Lean, and integrating the resulting
comparison with the production population argument.
