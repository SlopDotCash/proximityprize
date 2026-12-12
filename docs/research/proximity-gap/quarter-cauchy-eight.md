# Eight successes on a Cauchy line

Use the [Cauchy-line notation and descent](quarter-cauchy-lines.md). The argument below strengthens the bound to **eight** successful projective parameters, and **six** when $3∣e$. It only uses the descended functions on the $Y$-line. As there, work with any finite collection of successes and choose the parameter coordinate making all of them finite. To bound their number, we may assume there is at least one.

## A fixed point belongs to few special fibers

Fix $w$ outside $Π$. Count successful parameters $u$ for which $w$ is on a special fiber of $G_u$ and every other point in this fiber has local degree divisible by three. We prove there are at most six such parameters.

Regard $H_i-H_i(w)$ as three sections of $\mathcal O(Π)$, equivalently binary forms of degree $h$. Their common zeros are outside $Π$, since a successful $G_u$ has a simple pole at each point of $Π$. Remove the common divisor $B$, leaving three forms $A_0,A_1,A_2$ of common degree $l=h-\deg B$ without common zeros. We have $l≥1$ by linear independence modulo constants. Let $r$ be the number of distinct points of $B$. We claim
$$
                Q=A_0A_2-A_1^2\ne0,\qquad r≤l .
$$
Indeed if $Q$ vanished identically, differentiating the identity of rational functions with $J_i=H_i-H_i(w)$ and $dJ_i=(z^2,-z,1)_i\,dH_2$ gives $z^2 J_2+2zJ_1+J_0=0$. This makes $t$ a constant-coefficient quadratic in $z$, impossible since $d^2t/dz^2=2H_2$ is nonconstant.

At each base point $b$ with multiplicity $j$ in $B$, take a local parameter $v$. Write $dJ=V(v)\,λ(v)\,dv$ where $V=(z^2,-z,1)$ if $z$ is finite and $V=(1,-1/z,1/z^2)$ otherwise. This uses $dH_2$ or $dH_0$ respectively. In either case $V=V_0+vV_1+\cdots$ has some unit component and satisfies $V_{(0)}V_{(2)}=V_{(1)}^2$, where parentheses index coordinates. The order of $λ$ is $j-1$ since the minimum order of the $J_i$ is $j≤h<p$. Comparing the first two Taylor coefficients shows
$$
         J=v^j\big(c V_0+v(c' V_0+c'' V_1)+O(v^2)\big),
         \qquad c≠0 ,
$$
using $j+1<p$. Thus after removing $B$, the value and first derivative of $A$ lie respectively on the quadratic cone and in its tangent plane there. Common local unit factors do not affect this assertion. Hence $Q$ vanishes to order at least two at $b$, proving $2r≤2l$. Moreover
$$
                   P_u=A_0+2uA_1+u^2A_2
$$
vanishes there only for $u=z(b)$, with no finite possibility if $z$ has a pole. If $r_u$ counts the distinct base points still roots of $P_u$, then $∑_u r_u≤r$.

The binary discriminant of $P_u$ in the $Y$ variable is a nonzero polynomial in $u$ of degree at most $4(l-1)$, using value one for $l=1$. To see nonvanishing, the quadratic in $u$ is separable over the function field of the $Y$-line since $Q≠0$. No repeated component independent of $u$ is possible by removal of the common divisor. Thus the generic polynomial in $Y$ has no repeated irreducible factor over $K(u)$, and is separable since $l<p$. For a given parameter the discriminant order is at least $l$ minus the number of distinct projective roots. Indeed move infinity off the fiber by a constant linear change. The leading coefficient is then a unit locally, and in the resultant with the derivative the specialized Sylvester matrix has corank equal to the degree of the gcd. This is the stated lower bound since $l<p$.

For a parameter under consideration, every root away from the base has multiplicity divisible by three, since $w$ itself is a base point. There are therefore at most $r_u+(l-r_u)/3$ distinct roots. If there are $L$ parameters under consideration, summing the discriminant orders gives
$$
      2(Ll-r)/3≤4(l-1),\qquad L≤6+(r-6)/l<7 .
$$

## Counting successes

If $3∣e$, use either of the two fixed exceptional points of the descent for $w$. Every parameter qualifies for its fiber through this point, proving the bound six.

Otherwise both special fibers are cube fibers downstairs. The fixed-point bound applies to each point of the fixed ramification divisor $D$. Summing with its multiplicities over any selection of successful parameters gives
$$
          ∑ C≤6\deg D=6(2h-2-2a).
$$
If nine parameters succeeded, take exactly nine. Summing $2R+C≥2h/3$ over their eighteen fibers gives $S=∑R≥6a+6$. The genus estimate $∑R(R-1)≤2(a-1)^2$ from the Cauchy-line argument gives
$$
             S^2/18-S≤2(a-1)^2.
$$
Substitution of $6a+6$ on the increasing branch implies $a≤3$, impossible since $h≥6$ and $a>h/2$. This proves the bound eight.
