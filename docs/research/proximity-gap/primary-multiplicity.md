# Charging both smooth and singular primary intersections

Take $n=2^{30}$, $k=2^{26}$, $p\ge P_{\rm BLS}$ prime, any injective
grid, and any positive interleaving width. At **204,483,851**
agreements the list at every received word has size at most
$\lfloor p/2^{128}\rfloor$. Thus the first failure is **at least
869,257,974**, a gain of 70,666 over the
[successive derivative estimate](separant-ladder.md). This is a written
proof with exact arithmetic checks. The improvement applies to the
primary count and also enters the eighth-rate calculation.

## One equation on the whole factor

Use the [primary notation](primary-cylinder.md). After removing all
common exceptional powers, away from the initial product each
reduced primary equation has order at least $\ell$ at a listed jet.
Let its caps be $(x,y)$ and take a nonzero compressed equation of
caps $(V,T)=(\lfloor2x/\ell\rfloor,\lfloor2y/\ell\rfloor)$ for the
remaining high-dimensional components. The small-component and
leading-coefficient terms are unchanged.

For a last-slot factor $H$ of that compressed equation, of actual
pair $(i,j)$, let $r<\ell$ be its minimum multiplicity in the
reduced primary family. This includes $r=0$. Choose a member
$H^r R$ attaining the minimum and let $S=H_{Y_4}$.
Since the characteristic exceeds the degrees, $H$ is coprime to
$S$, and it is coprime to $R$ by construction. Use
$$
             z=\min(r,\ell-r),\qquad Q=R^2S^z .
$$
The exponent is independent of the point. This gives one proper
intersection even if some of the solutions are singular.

At a listed point on $H$, let $e\ge1$ be the local order of $H$
and $a$ the local order of $R$. Additivity follows from the
polynomial associated graded ring at a point of affine space.
We have $re+a\ge\ell$. Differentiating loses at most one order,
so that $Q$ has order at least $b=2a+(e-1)z$. We claim
$$
                         eb\ge2(\ell-r).                      \tag{1}
$$
For $e=1$ this follows from $a\ge\ell-r$. For $e\ge2$ it suffices
that $b\ge\ell-r$. If $z=r$ then $a+(e-1)r\ge\ell-r$, and if
$z=\ell-r$ the second term of $b$ alone suffices.
[PrimaryMultiplicity.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrimaryMultiplicity.lean)
proves (1), the ideal-power inequality for a derivation, and
membership of $Q$ in the claimed ideal power given the original
order bounds.

The local multiplicity of the hypersurface is $e$, by taking the
initial homogeneous form of its equation. In its local ring $L$
with maximal ideal $\mathfrak m$, multiplication by $Q$ gives
$$
 \operatorname{length}L/(\mathfrak m^t,Q)
 \ge \operatorname{length}L/\mathfrak m^t
              -\operatorname{length}L/\mathfrak m^{t-b}
 \quad(t\ge b).
$$
Indeed the image modulo $\mathfrak m^t$ factors through the last
quotient. The section is proper by coprimality, preserved as the
nonzerodivisor property under scalar extension. Comparing leading
coefficients gives local intersection multiplicity at least $eb$.
Use [incidence with the cycle lengths](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
on each component. A selected predecessor and its regular chart
may depend on the component. Its last partial can be different
from the $S$ in $Q$. The regular graph is an isomorphism over the
open set and a proper section through a point on the complementary
stratum retains at least its former multiplicity. Thus we may divide
the cycle cost by $2(\ell-r)$ throughout.

## The weight calculation

Use $G=j+1$, $E=\max(i,G)$ and the function $\Phi$ from
[the primary cylinder](primary-cylinder.md).
After division the second direction can be bounded by
$$
 A_1=\frac{2(x-ri)+z(i-1)}{2(\ell-r)},\qquad
 A_2=\frac{2(y-rj)+z(j-4)}{2(\ell-r)} .
$$
First apply the intersection bound with actual degrees, then enlarge
the second direction using nonnegativity. By the
[arbitrary-base estimate](separant-ladder.md#arbitrary-base-varieties),
the factor cost is at most
$$
 \Phi(E,G;i,j;A_1,A_2)\left(\frac83 B^3+K_2\right).
$$
Suppose a constant $\rho$ satisfies, for all permitted cases,
$$
 T\Phi(E,G;i,j;A_1,A_2)
 \le \rho j \Phi(V,T+1;V,T;V,T).                             \tag{2}
$$
The sum of $j$ over the distinct factors is at most $T$. The new
primary bound, including the two unchanged terms, is therefore
$$
 V_4(x,y)K_2+V_3(V,T)K_3+
 \rho\Phi(V,T+1;V,T;V,T)\left(\frac83 B^3+K_2\right).        \tag{3}
$$

For fixed $r,x,y,j$, the left side of (2) is convex piecewise
affine in $i$, because $A_2$ is constant and nonnegative. Test the
enlarged interval from zero to $V$ if $2r\le\ell$ and from zero
to $x/r$ otherwise. With $x=v_4-\ell d$, $V$ is affine in $d$,
and the difference of the two sides at these endpoints is convex
piecewise affine in $d$. It suffices to test both extremes.
The verifier ranges over $0\le r<\ell$, every weight subtraction
and every $j$ from four through $T$ with $rj\le y$. The $r=0$
terms require retaining the rounding of $T,V$ in (2).

## Sixteenth-rate certificate

Take the [same two interpolation supports](primary-cylinder.md#the-two-supports)
with $\ell=18$ and $A=204483851$. At cutoff $398861940503$
the primary margin is 295. At one fewer agreement it is $-1650$.
The margin for the multiplicity-17 regular cofactor is 137351515.
The auxiliary refund starts at 32924 and the resulting surplus is
35298584203002739498727185078. The boundary checks use the row caps
`CAPS_18` in the [verifier](../../../scripts/probes/fourth_order_lists/primary_multiplicity.py)
in increasing last degree $q$, starting at weight $4q$. The least
margin of the 106 tests is 348152344689812607564218 at $(15,29,5)$.

Here $(d_0,w_0,q_0)=(330,156,23)$. Use
[the full exceptional-product accounting](primary-cylinder.md#covering-all-exceptional-words)
with split 60 in place of 45. In the light case the aggregate weight
of the deleted factors is at most $60-w$ for terminal weight $w$,
so use this cap in the high-contact deletion term. In the heavy
case use $w_0-w$ and subtract weight $61\ell$ for the primary
charge. Take $\rho=101/200$ and use the
[successive derivative estimate](separant-ladder.md) on each
terminal constituent whenever cheaper, including the bounded-offset
extension through last degree six.

Run `python3 -B scripts/probes/fourth_order_lists/primary_multiplicity.py`.
The verifier recalculates both ranks and checks 546,568 inequalities
in (2). The 6,116 terminal triples give the following maxima.

| Initial weight | Maximizing $(d,w,q)$ | Ceiling |
|---|---|---:|
| At most 60 | $(46,26,3)$ | 143588288917600626948428248556762181327 |
| Above 60 | $(46,26,3)$ | 136611676422041321800183571896174598244 |

The minimum budget exceeds these by at least
10506898704358029480393905970139343158. The local ideal-power
argument is formal. The intersection, incidence and rank arguments
together with the numerical application remain outside Lean.
