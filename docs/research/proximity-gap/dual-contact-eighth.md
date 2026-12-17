# Two root bounds and a fifth-power coefficient at rate one eighth

MCA is safe through **751,851,824 errors** at tolerance $2^{-128}$ for
$n=2^{30}$ and $k=2^{27}$ on every injective grid, every positive
interleaving width and every prime at least the BLS12-381 scalar prime.
The first failure is at least **751,851,825**, an improvement of **14,953**
over [weighted interpolation](weighted-contact-eighth.md).

Write $D=k-1$, $A=321890000$, $A_0=321974000$ and $t=A_0-A=84000$.
Use the same strict factor assignment, scalar projection, full nonjoint
supports and persistence argument as in the [retained cascade](retained-cascade.md).
Two different cases of the signed test need improvements.

## The ordinary coefficient

In E3 at jet degree 11 and E2d at degree 10 suppose $Q=R=0$ identically.
The [two-root comparison](two-root-budget.md) uses the separant and
$C=[U_2 U_3]f$ on the same marked sites. The direct algebraic section
count handles the family on $C$. A modified signed determinant supplies
a proper cut for the family off $C$.

The comparison already works at 321627000 agreements. Holding the source,
factor and weighted degree fixed, each unnormalized comparison increases
by $(m+4i)(N-N')$ per extra agreement. The two-root test therefore works
at the present marking with no change to the proper-cut geometry.
The coefficient price $558((4D+2)9-2D)+9(n-A+1)$ now equals 2553145393113.
It is **added** to the proper-cut fee. Using the smaller of the
last-exponent and combined-cap prices on the same source gives these totals.

| Row | Proper cut plus on-coefficient population |
|---|---:|
| E3 | 114503867084492851564241618105442232113 |
| E2d | 124314943149187583617873576742025683113 |

The weighted-degree and height ranges are covered separately for each
actual factor. No sum of these mutually exclusive row prices is needed.

## Charge each missing vertical order

Suppose instead that $G=Q$ is nonzero, or $G=R$ is nonzero with $Q=0$.
If the original signed test yields a proper cut, use it. Otherwise the
determinant prices in [the weighted calculation](weighted-contact-eighth.md)
give a nonnegative charge $c_x$ at every site and

$$
\sum_x c_x + n\beta E\le nt,\qquad \beta=123977/10^8.
$$

Here $E$ is the nonnegative weighted excess over $11D$ or $1448000000$
respectively. In the [multiplicity partition](joint-contact-budget.md)
$(5)$, write $G=V H^5$ over the scalar function field, with primitive
$H$ linear in the value variable and of weighted degree $D+u$.
Set $v_x=\operatorname{ord}_x V$. Degree additivity gives
$\sum_x v_x+5u\le 3D+E$.

Let $T$ be the sites off the core of $H$, meaning
$H(x,Z,L_x(Z))\ne 0$ as a polynomial in $Z$, and put $m=|T|$.
The weighted order of $G$ there is exactly $2v_x$. Set $F=886694$.
For every $x\in T$ we have

$$
3F\le F v_x+c_x. \tag{1}
$$

* At contact below four, $c_x\ge2686000>3F$.
* At contact four the order-four chart identity gives $2v_x\ge4$
  and $c_x\ge F$.
* At contact at least five, apply the order-five chart identity.
  Then $2v_x\ge5$, so $v_x\ge3$.

The identities at four and five are checked for both $Q$ and $R$.
Summing (1) over $T$, enlarging the two nonnegative sums to the full
grid and using $n\beta\ge F$ gives

$$
F(3m+5u-3D)\le nt. \tag{2}
$$

For the family off $G$ each witness also evaluates nontrivially on $H$.
If this family exceeds $1023(2D+2)+(n-A+1)$, the
[complementary interpolation bound](off-core-contact.md) gives both

$$
m\ge A-D-u,\qquad
m\ge 2A-3D-(A-2D)/1024-2u.
$$

Adding the first and twice the second, then using (2), would give

$$
F(5-1/512)(A-2D)\le nt,
$$

which is strictly false. Hence the off family is small. Count the on
family by [algebraic section descent](algebraic-section-descent.md).
The earlier on/off fee suffices, since $E\le84000000$ and the guard
$18D+84000000<p$ holds. This improves exactly the partition $(5)$.
All other partitions use the earlier argument. The smallest gap below
$n$ is now $817026840237/439808$, attained at $(1,5)$.

## Coverage of the remaining cases

The E6 degree-four comparison at the bend fails the pointwise test.
Use the same coefficient argument as for degrees five through seven.
After removing three jets the value degree is at most one, and after
two it is at most two. Thus the previous degree-four and ordinary
coefficient caps apply. The height interval $423$ through $560$
contains every required height, starting at $474$ for degree four.
The verifier checks this additional source shift on both sides of the
bend, including 60 endpoint/contact tests at the reference marking.
The three original E6 cases are rechecked as well. The minimum ordinary
root slack on E6 is $14517591907/445$. The quadratic full-contact
calculation retains normalized slack $150128397/3400$.

The other changes from the weighted calculation are the following.

| Source | Change |
|---|---|
| Primary | Height 3678 |
| Early degree/index | Height 5420 |
| Middle | Jet cap 2877 from $\lfloor(1200A-1)/D\rfloor$ |
| Peel | Height 402485 |
| Tall linear | Height 65000000 |
| Short | Height 113000 |
| Upper E1 interval | Slope 16705 |

The complete replay recomputes the uniform jet caps, charges, direct
regions and interval coverage. It passes 16 uniform cuts, 18,040 signed
or coefficient comparisons, 434 coefficient schedule checks, 182
nonquadratic partition comparisons and the 264 additional two-root
comparisons. There are 98,841 direct and 84,987 interval cases among
183,828 singleton shapes. The empty case and the pairs are also paid.
The largest price is for the direct shape $(75,10,7,2,4)$ in the order
(height, jet degree, index, last exponent, combined maximum).

    Prefix       9034582361277285325192380040999176657
    Maximum    154092244649414417691014885355319220003
    Budget     154095187621958656428822154526901524485
    Spare           2942972544238737807269171582304482

## Reproduction and proof status

    python3 -B scripts/probes/probe_retained_cascade.py --profile dual
    python3 -BO scripts/probes/probe_retained_cascade.py --profile dual
    python3 -BO scripts/probes/probe_retained_cascade.py --profile dual --only controls
    python3 -BO scripts/probes/probe_retained_cascade.py --profile dual --only sharpness
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthDualContact.lean

The [cascade replay](../../../scripts/probes/probe_retained_cascade.py)
and [coefficient checks](../../../scripts/probes/eighth_contact_sections.py)
use exact arithmetic. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/EighthDualContact.lean)
checks the two-root summation and cutoff algebra, (1) and its summation,
the fifth-power contradiction and the numerical budget. The geometric
arguments and full operational assembly remain written. The exact
failure count is open.
