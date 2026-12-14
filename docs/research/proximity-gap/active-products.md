# Critical factors carrying regular trajectories at half rate

At **722,000,000 agreements**, an over-budget list forces one irreducible
fourth-order factor to carry at least
**49,231,451,200,239,019,709,519,889,998,000,681,279** remaining regular
trajectories. The product of the factors carrying any such trajectories
has total jet degree at most **56**, derivative weight at most **17**,
last degree at most **3** and discounted degree at most **31,275,506,287**.
On every choice of the required hits, each of those trajectories has
contact excess at least **46,502,161** on its factor. This is a written
necessary condition. The large population on these factors is still open.

Use the [critical product setting](critical-product.md) on any injective
grid over a prime field of size at least the BLS scalar prime. Pack any
positive finite interleaving width into a coefficient field $F$ and set
$K=F(X)$. The list uses one centre, length $n=2^{30}$, message degree
at most $D=2^{29}-1$ and at least $A=722000000$ hits. Put
$\gamma=A-D+4=185129093$. The minimum budget is
$B=154095187621958656428822154526901524485$.

## One definition and three tests

Use free order $m=240000$ and $L=mA=173280000000000$.
Write $t$ for total jet degree, $x$ for degree in slots 1 through 4,
$w$ for derivative weight and $q$ for last degree. The caps in the
table are on $w,t,q,3t+2x$ respectively. Use the first row for
**one** definition of criticality and the contained rows for lower
bounds on the same thresholds.

| Row | $W$ | $v$ | $c$ | $C$ | Surplus $S$ |
|---|---:|---:|---:|---:|---:|
| Source | 180048 | 322758 | 33030 | 1131402 | |
| Q | 175488 | 322758 | 26439 | 1131303 | 137273729414900105120417819206328557 |
| T | 180048 | 321345 | 32679 | 1129083 | 159675738197825170459481898532889800 |
| W | 176511 | 322023 | 33030 | 1131402 | 148137523717940591390806672984348394 |

For each irreducible $H$ over $K$ involving $Y_4$, choose a primitive
polynomial representative. Use discounted degree $\Delta$ with weights
$1,D,D-1,\ldots,D-4$ on $X,Y_0,\ldots,Y_4$. Define
$$
 \tau_H=\max_Q (L-\Delta(Q))/\operatorname{ord}_H Q,
$$
over all nonzero source polynomials with $\Delta(Q)<L$ and free order
$g_a(Q)\ge m$ at every site. A zero denominator gives infinity.
Call $H$ critical if $\tau_H\le\gamma$. Take one maximizing
$Q=H^e B_H$ with $H\nmid B_H$. By the
[cofactor argument](critical-product.md#one-cofactor-for-all-choices-of-hits),
a regular solution of $H$ outside $B_H=0$ forces criticality and
$$
 \gamma\ge E=\sum_{a\in I}g_a(H)-\Delta(H)\ge\tau_H
$$
for every set $I$ of $A$ hits. Regular means the last partial is
nonzero along the trajectory.

For each test row let $Z,P,U$ be the monomial count and sums of total
degree and weight. The [triangular rank](triangular-contact.md#formula)
$R$ gives $S=LZ-DP+U-nR$. The
[degree filtration](critical-product.md#the-source) gives
$S\le\sum_{b=1}^L\dim_K V_b$ for the spans of the test row generators
of deficit $L-\Delta(Q)\ge b$. No list multiplicity is required.

For a nonempty squarefree product $G$ of critical factors take spacing
$\eta=\gamma$, or $\eta=\tau_H$ for a single factor $G=H$.
All those generators are divisible by $G^i$ for $i=\lceil b/\eta\rceil$,
since they belong to the source. Let $Z_i$ count quotient monomials
after subtracting $i$ times lower bounds on the gradings of $G$.
For bounds $(d,w,q)$ use grade $\max(3d,5\lceil w/4\rceil)$ unless
improved below. If $\Delta(G)+w(G)+\eta\ge hD/k$, also impose
$$
 kt+hi\le\lfloor k(L+W+\gamma)/D\rfloor .                 \tag{1}
$$
Indeed by Gauss's lemma the generator quotients are polynomial and
$Dt\le L+W-b-i(\Delta(G)+w(G))$, with $b>(i-1)\eta$.
Multiplication by the common divisor is injective. Since $Z_i$ decreases,
summation by parts gives
$$
 S\le\sum_{i\ge1}\lfloor i\eta\rfloor(Z_i-Z_{i+1})
 \le\eta\sum_{i\ge1} Z_i .
$$
Thus each test returns a rational lower bound $S/\sum Z_i$ on $\eta$.
Round up only for an integral excess or to compare with integral $\gamma$.

On Q the shifts $(q,4q,q)$ give ceilings
$41430574,82866066,124306477,165751808,207202059$ for $q=1,\ldots,5$.
Thus the full critical product has last degree at most four and each
critical factor has $\tau_H>41430573q_H$ with $q_H=q(H)$.
Row W with $(5,19,1)$ excludes weight at least 19. Testing one degree
above each entry below with last degree one, using T through weight 17
and W at 18, gives the degree bounds for every nonempty critical subproduct.

| Weight | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Degree | 56 | 54 | 53 | 51 | 49 | 47 | 45 | 42 | 40 | 37 | 33 | 29 | 24 | 18 | 10 |

Finally T with $(1,4,1)$ and slope $293/5$ gives ceiling
$185141302>\gamma$. Therefore $\Delta(G)\le\lceil293D/5\rceil-4-\gamma-1
=31275506287$.

## Mixed partials and the active product

For a nonzero mixed jet partial $P$ of order $r$ using slots of index
at least $j\ge1$, one has $g_a(P)\ge jg_a(H)/5$.
Indeed use the backward chart
$$
 X=a+T,\qquad Y_0=y_a+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5Z.
$$
The change from the free variables $U_0,\ldots,U_4$ to
$Y_1,\ldots,Y_4,Z=U_4$ is triangular and invertible over $F[T]$.
The coefficient of $T^b$ in $H$ here has $Z$-degree at most
$\lfloor b/5\rfloor$. An original slot derivative of index $i\ge j$
becomes $\partial_{Y_i}+(-1)^i T^{i-5}\partial_Z$. Thus every
surviving contribution has order at least
$b-(5-j)\lfloor b/5\rfloor\ge jb/5$, proving the claim.
On a trajectory where $P$ is nonzero, root counting at the hits gives
$\Delta(H)-r(D-4)\ge j(\Delta(H)+E)/5$, or
$$
 \Delta(H)\ge\frac{5r(D-4)+jE}{5-j}.                       \tag{2}
$$

On each critical factor remove the zeros of its order-$q_H$ last
partial. For $(w(H),q_H)=(18,1)$ also choose a monomial of weight 18
and, for each $j=1,2,3$, differentiate by its entire exponent vector
in slots $j$ through 4 if the order is positive. Remove the zeros of
these partials too. Each is nonzero by the chosen term and the large
characteristic, hence coprime to $H$ by smaller jet degree.

Call a factor active if it carries a regular listed solution remaining
outside its maximizing cofactor and these cuts. One may further restrict
the population as in the budget below. For the product $G_a$ of active
factors apply (2) separately with $j=4,r=q_H$ and add, obtaining
$$
 \Delta(G_a)\ge 5q(G_a)(D-4)+4\sum_H\tau_H .                \tag{3}
$$
The witnesses need not be the same trajectory.

If $q(G_a)=4$, (3) gives
$\Delta(G_a)+16+\gamma>20(D-4)+16\cdot41430573+16+\gamma>64D/3$.
Test Q with $(4,16,4)$ and slope $64/3$. Its ceiling
$185534730>\gamma$ excludes this case. Hence $q(G_a)\le3$.

For an individual active factor of last degree $q$ we have
$\Delta(H)+4q+\tau_H\ge5q(D-4)+4q+5\tau_H$.
First use $\tau_H>41430573q$ to permit slope $16q/3$.
Substituting the resulting rational bound back permits slope $38q/7$.
For Q with $(q,4q,q)$ this yields

| $q$ | Minimum integral excess |
|---:|---:|
| 1 | 46502161 |
| 2 | 93010517 |
| 3 | 139525071 |

In particular $\tau_H>46500000q$. To exclude $w(G_a)=18$ consider
three cases.

* For $q(G_a)=3$, (3) permits slope 15. Row W at $(5,18,3)$
  gives ceiling $190791694>\gamma$.
* For $q(G_a)=2$, (3) gives
  $\Delta(G_a)+18+\gamma\ge10(D-4)+8\cdot41430573+18+\gamma>21D/2$.
* For $q(G_a)=1$ there is a single factor $H$. Row W at $(5,18,1)$
  gives $E\ge\tau_H>179000000$. For the chosen weight-18 monomial
  write $x_j$ for the number of factors with index at least $j$,
  counted with repetition. Then $\sum_{j=1}^4 x_j=18$ and $x_4\le1$.
  Since $8+5+3+1<18$, one of $x_1\ge9,x_2\ge6,x_3\ge4$ holds.
  Apply (2) to the corresponding mixed partial. In all three cases
  $\Delta(H)+18+\gamma>21D/2$.

In the last two cases any weight-18 term must have at least six
positive factors since $3\cdot5+2<18$. Thus row W permits shifts
$(6,18,1,30)$ with slope $21/2$. The shifted sum is
$800156767164555761120578826$ and its ceiling $185135626$ exceeds
$\gamma$ by 6533. This proves $w(G_a)\le17$.

## When multiple factors survive

For $r=2$ or $3$ distinct active factors let
$\lambda=(\sum_H q_H/\tau_H)^{-1}$. For deficit $b$ divide generators
by $\prod_H H^{e_H}$ with $e_H=\lceil b/\tau_H\rceil$.
Put $i=\lceil b/\lambda\rceil$. Since $\sum_H e_Hq_H\ge i$, the
divisor costs at least $i(1,4,1,5)$ in the four gradings. Moreover
$$
 \sum_H e_H(\Delta(H)+w(H))\ge
 [5(D-4)+4]i+4rb
$$
by (2) and $e_H\tau_H\ge b$. Thus $Dt\le L+W-[5(D-4)+4]i-(4r+1)b$
for the quotient. Use (1) with intercept $L+W+(4r+1)\gamma$ and
slope at most $[5(D-4)+4+(4r+1)\lambda]/D$, since
$b>(i-1)\lambda$ and $\lambda\le\gamma$. The divisor can depend on
$b$ but is common to all generators at that deficit. Summing as before
bounds $\lambda$ below by the resulting ratio on row Q.

Start at $\lambda\ge46500000/3$ and update the lower bound at each
slope. Use $21/4,23/4$ for two factors and $43/8,61/10,43/7$ for
three. From the final rational bound $\lambda\ge a$ and last degrees
of the other factors summing to $q'$, one has
$\tau_H\ge q_H/(1/a-q'/\gamma)$. The minimum integral excesses are

| Last degrees | Required excess in the displayed order |
|---|---|
| $1+1$ | 62881785 each |
| $1+2$ | 95227027 and 125763569 |
| $1+1+1$ | 97501509 each |

## Population accounting

Use [the preliminary population argument](eliminant-population.md)
through its outside and singular charges $O(w_0)+D(w_0)$.
Here $w_0$ is the weight of the preliminary common product.
These charges alone are below $B$ for every $w_0$, including zero.
Consequently an over-budget list leaves regular solutions on a
nonempty product $G_c$ critical for both **preliminary** supports.
Use its original bounds $w=w(G_c)\le20$ and $d_w$ from
[the regular section](eliminant-population.md#the-proper-section-by-the-eliminant).
Every remaining trajectory solves just one such factor.

For each factor $H$ of $G_c$, use the new cofactor $B_H$ from the
source above. If $H$ is noncritical for this source the section
removes all its remaining trajectories. Otherwise multiply $B_H$ by
the selected partials, allowing up to five nonzero positive-order
mixed jet partials in total, including the ones required above.
This gives a proper second equation for each $H$ by coprimality.
The second equation may involve $Y_4$. The Taylor recurrence on the
regular open comes from $H$, and the second equation is used only
as a proper section there. Thus the same complete intersection and
differential cut estimate applies with no length discount. Even with
different second equations, the mixed degree bound sums by linearity
in the actual first degree pair using the common filtration
$(s_w,w+1)$ with $s_w=\max(d_w,w+1)$.

The new second pair is bounded by
$(322758+5\cdot56,180048+5\cdot18)=(323038,180138)$.
Optionally multiply by the nonzero [compressed eliminant](compressed-eliminant.md),
coprime to every $H$ since it omits $Y_4$, allowing the previous
conservative pair $(113031,45073)$ for it. Both choices fit the
$(440000,240000)$ guards of the preliminary proof, including its
characteristic checks. The larger free order changes only the
construction of the second section, with $L+5<B$.

Maximize $O(w_0)+D(w_0)+\phi(s_w,w;u,z)Q_3$ in the preliminary
notation for second caps $(u,z)$, $4\le w_0\le59$, $4\le w\le20$
and either $w=w_0$ or $w\le w_0-4$. Both maxima occur at $(59,20)$.

| Second caps | Discarded ceiling $C$ | At least one factor carries at least |
|---|---:|---:|
| $(323038,180138)$ | 6400834021241597300262484532899480650 | 49231451200239019709519889998000681279 |
| $(436069,225211)$ | 7043087284827791580464887485671662666 | 49017366779043621616119089013743287274 |

Indeed at least $B+1-C$ trajectories remain, carried by at most
three active factors since each has positive last degree. The second
row also keeps all these trajectories outside the compressed eliminant.
Neither row bounds the number of regular trajectories that can
remain on an individual active factor.

Run the [preliminary verifier](../../../scripts/probes/fourth_order_lists/eliminant_population.py)
and [active product verifier](../../../scripts/probes/fourth_order_lists/active_products.py)
with assertions enabled. The latter recomputes the support moments,
checks the triangular ranks and shifted counts at two specializations,
and enumerates both population budgets.

    python3 -B scripts/probes/fourth_order_lists/eliminant_population.py
    python3 -B scripts/probes/fourth_order_lists/active_products.py
