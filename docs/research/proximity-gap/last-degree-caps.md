# Keeping the last degree in the deletion count

Let $n=2^{30}$ and $k=2^{26}$. For any injective grid over a prime
field of order $p\ge P_{\rm BLS}$ as in [compressed contact](compressed-contact.md),
at most $\lfloor p/2^{128}\rfloor$ messages agree with any centre in
at least **206,192,233** sites. This holds at every positive
interleaving width. The first failing error count is therefore **at
least 867,549,592**, improving the [discriminant bound](discriminant-caps.md)
by 9,697. This is a computer-assisted written bound. The exact first
failure remains open.

At each deletion two equations vanish. The old charge used their
total degrees and derivative weights. A third constraint on the last
Taylor coordinate removes a substantial part of the count. The
subtraction below comes from one filtered monomial count with all
three constraints imposed. Subtracting one degree upper bound from
another would give no such conclusion.

## Interpolation

Use the [primary construction and scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with $A=206192233$, $D=k-1$ and $B=kn/A$. Write $(d,w,q)$ for total jet
degree, weight with weights $(0,1,2,3,4)$, and degree in $Y_4$.
In addition to the usual support $(m,W,v,c)$, bound the number
$x=\alpha_1+\cdots+\alpha_4$ of positive-order slots of a monomial
$Y^\alpha$, counted with multiplicity. This is the case $(0,1,C)$
of [clipped rank](clipped-rank.md). The primary parameters are
$\ell=46$ and $b=59$.

| Support | $(m,W,v,c)$ | $C$ | Local rank |
|---|---|---:|---:|
| Primary | $(2148,3081,6485,454)$ | 2659 | 130809477666085480 |
| Auxiliary | $(16200,23164,49774,3201)$ | 20662 | 23329983923598034081650 |

Both caps are preserved by translating the received ordinate. Use
the **restricted** primary family throughout. The primary jet count
and total-degree moment are 794174425460046 and 3074266595021477988.
The strict cutoff $L_4=436637257232$ satisfies the primary inequalities
(3) of coupled incidence with contact margin 4907602. The product of
the $\ell$th powers of all exceptional factors divides every nonzero
member of this family. Additivity therefore bounds the three degrees
of their squarefree product by
$$
 (d_0,w_0,q_0)=
 (\lfloor6485/46\rfloor,\lfloor3081/46\rfloor,\lfloor454/46\rfloor)
 =(140,66,9).
$$

For the auxiliary, the jet count, total-degree moment and weight
moment are respectively 19220747559267667644, 569496237900776640077789
and 350273058083040068270470. Thus $Dv\le mA$ and the initial
surplus $mAZ-DP+U-nR$ is 934711368589745019549367639363.

Use [ordinary quotient contact](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
with allowance $A-D+4$. For clarity, if the current product has
degree $x_G$ in the positive-order variables jointly, the actual
quotient stage $i$ uses $x\le C-ix_G$. This keeps multiplication and
rank cancellation valid. The verifier relaxes this to $x\le C$ only
in the nonnegative width loss. Hence the loss remains an upper bound
nonincreasing in $d,w,q$. No degree clipping is imposed on the
incidence charts using this extra count $x$.

The terminal degree caps are unchanged from the discriminant proof.

| Last degree | Initial weight | Total-degree caps at successive weights |
|---|---:|---|
| 1 | 4 | 46,44,41,38,35,32,28,22,16,7 |
| 2 | 8 | 33,29,25,19,13,4 |

Test the next degree at each weight, then $(4,14,1)$ and $(4,14,2)$.
The separate test $(3,12,3)$ covers all $q\ge3$ since $d\ge q$ and
$w\ge4q$. The smallest of these nineteen quotient margins is
267863542199427703106040 at $(20,11,2)$.

## A third bound on Taylor prefixes

Fix a terminal triple $(d,w,q)$, including $(0,0,0)$ for the empty
product. The degrees of deleted factors sum componentwise to at most
$$
 (s,t,r)=(d_0-d,w_0-w,q_0-q).
$$
In every tested case $s\ge2$, $t\ge4r$ and $r\ge1$. Define
$$
 E=2s-2,\qquad F=2t-7,\qquad g=2r-1.
$$
Let a deleted irreducible factor $H$ have **actual** degrees
$(a,b',j)$ with $j\ge1$. Use the ordinary Taylor chart at a
transcendental centre with initial coordinates $c_0,\ldots,c_4$ and
separant $S=H_{Y_4}\ne0$. The [ordinary recurrence](graded-primary.md#the-cost-of-solving-a-regular-equation)
at offset $h\ge1$ gives
$$
 c_{4+h}=N_h/S^{2h-1},\quad
 \deg N_h\le1+(2h-1)(a-1),\quad
 \mathrm{wt}(N_h)\le4+h+(2h-1)(b'-4).
$$
We also have
$$
             \deg_{c_4}N_h\le1+h+(2h-1)(j-1).
$$

Indeed, after removing the unknown linear term, an occurrence in
slot $i$ at offset $z$ uses $c_{i+z}$. If $i+z\le4$, its last degree
is at most $\mathbf1_{i=4}+z$. Otherwise let $u=i+z-4$. Then
$1\le u<h$, and by induction its numerator has last degree at most
$$
  1+u+(2u-1)(j-1)\le\mathbf1_{i=4}+z+(2u-1)(j-1).
$$
The sum of offsets is at most $h$ and at most $j$ occurrences start
in slot four. The sum of the denominator exponents $2u-1$ is at
most $2h-2$, since a single $u$ is below $h$ and several sum to
at most $h$. Clearing to this common exponent adds at most $j-1$
per extra power of $S$. The numerator before final division thus
has last degree at most $j+h+(2h-2)(j-1)$ as claimed. This includes
$h=1$ when there are no positive excesses.

For a prefix of length $L$ containing computed coefficients, put
$h=L-5$. After clearing to $S^{2h-1}$, earlier coefficients and
constants satisfy the same bounds. In particular
$1+h+(2h-1)(j-1)\le L(2r-1)$. The first two bounds likewise give
$LE,LF$ using $a\le s$ and $b'\le t$. Shorter prefixes consisting
only of retained coordinates fit directly. Every affine condition
on a length-$L$ prefix therefore belongs to filtration level $L$
for the three caps $(E,F,g)$.

## Removing the last-coordinate tail

Let $M$ denote the bilinear form $\Phi_4(E,F;\cdot,\cdot)$ from
[filtered incidence](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).
In the chamber $1\le F\le E$ it is
$$
 M((a,b'),(u,z))=
 \frac{F^2}{24}\left[F(az+b'u)+(3E-25F/12)b'z\right].
$$
Set $e=E-g$, $f=F-4g$ and let $M'$ be the same form at $(e,f)$
when $f>0$, zero otherwise. Write $p_4=(1,4)$. For an equation of
actual tridegree $(a,b',j)$ put $X=(a,b')$ and $X^-=X-jp_4$.
All entries of $X^-$ are nonnegative by considering a term using
$j$ copies of $c_4$. Use $Y,Y^-$ analogously for the auxiliary $Q$,
of actual last degree $z_Q$.

The two equations are coprime by the [deletion argument](telescoping-quotient.md#removing-the-factors-one-at-a-time).
Their common locus has dimension at most three. Its filtered degree
in dimension three is at most
$$
                     M(X,Y)-M'(X^-,Y^-).                 \tag{1}
$$
To prove this, let $C(a,b')$ count monomials on the five retained
coordinates through total degree $a$ and weight $b'$. Imposing last
degree at most $j$ gives exactly
$$
 C(a,b')-C(a-j-1,b'-4(j+1)).
$$
Use this count at level $L$ with caps $(LE,LF,Lg)$, then take the
two finite differences in the actual tridegrees of $H,Q$. Indeed
the spaces of bounded multiples intersect in bounded multiples of
$HQ$ by coprimality and additivity of **all three** degrees.
On the excluded tail the shift from $H$ thus changes from $X$ to
$X-jp_4$, and likewise for $Q$. Fixed offsets $-1,-4$ do not affect
the leading term after differencing. Formula (20) of coupled incidence
gives (1), with lower-order periodic terms of order at most $L^2$.
If $f\le0$ the tail has at most bounded weight and makes no
dimension-three contribution. On each nonempty regular part the
retained coordinates give finite fibres, so the prefix bound gives
the charge (1) times $B^3$.

## Enlarging actual degrees safely

The verifier checks $F\le E$ and, whenever $f>0$, $f\le e$ and
$$
 F^3\ge f^3,\qquad
 F^2(36E-25F)\ge f^2(36e-25f)\ge0.
$$
Thus $M'$ and $M-M'$ have nonnegative coefficients. For fixed last
degrees $j,z_Q$, expand (1) as
$$
 (M-M')(X^-,Y^-)+jM(p_4,Y^-)
 +z_Q M(X^-,p_4)+j z_Q M(p_4,p_4).
$$
Consequently it is nondecreasing in each ordinary degree with the
last degrees fixed. With the ordinary degrees fixed, increasing either
last degree also increases the bound weakly by shrinking the subtracted
term in (1), provided the shifted vectors remain nonnegative.

First increase each auxiliary pair to $(v,W)$, then its last degree
to $c$. This is legitimate because $v\ge c$ and $W\ge4c$. Now
the auxiliary directions are common. Sum (1) over the deleted
factors by bilinearity, using their **summed actual** directions and
summed actual last degree. Increase the summed pair to $(s,t)$,
then the summed last degree to $r$. Here $s\ge r$ and $t\ge4r$.
The resulting deletion multiplier is
$$
 J_{\rm last}=
 M((s,t),(v,W))-M'((s-r,t-4r),(v-c,W-4c)).
$$
In particular the aggregate last degree is spent only once. The
filtration caps were fixed before this summation.

## Complete charge and reproduction

Use the [undoubled primary estimate](terminal-caps.md#paying-for-each-possible-final-product)
since $46^3\le54(46-3)^2$. The verifier checks the rounded bound
against the pinned codimension-two formula. Keep the conservative
reserve $(1+w_0)n^2$ from the discriminant calculation. For each
terminal product add $J_{\rm last}B^3$ and the
[discriminant multiplier](discriminant-caps.md#why-the-discriminant-matters)
times $B^4$, comparing each irreducible quadratic with all possible
linear splits.

The maximum across 406 terminal cases occurs at $(19,11,2)$.
Here $(s,t,r)=(121,55,7)$, $(E,F,g)=(240,103,13)$ and $(e,f)=(227,51)$.
The ordinary deletion multiplier is $38656233447359/72$, reduced by
$247210424577/8$. The final product multiplier is
$289632662504809/34359738368$.

| Calculation | Complete charge ceiling |
|---|---:|
| Without the last-degree correction | 155407422860779504070280961369803544215 |
| With the correction | 154088561455921287974491846848594685429 |

The minimum budget is $154095187621958656428822154526901524485$,
leaving slack $6626166037368454330307678306839056$. At $A-1$
the $(20,11,2)$ quotient margin is $-30312272048248185266993$.
This control rules out that test with these inputs only.

Run the [verifier](../../../scripts/probes/fourth_order_lists/last_degree_caps.py)
from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/last_degree_caps.py
```
