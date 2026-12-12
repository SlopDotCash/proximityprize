# Pair products from jets at infinity and shared anchor roots

Use the [conjugate-anchor setting](list-pair-products.md) on any
injective grid of size $n=2^{30}$ over a sponsor prime field, at any
positive width. Write $K=\mathbf F_p$ or $\mathbf F_p(T)$ after packing,
$k=n/q$, $D=k-1$. Take $L$ distinct messages of degree at most $D$
with at least $A$ hits each on one received word. For a translation
$b\in K[X]$ of degree at most $D$ and a fixed conjugate pair
$\alpha,\bar\alpha\in\mathbf F_{p^2}\setminus\mathbf F_p$, put
$$
 v_f=\frac{f-b-\alpha}{f-b-\bar\alpha},\quad s_f=\operatorname{div}(v_f),
 \quad d_f=\deg(f-b).
$$
Remove the at most $\lfloor n/A\rfloor$ constant translates, whose
hit sets are disjoint. Write $S_b$ for the remaining geometric divisors
and $N$ for the number of remaining messages. When $N>0$ write
$\rho_b=|S_b+S_b|/N^2$. The functions are normalized to one at infinity,
so divisors determine functions and divisor sums count distinct products.

**Written bounds.** The following strict lower bounds hold simultaneously
for every translation and anchor pair. The last column gives $t$ such
that $|S_b+S_b|>2^t N$ for an original list exceeding the sponsor
budget $\lfloor p/2^{128}\rfloor$.

| Rate | Agreements $A$ | $\rho_b$ above | Expansion bits |
|---:|---:|---:|---:|
| 1/2 | 549453857 | 0.19309 | 124 |
| 1/4 | 278921215 | 0.09197 | 123 |
| 1/8 | 142606335 | 0.02655 | 121 |
| 1/16 | 71303167 | 0.00027820 | 114 |

At sixteenth rate, on any nonempty sublist whose translated messages
have both anchor fibres squarefree, the factor for that sublist
improves to **0.005946**.

There are also few translations with $\rho_b\le c$ for the larger
thresholds below. Fix the anchors and an arbitrary $b_0$ of degree
at most $D$. The constant column bounds the number of such translations
in $b_0+K$ for any list with $N>0$. The final column bounds their number
in $b_0+K[X]_{\le d}$ for over-budget lists.

| Rate | $c$ | Constant shifts | Perturbation degree $d$ | Translations |
|---:|---:|---:|---:|---:|
| 1/2 | 0.21 | 41 | 629400 | 81 |
| 1/4 | 0.15 | 26 | 786480 | 51 |
| 1/8 | 0.08 | 26 | 387496 | 51 |
| 1/16 | 0.04 | 42 | 73800 | 84 |

These strengthen the [pair-product bounds](list-pair-products.md) at the
same agreement counts. They give necessary conditions and leave the
[unrestricted first failures](grand-list-experiments.md) open.

## Recovering the order of a ratio

On a nonempty sublist of the remaining messages, draw $F,G$ independently
and uniformly. Resample $(F',G')$ independently conditional on
$Z=s_F+s_G$. Let $\rho$ denote the sublist's normalized product count.
Then $\Pr(F=F')=\rho$ since each possible first factor determines the
second given $Z$. Write $M=\min(n,2A)$ and choose exactly $A$ hits per
message. Let $W$ count sites selected by both $F,F'$ or by both $G,G'$.
The [grid and scalar estimates](list-pair-products.md#resampling-at-fixed-product)
give, for $z=A/n$,
$$
 \mathbb EW\ge n\beta(z),\qquad \beta(z)=2(z-0.2929z^2)^2,\qquad
 \mathbb E\|s_F-s_{F'}\|_1/2\le\gamma\mathbb Ed_F
$$
with $\gamma=1.13096$, or $\gamma=1$ in the
[squarefree case](list-pair-products.md#a-stronger-special-case).

For distinct $f,h$ subtraction of fractions gives
$$
 \omega(f,h)=\operatorname{ord}_\infty(v_f/v_h-1)
             =d_f+d_h-\deg(f-h).
$$
Put $\omega(f,f)=\infty$. For sublist degrees in $[l,u]$ we have
$$
 \|s_F-s_{F'}\|_1/2\ge \min(u,\omega(F,F'))+W-(u+M)\mathbf1_{F=F'} .
$$
Indeed the left side is $d_F+d_{F'}$ less the common same-sign anchor
multiplicities. Off the diagonal these use zeros of $F-F'$ away from
the grid, and each site counted in $W$ uses another zero by cancellation
in the product. On the diagonal also $G=G'$ and $W\le M$.

## Collisions of truncated expansions

For $l<t\le u$ let $U,V,U'$ be the expansions at infinity of
$v_F,v_G,v_{F'}$ modulo $(X^{-1})^{\lceil t\rceil}$. These principal
units generate a finite abelian group. Indeed its finitely many
generators have exponent dividing $p$ since $p>D$. The product $UV$
is determined by $Z$, and
$$
 x=\Pr(U=1)=\Pr(d_F\ge t),\qquad
 \Pr(U=U')=\Pr(\omega(F,F')\ge t).
$$
For a complex character $\chi$ of this group put
$\phi=\mathbb E\chi(U)$ and $r=|\phi|$. The $Z$-measurable variable
$Y=\phi+\bar\phi\chi(UV)$ satisfies
$\mathbb E[\chi(U)\overline Y]=2r^2$ and
$\mathbb E|Y|^2=2r^2(1+r^2)$ by independence. Cauchy–Schwarz yields
$$
 \mathbb E|\mathbb E(\chi(U)\mid Z)|^2\ge \frac{2r^2}{1+r^2}
 \ge\gamma r-\eta .
$$
The case $r=0$ is immediate. Average over characters. By orthogonality
and conditional independence the left side averages to $\Pr(U=U')$,
and the mean of $r$ dominates the mean of $\Re\phi$, which equals $x$.
Thus $\Pr(U=U')\ge\gamma x-\eta$.

For a second estimate, within each degree keep the larger side of
each pair of opposite leading coefficients of $f-b$, retaining at least
half the messages. Apply the resampling argument afresh to this sublist.
The first term of $v_f-1$ has coefficient $(\bar\alpha-\alpha)$
divided by that leading coefficient. Hence products have order of
departure from one equal to the minimum degree. In particular $UV=1$
only when $U=V=1$. On $UV=s\ne1$, the two distinct possibilities
$U=1$ and $U=s$ have the same conditional probability $p_s$ by symmetry.
Refining conditioning from $UV$ to $Z$ only increases the mean sum of
squares of conditional probabilities by Jensen. For $x<1$ this gives
$$
 \Pr(U=U')\ge x^2+2\sum_{s\ne1}\Pr(UV=s)p_s^2
 \ge x^2+\frac{2x^2(1-x)^2}{1-x^2}
 =\frac{x^2(3-x)}{1+x}\ge\gamma x-\eta ,
$$
using $\sum_{s\ne1}\Pr(UV=s)p_s=x(1-x)$. The endpoint $x=1$ follows
directly. The two choices of $\eta$ are certified on $[0,1]$ by
clearing the positive denominators of the two rational inequalities.

| $\gamma$ | All messages | After selection |
|---:|---:|---:|
| 1.13096 | 0.1777 | 0.1557 |
| 1 | 0.1349 | 0.1135 |

Below $l$ the collision probability is one. Integrating the tail
estimate and using the ratio bound gives
$$
 \rho\ge C(l,u;\eta)=
 \frac{n\beta(z)-(\gamma-1)l-\eta(u-l)}{u+M}.
$$
At the first three rates take $[0,D]$ without selection. At sixteenth
rate use endpoints $0,531,821,948,1000$ in thousandths of $D$, or
$0,364,1000$ in the squarefree case. Include left endpoints and the
last right endpoint. Select in all but the final bin. Within-bin
products from selected bins have order of departure from one in that
bin. Final-bin products have order at least its lower endpoint, even
for the identity product. Thus these product sets are disjoint. If the
original bin populations are $N_i$ and the coefficients $C_i$, then
$$
 |S_b+S_b|\ge \sum_i C_i N_i^2/a_i
 \ge N^2\Big/\sum_i a_i/C_i,
 \qquad a_i=4\ \text{except for the final }a_i=1 .
$$
For the expansion bits use $N\ge B+1-\lfloor n/A\rfloor$, where
$B=\lfloor P_{\rm BLS}/2^{128}\rfloor$.

## Small product counts require opposite anchor roots

Work now with the entire remaining list. Write
$$
 U_f=\frac{2(f-b)-\alpha-\bar\alpha}{\alpha-\bar\alpha},
 \qquad v_f=\frac{U_f-1}{U_f+1}.
$$
For a product $v_fv_g$ use the [reduced invariant](list-pair-products.md#one-nonidentity-product)
$$
 \frac{1-v_fv_g}{1+v_fv_g}=\frac{U_f+U_g}{U_fU_g+1}=\frac PQ .
$$
Take $Q$ monic and $P,Q$ coprime, including $P=0,Q=1$ for the identity.
The polynomial $H$ with $U_f+U_g=HP$, $U_fU_g+1=HQ$ is nonzero
and determines the unordered pair by sum and product. Write
$h_b(f,g)=\deg H$. It counts opposite anchor coincidences with the
minimum of the two multiplicities. Indeed subtracting $U_f(U_f+U_g)$
from $U_fU_g+1$ gives $1-U_f^2$. At $U_f=\pm1$ this has the order of
$U_f\mp1$ and the gcd with $U_f+U_g$ has the claimed order.

Let $J_x$ indicate a selected hit by either $F$ or $G$ and use $J'_x$
for the second pair. If $h_x$ is the single-message selection frequency,
conditional independence and Jensen give
$$
 \mathbb E\sum_x J_xJ'_x\ge\sum_x g(h_x),\qquad g(y)=(2y-y^2)^2 .
$$
Take $t=\min(z,0.1835)$. The tangent of $g$ at $t$ is a lower bound
on $[0,1]$ since the remainder divided by $(y-t)^2$ is
$y^2+(2t-4)y+3t^2-8t+4$, decreasing to $1-6t+3t^2\ge0$.
Thus the last sum is at least $T=n(g(t)+g'(t)(z-t))$.

At a common union hit the product and the received value determine
the unordered pair of values by cancellation. Therefore $H=H'$ there
since $P,Q$ have no common zero. Distinct unordered pairs give a
nonzero difference polynomial of degree at most $h_b(F,G)+h_b(F',G')$.
Identical unordered pairs occur with probability at most $2\rho_b$
by symmetry and contribute at most $M$ sites. Hence
$$
 T\le2\mathbb E h_b(F,G)+2M\rho_b .
$$
In particular a translation with $\rho_b\le c$ needs mean cancellation
at least $h_*=(T-2Mc)/2$.

## Counting translations by shared jets

For each ordered pair of original messages use as possible occurrences
the geometric roots of $f-g\pm(\alpha-\bar\alpha)$, counted once at
each multiplicity level. These polynomials are nonzero because the
anchor difference lies outside $K$, and have disjoint roots. There
are at most $2D$ occurrences per pair. For each translation take none
if either member was removed. Otherwise take all levels up to the
opposite-anchor cancellation depth, giving exactly $h_b(f,g)$.
The sign fixes the orientation, and a level $j$ requires the prescribed
values of $b$ modulo $(X-a)^j$ at that root $a$.

Constant shifts remove the same messages and have disjoint occurrences.
Averaging over remaining pairs therefore bounds their exceptional
count by $\lfloor 2D/h_*\rfloor$.

For degree-$d$ perturbations take the disjoint union over **all** ordered
pairs, assigning each occurrence mass $1/L^2$. The universe has mass
at most $2D$. An exceptional translation for an over-budget list has
selected mass at least
$$
 H_*=\left(1-\frac{\lfloor n/A\rfloor}{B+1}\right)^2 h_*.
$$
Two distinct translations can share a level $j$ at $a$ only if their
difference vanishes to order at least $j$ there. This gives at most
$d$ root-level choices across all pairs. For each such choice, fix the
first translation. Let $u,v$ be the fractions of all original messages
whose translates equal $\alpha,\bar\alpha$ respectively modulo
$(X-a)^j$. These groups are disjoint, so the mass of ordered pairs
at this level is at most $2uv\le1/2$. The shared mass is thus at most
$e=d/2$.

Trim each of any $m$ exceptional sets to mass $H_*$, splitting atoms
as needed. Cauchy–Schwarz on the sum of their indicators gives
$$
 m^2H_*^2/(2D)\le mH_*+m(m-1)e,\qquad
 m\le\left\lfloor\frac{2D(H_*-e)}{H_*^2-2De}\right\rfloor
$$
when $H_*^2>2De$. This works also over infinite $K$ by taking
arbitrary finite subcollections.

## Verification

The [exact checker](../../../scripts/probes/list_pair_tails.py) uses
the [earlier verifier](../../../scripts/probes/list_pair_products.py)
for the scalar certificates and the Bernstein test on 128 panels.
It checks both tangents, all collision inequalities, positivity of the
bin factors and denominators, expansion bits and exceptional counts.
Run with assertions enabled.

    python3 -B scripts/probes/list_pair_tails.py
