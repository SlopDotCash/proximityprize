# Contact thresholds and the height of the critical product

At half rate with **722,000,000 agreements**, the entire squarefree
product $G$ of the critical fourth-order factors defined below satisfies
$$
 \deg_Y G\le64,\qquad w(G)\le20,\qquad
 \deg_{Y_4}G\le5,\qquad \Delta_*(G)\le35\,486\,562\,831.
$$
For each irreducible fourth-order factor $H$ there is a single
polynomial $B_H$ coprime to $H$ over $F(X)$. Every regular listed
solution of $H$ outside $B_H=0$ solves a critical factor and has
contact excess at least **34,722,859** on every choice of the required
hits. These are constraints on possible trajectories. Counting them
and the proper intersections remains necessary for a list bound.

## The source

Work over any prime field of size at least the BLS scalar prime on
an injective grid of size $n=2^{30}$. For positive finite interleaving
width use [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Let $F$ be the resulting coefficient field and $K=F(X)$. Use
$k=2^{29}$, $D=k-1$, $A=722000000$ and any received word $y$.
The listed messages have degree at most $D$ and at least $A$ hits.
Write $j_4f$ for their jets of Hasse derivatives, including the value.

Take the [primary support](hermite-layers.md#the-source-and-heights)
of jet monomials with caps
$$
 (v,W,c,C)=(3317,1843,401,11681)
$$
on total jet degree $u$, weight $w=\sum_{j=0}^4 j\beta_j$ for
exponents $\beta$, last exponent $\beta_4$ and grade $3u+2x$,
where $x=\sum_{j=1}^4\beta_j$. For a polynomial take the maximum
of each grading separately. Discounted degree $\Delta_*$ assigns
weight 1 to $X$ and $D-j$ to $Y_j$. At a site $a$ let $g_a(Q)$ be
the order in $T$ with all the $U_i$ free after substituting
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_j=U_{j-1}+TU_j\quad(1\le j\le4).
$$
For nonzero polynomials the order is finite by invertibility over
$F(T)$. It adds on products, as does each maximum grading by
multiplication of highest homogeneous parts.

Let $\mathcal C$ consist of polynomials over $F[X]$ on the support
with $g_a(Q)\ge m=2480$ at every site. Put
$$
 L=mA=1790560000000,\qquad \gamma=A-D+4=185129093.
$$
For $1\le t\le L$ let $V_t$ be the $K$-span of the generators
$Q\in\mathcal C$ with $\Delta_*(Q)\le L-t$. Then
$$
 \sum_{t=1}^L\dim_K V_t\ \ge\
 S=LZ-C_*=166489840945840043469739,                         \tag{1}
$$
where $Z=50822371600969$ counts monomials. Here
$C_*=90834015852885212596530261$ is the sum of $Du-w$ over the
support plus $n$ times the [triangular rank](triangular-contact.md#formula)
at $m$. Indeed the polynomial coefficient space below $L$ has
dimension $\sum (L-Du+w)_+$ over $F$, and free contact costs at most
$n$ times that rank. For each integer $b=0,\ldots,L-1$ filter the
remaining space by discounted degree at most $b$. Its dimension
increment is the rank of the vectors of coefficients of $X^{b-Du+w}$
in the respective slots, with negative indices giving zero. Independent
such vectors lift to $K$-independent generators in $V_{L-b}$.
After clearing denominators in a putative relation, the terms with
largest multiplier degree would give a nontrivial relation among
the leading vectors. Summing proves (1).

## One cofactor for all choices of hits

Consider each irreducible $H\in K[Y_0,\ldots,Y_4]$ involving $Y_4$,
up to associates. Use a primitive representative in $F[X,Y]$.
For nonzero $Q\in\mathcal C$ of discounted degree below $L$ set
$e_H(Q)=\operatorname{ord}_H Q$ in $K[Y]$ and define
$$
 \tau_H=\max_Q\frac{L-\Delta_*(Q)}{e_H(Q)} ,
$$
taking the ratio as $+\infty$ for a zero denominator. The set is
nonempty by (1) and the maximum is attained since both integers
have bounded ranges. Call $H$ **critical** if $\tau_H\le\gamma$.
Every critical factor divides any one fixed candidate, so there are
only finitely many. Write $G$ for the product of one primitive
representative of each critical factor, taking $G=1$ for no factors.

Fix a maximizing $Q_H=H^e B_H$. Gauss's lemma gives $B_H\in F[X,Y]$
and the choice of the full exponent gives $H\nmid B_H$. For any
listed trajectory and any choice $I$ of $A$ hits put
$\sigma_I(H)=\sum_{a\in I}g_a(H)$. Then
$$
 \sum_{a\in I}g_a(B_H)\ge L-e\sigma_I(H).
$$
If $e=0$ this exceeds $\Delta_*(B_H)$. For $e>0$ it exceeds
$\Delta_*(B_H)=\Delta_*(Q_H)-e\Delta_*(H)$ whenever
$\sigma_I(H)-\Delta_*(H)<\tau_H$. In either case the cofactor
vanishes identically on $j_4f$. Indeed specializing the free variables
at a hit to the Hasse jets of $(f(X)-y_a)/(X-a)$ realizes the
trajectory with integral entries. Root counting now applies to
$B_H(X,j_4f)$ of degree at most $\Delta_*(B_H)$ if nonzero.

In particular, outside $B_H=0$ one has
$$
 \sigma_I(H)-\Delta_*(H)\ge\tau_H\quad
 \text{for every such }I.                                   \tag{2}
$$
For a regular solution of $H$ the left side is at most $\gamma$.
Indeed $H_{Y_4}(X,j_4f)$ is nonzero of degree at most
$\Delta_*(H)-D+4$, and differentiation in $U_4$ in the chart
gives order at least $g_a(H)-1$ for this separant at each hit.
Thus all regular solutions of a noncritical factor lie on its proper
intersection with $B_H$. This step makes no claim about singular
solutions. The cofactor depends on $H$ alone once the source is fixed.

## Individual and simultaneous thresholds

Let $Z_i(d,w,q,\mu)$ count monomials under the four support caps
reduced by $i(d,w,q,\mu)$, returning zero for any negative cap.
They are nonincreasing in $i$. For any lower bounds $(d,w,q,\mu)$
on the four gradings of $H$, the space of supported multiples of
$H^i$ has dimension at most $Z_i$ over $K$, by additivity and
injectivity of multiplication.

When $\tau_H$ is finite, every nonzero generator of $V_t$ has
$e_H(Q)\ge\lceil t/\tau_H\rceil$. By (1) and summation by parts,
$$
 S\le\sum_{t=1}^L Z_{\lceil t/\tau_H\rceil}
 \le\sum_{i\ge1}\lfloor i\tau_H\rfloor(Z_i-Z_{i+1})
 \le\tau_H\sum_{i\ge1} Z_i.                                  \tag{3}
$$
The middle sum allows all positive $t$, covering nonintegral
thresholds. For the following lower bounds on the first three
gradings use $\mu=\max(3d,5\lceil w/4\rceil)$, since a term of weight
at least $w$ contains at least $\lceil w/4\rceil$ positive factors.
The last column rounds $S/\sum Z_i$ up because the excess in (2)
is integral.

| $d$ | $w$ | $q$ | $\sum Z_i$ | Minimum excess |
|---:|---:|---:|---:|---:|
| 1 | 4 | 1 | 4794819608699558 | 34722859 |
| 2 | 6 | 1 | 3156320494289292 | 52748079 |
| 12 | 8 | 2 | 2031048928754575 | 81972344 |
| 15 | 8 | 1 | 1924787866750386 | 86497762 |
| 16 | 8 | 1 | 1888719130201448 | 88149603 |
| 10 | 9 | 1 | 1904076656865125 | 87438623 |
| 7 | 10 | 1 | 1806062282876138 | 92183887 |
| 3 | 12 | 3 | 1581425712177634 | 105278320 |
| 4 | 16 | 4 | 1179778257508702 | 141119605 |
| 5 | 20 | 5 | 938803556946257 | 177342576 |

The first row covers all factors involving $Y_4$. The excess exceeds
four, so [saturated contact](saturated-contact.md#1-a-sharp-contact-inequality)
forces zero polynomial variation at each remaining regular solution.
The [first four Taylor tail differentials](saturated-contact.md#2-detecting-the-kernel-with-only-r-rows)
are then independent since $p>\max(k+3,\Delta_*(H)+4)$, already
implied by $\Delta_*(H)<L$ for a critical factor.

For the whole critical product the same generator is divisible
by every $H^{\lceil t/\gamma\rceil}$ simultaneously. Distinct factors
are coprime over $K$, hence $G^{\lceil t/\gamma\rceil}$ divides
the generator. This does not require a common maximizer of the
ratios. For nonempty product, (3) therefore gives
$$
 S\le\gamma\sum_{i\ge1} Z_i(G),\qquad
 \lfloor S/\gamma\rfloor=899317542412634,                     \tag{4}
$$
where the shifts now bound the gradings of the product itself.
Weight at least 21 permits shifts $(6,21,0,30)$ with sum
$889793763752743$. Total jet degree at least 65 permits shifts
$(65,4,1,195)$ with sum $887956562364376$. Each contradicts (4).
Thus $w(G)\le20$ and $\deg_Y G\le64$. The last degree is at most
five by its weight cost.

## Simultaneous height bound

Suppose $G\ne1$. Write $i=\lceil t/\gamma\rceil$ and divide the
polynomial generators of $V_t$ by $G^i$. This division takes place
in $F[X,Y]$ by primitivity and Gauss's lemma. No height bound on
arbitrary $K$-linear combinations is needed. Each quotient has
discounted degree at most $L-t-i\Delta_*(G)$ and weight at most
$W-4i$. Thus for each of its monomials of total jet degree $u$,
$$
 Du\le L+W-t-i(\Delta_*(G)+4).                               \tag{5}
$$
Let $B_i(a)$ count the shifted support with reductions $i(1,4,1,5)$
and the additional cut $u\le a$, with $B_i(a)=0$ for $a<0$.
Equation (5) gives an upper bound on the dimension of the quotient
span and hence on $\dim_K V_t$ by injectivity of multiplication.
Only $i\le c=401$ can contribute, and $c\gamma\le L$.

For a coarse check, if $\Delta_*(G)+4+\gamma\ge hD$, use the
first $t$ in each interval to obtain
$$
 S\le\gamma\sum_{i=1}^{c}
 B_i\left(\lfloor(L+W+\gamma-1)/D\rfloor-hi\right).
$$
For $h=66,67$ the sums are $905054219443645$ and $892444333116789$.
The latter is too small, giving $\Delta_*(G)\le35785221939$.

Retain the individual $t$ to sharpen this estimate. For a proposed
lower bound $b$ on $\Delta_*(G)$ take Euclidean division
$$
 L+W+\gamma-1-i(b+4+\gamma)=Da_i+r_i,\qquad 0\le r_i<D,
 \qquad u_i=\min(\gamma,r_i+1).
$$
Writing $t=(i-1)\gamma+1+j$ for $0\le j<\gamma$, the degree cap
from (5) is at most $a_i$ through $j=r_i$, then at most $a_i-1$.
Summing gives the necessary inequality
$$
 S\le \sum_{i=1}^c\left(u_iB_i(a_i)+(\gamma-u_i)B_i(a_i-1)\right).
$$
The right side is nonincreasing in $b$ by (5). At $35486562831$
it is $166489840949321767103781$, and at $35486562832$ it drops
to $166489840945081271415105<S$. This proves the stated height
cap. It also holds for the empty product, of discounted degree zero.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/critical_product.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/critical_product.py
