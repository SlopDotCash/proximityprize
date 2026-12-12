# Why a reciprocal locator swap loses a general Paley bias

The [partition estimate](paley-grid-partition.md) uses independent
factors. There is a way to move the two multiplicative centers of
an arbitrary Paley rectangle apart while preserving every sign.
It uses a common multiplier. The question is how much dependence
one must retain when resampling it.

Here is a quantitative obstruction valid for **arbitrary sets**.
Suppose both sides have size $m=p^{\alpha+o(1)}$, $\alpha>0$,
and bias $p^{-o(1)}$. At almost every new center the shared
multiplier retains that bias. But any distribution on the two
lifted row indices that retains comparable bias must have squared
$L^2$ density at least $m^{1-o(1)}$ relative to independence.
The shared index itself costs $m^{1+o(1)}$. Thus taking independent
copies in the locator argument would lose the signal even if the
original conjecture were false.

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PaleyReciprocalSwap.lean)
gives the change of variables, the two-preimage bound and the
integer second moment for every subset of the remaining lifts over
odd finite fields. The coupling conclusion and the realization by
locator blocks are written. The [probe](../../../scripts/probes/probe_paley_reciprocal_swap.py)
checks 496,688 lifts over 15 prime fields and the example below.

## Moving the center

Let $A,B\subseteq\mathbb F_p^\times$ have sizes $m,n>0$. Write
$\chi$ for the quadratic character extended by zero. For $t$ in
the field put
$$
 \phi_x(r)=x(r-r^{-1}),\quad
 \mathcal R_t=\{(x,r)\in A\times\mathbb F_p^\times:\phi_x(r)=t\},
 \quad M_t=|\mathcal R_t|.
$$
If $(x,r)\in\mathcal R_t$ then
$$
            r(xr-t-y/r)=x-y.
$$
Thus multiplying the first locator by $r$ and the second by $1/r$
preserves every sign up to the row factor $\chi(r)$. The second
center moves from zero to $t$.

Put $b_x=\mathbb E_{y\in B}\chi(x-y)$ and
$\delta=m^{-1}\sum_{x\in A}b_x$ with its sign. The shared choice
of multiplier gives corrected mean
$C_t=M_t^{-1}\sum_{(x,r)\in\mathcal R_t}b_x$ when $M_t>0$.
Each $x$ has $1+\chi(t^2+4x^2)$ lifts by the quadratic formula.
For $|c_x|\le1$,
$$
       \sum_t\left|\sum_{x\in A}c_x\chi(t^2+4x^2)\right|^2\le4pm.
$$
Indeed each $t^2$ has at most two preimages. Combining equal $x^2$
increases the squared coefficient norm by a factor at most two.
The full Paley Gram matrix is $pI-\mathbf1\mathbf1^*$.
Apply this with $c_x=1,b_x$. Outside a fraction $O(1/(m u^2))$
of centers, for any $0<u<1/2$,
$$
              |M_t/m-1|\le u,\qquad |C_t-\delta|\le4u.               \tag{1}
$$
All averages over centers here include zero. Removing it changes
exceptional proportions by at most $1/(p-1)$.

## Only one output can have a large fiber

For $(x,r),(w,s)\in\mathcal R_t$, recombine the outputs
independently. Before taking signs the exact identity becomes
$$
 s(xr-t-y/s)=z-y,\qquad z=xs/r.
$$
Fix $x,w$ and range over all $r,s\ne0$ with $\phi_x(r)=\phi_w(s)$,
so the center is determined. Eliminating $r$ gives
$$
                       (x^2-wz)s^2=z(z-w).                           \tag{2}
$$
For $z\ne w$ the right hand side is nonzero. Therefore $s$ has at
most two choices, and $r=xs/z$. This works even when $x^2=w^2$.
For $z=w$, (2) instead forces $w=\pm x$. In this case every
$r\ne0$ works with $s=wr/x$. For each first lift there are at
most two such exceptional partners.

For every $B$ write $F(z)=\sum_{y\in B}\chi(z-y)$. It follows that
for any set $T$ of lift pairs at these anchors, with $z\ne w$,
$$
                  \sum_{(r,s)\in T} F(xs/r)^2\le2(pn-n^2).            \tag{3}
$$
This is the exact complete second moment with the multiplicity
factor two. Even a new partner set can be chosen for each ordered
pair $x,w$ provided it is fixed across centers. More generally,
replacing $F$ by $\sum_y f_{xw}(y)\chi(z-y)$ with squared coefficient
norm at most $n$ gives the upper bound $2pn$ on the sum of absolute
squares by the same Gram calculation.

## The price of retaining the mean

For $M_t>0$ let $\mu_t$ be any joint probability on
$\mathcal R_t\times\mathcal R_t$, chosen after seeing the center.
The partner $y$ is still uniform on $B$ given the indices.
Allow a correcting weight $a_t(i,j)$ of modulus at most one.
Write
$$
 \begin{aligned}
 S_t&=\sum_{i=(x,r),\,j=(w,s)}\mu_t(i,j)a_t(i,j)
               \mathbb E_{y\in B}\chi(xr-t-y/s),\\
 \kappa_t&=M_t^2\sum_{i,j}\mu_t(i,j)^2 .
 \end{aligned}
$$
Here $\kappa_t=1$ for independent uniform indices and $M_t$ for
one uniform index repeated twice. Cauchy–Schwarz gives
$$
 \frac{|S_t|^2}{\kappa_t}\le\frac1{M_t^2}\sum_{i,j}|F(xs/r)/n|^2 .
$$
On $M_t\ge m/2$, the exceptional partners contribute at most $4/m$.
The remaining terms contribute at most $8/n$ **on average over all
centers**, by (3) summed over $m^2$ ordered pairs of anchors. Thus
$$
   \frac1p\sum_{t:M_t\ge m/2}\frac{|S_t|^2}{\kappa_t}
          \le \frac4m+\frac8n .                                      \tag{4}
$$
The upper bound before summing is independent of the joint law
and correcting weights. Hence for any $L>1$, outside a fraction
$1/L+O(1/m)$ of centers, **simultaneously** for all these choices,
$$
               \kappa_t\ge\frac{|S_t|^2}{L(4/m+8/n)}.
$$
Take $u=m^{-1/4}$ in (1) and $L=\log p$. This proves the claim
for balanced rectangles. For independent indices the typical
power saving follows directly. This conclusion controls weights
on the lifted indices and fixed partner tests. A test depending
freely on the indices, center **and** $y$ could undo the sign.

## These can be genuine locator swaps

Take $H$ the nonzero squares and $z_0$ a nonsquare in a sufficiently
large prime field. A four-site block in $H$ can have any prescribed
product $C\in H$ and any nonzero locator value $v$ at $z_0$, avoiding
any $o(p)$ forbidden sites.

To see this, take two pairs of products $\alpha,\beta\in H$ with
$\alpha\beta=C$ and respective sums $a,b$. Set
$$
 b=\frac{z_0^2+\beta-v/(z_0^2+\alpha-z_0a)}{z_0}.
$$
Write $\alpha=u^2,\beta=(c/u)^2$ for fixed $c^2=C$. It suffices that
$a\pm2u$ and $b\pm2c/u$ are nonzero squares. Indeed the squared
half-sum and squared half-difference of square roots of $a+2u$
and $a-2u$ have sum $a$ and product $u^2$, and similarly for $b$.
The roots within each pair are distinct.

Exclude choices of $u$ for which a zero of a first-pair form
coincides with a zero or pole of a second-pair form, or a
second-pair zero is infinite. This removes $O(1)$ values, since
the possible mixed coincidences impose
$v=(z_0\pm u)^2(z_0\pm c/u)^2$, each a nonconstant Laurent equation.
The two second-pair zeros are distinct by the fractional-linear
formula for $b$. Every nonempty product of the four forms thus
has a simple zero. Expand the four square tests and use the
[Weil character bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14),
clearing rational denominators by squares and excluding the poles.
This gives $p/16+O(\sqrt p)$ choices of $a$. A forbidden site
excludes at most one sum in each pair. A shared site $q$ of the
pairs forces
$$
         v=(z_0-q)^2(z_0-\alpha/q)(z_0-\beta/q),
$$
which removes $O(1)$ further choices. This proves the block claim.

For a chosen lift take disjoint blocks $P_r,Q,R,T$ with product one
and values $1/r,1,xr,y$. Swapping $P_r$ and $Q$ between
$R\cup P_r,T\cup Q$ realizes the value change from $(x,y)$ to
$(xr,y/r)$. The extra shift is applied to the second label.
Blocks can be chosen successively disjoint for families requiring
$o(p)$ of them. These are selected supports, with no assertion
that their distribution is the uniform law of the full list.

## A finite failure of independent recombination

Over $\mathbb F_{43}$ take the square subgroup, $z_0=2$, $t=27$,
$A=\{18,24,33\}$ and $B=\{8,23\}$. Use the following two-site
blocks and $Q=\{4,11\}$.

| $x$ | $r$ | $P_r$ | $R$ |
|---:|---:|---|---|
| 18 | 21 | 6, 36 | 1, 24 |
| 24 | 9 | 10, 13 | 15, 36 |
| 33 | 4 | 14, 40 | 16, 23 |

Use $T_8=\{1,35\}$ and $T_{23}=\{9,23\}$. The row supports have
product 24 and the column supports product 35 before and after
each exchange. All six signs are positive both before the exchange
and with the shared lifts, which here have square multipliers.
Independently recombining the row labels $(34,1,3)$ with the
shifted column labels $(11,24,4,20,29,22)$ gives
$$
 \begin{pmatrix}
 1&1&-1&1&-1&-1\\
 -1&-1&1&1&1&-1\\
 1&-1&-1&-1&1&1
 \end{pmatrix}.
$$
Its mean is zero. Its row Gram matrix is $8I-2\mathbf1\mathbf1^*$,
so the normalized operator norm falls from one to $2/3$.
This refutes exact bias preservation under independent recombination.
The original discrepancy question is still open.
