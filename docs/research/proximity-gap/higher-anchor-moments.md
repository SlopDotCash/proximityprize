# Almost maximal conjugate-anchor products in every order

In the [half-rate sponsor setting](mixed-anchor-moments.md) take
$n=2^{30}$, $D=2^{29}-1$, and $A=549453857$. Use any injective
grid over a sponsor prime $p\ge P_{\rm BLS}$ and any common received
word. At positive finite width pack rows over $K=\mathbf F_p(T)$,
or take $K=\mathbf F_p$ at width one. Start with distinct messages
of degree at most $D$ with at least $A$ joint hits each. Translate
by any $b\in K[X]$ of degree at most $D$ and discard messages for
which $u_f=f-b$ is constant. At most one is lost since $2A>n$.
Write $N$ for the surviving population.

For any integer $m\ge2$ choose any $\alpha$ of **degree exactly $m$**
over $\mathbf F_p$ and set
$$
 v_f=(u_f-\alpha)/(u_f-\alpha^p),\qquad
 S_m=\{\operatorname{div}(v_f)\},\qquad
 \varepsilon_m=1-\frac{|mS_m|}{\binom{N+m-1}{m}}.
$$
These geometric divisors distinguish the factors and count products,
since the functions have value one at infinity. The anchor degree
changes with the order. For this fixed anchor all smaller positive
orders are injective on multisets.

If the original list exceeds $\lfloor p/2^{128}\rfloor$, then
$N\ge N_0=\lfloor P_{\rm BLS}/2^{128}\rfloor$. We obtain
$$
 \frac{|2S_2|}{N^2}>0.49999999999604,\qquad
 \frac{|3S_3|}{N^3}>0.166666666666666666666665,
$$
and $|2S_2|>2^{125}N$, $|3S_3|>2^{251}N$. More generally:

| Order $m$ | Strict upper bound on $\varepsilon_m$ |
|---:|---:|
| 2 | $7.92\cdot10^{-12}$ |
| 3 | $5.34\cdot10^{-24}$ |
| 4 | $2^{-105}$ |
| 5 | $2^{-126}$ |
| 6 | $2^{-142}$ |
| 7 | $2^{-155}$ |
| 8 | $2^{-167}$ |
| 9 | $2^{-179}$ |
| 10 | $2^{-190}$ |
| 11 | $2^{-202}$ |
| 12 | $2^{-215}$ |
| Every $m\ge13$ | $2^{-252}$ |

These necessary conditions strengthen the [quadratic](mixed-anchor-moments.md)
and [cubic](anchor-triples.md) estimates. An opposing upper bound on
product labels is still needed to rule out a list.

## Comparing two representations

Use $C(Y)$ for the minimal polynomial of $\alpha$, irreducible over
$K(X)$ by pure transcendence. For a multiset $i$ put
$E_i=\prod_{f\in i}(Y-u_f)$. Equality of product labels implies
$E_i(X,\alpha)/E_j(X,\alpha)$ is fixed by Frobenius on the finite
constants fixing $K(X)$, hence belongs to $K(X)$. For orders below
$m$ this gives proportional polynomials, equal by monicity. At order
$m$ it gives proportional nonzero remainders $E_i-C$. Clearing
denominators and removing the coefficient gcd gives, for each label,
a common primitive $P$ of $Y$-degree below $m$ with
$$
 E_i=C+H_i P,\qquad H_i\in K[X]\setminus\{0\},\quad h_i=\deg H_i.
$$
Primitivity makes $H_i$ polynomial. Different representations have
different multipliers by unique factorization.

At a grid site $x$ with translated received value $y$, any hit forces
$P(x,y)\ne0$ because $C(y)\ne0$. If both representations have hits
there, their multipliers agree and their value multisets coincide.
Let $e_x$ count the common number of actual hits with repetitions.
Holding $y$ fixed, both $E_i(X,y)$ and $E_j(X,y)$ vanish to order
at least $e_x$. Thus for distinct representations
$$
 W_{ij}=\sum_{\text{both occupied }x} e_x
 \le\deg(H_i-H_j)\le h=\max(h_i,h_j).
$$

Select exactly $A$ hits per message once and for all. Let $s_i$ be
their union size for tuple $i$ and $t_{fg}$ the selected intersection
size for a pair. At most $m(n-s_i)$ selected hits of $j$ lie outside
this union. Therefore $h\ge m(A-n+s_i)$, and likewise with $i,j$
exchanged. In particular $h\ge m(2A-n)>0$. Since
$s_i\ge2A-t_{fg}$, **every pair in either tuple** satisfies
$$
 t_{fg}\ge C_0-h/m,\qquad C_0=3A-n,\qquad B=C_0-D=37748836.       \tag{1}
$$

Any representation with positive multiplier degree has distinct
members. At a geometric root of $H_i$ its values must be the $m$
distinct roots of $C$. Thus the larger-degree tuple has distinct
members, giving $t_{fg}\le D$ and $h\ge mB$. Keep one representation
of minimum degree per label. Every discarded representation has
distinct members and satisfies (1) with its own $h_i=h$. In particular
there are no discards if $m>N$.

## Pointwise injectivity when both degrees are at most D

Call a label regular if $[Y^{m-1}]P\ne0$. Every representation then
has $h_i\le D$. Three distinct representations with $h_i\le D$ are
impossible for $m\ge3$. At a site with $k$ of those three occupied,
their total pair contact is $e_x\binom k2\ge ke_x-m$, taking $e_x=0$
when unoccupied. Summing gives $3D\ge m(3A-n)>3D$.

In fact **two** distinct representations with $h\le D$ are impossible
for $m\ge13$. For $m\ge15$ this follows from $mB>D$. We first rule
out repetitions on either side for $6\le m\le14$.

Suppose $j$ has a repetition. Then $H_j$ is constant, $h_i=h>0$.
Put $T=C_0-h/m$. Two distinct members of either tuple cannot both
have translated degree below $T$, by (1) and the root bound on their
difference. Since $\deg_X E_l=\sum_{f\in l}\deg u_f>0$ for each
tuple $l$, the multiplier identity gives
$$
 \sum_{g\in j}\deg u_g=\sum_{f\in i}\deg u_f-h\le mD-h=mT-mB .
$$
Hence $j$ has exactly one distinct low polynomial $u$ of degree
$d<T$, with some multiplicity $s$ satisfying $s(T-d)\ge mB$.

Put $q=H_i/H_j$. Substitute $Y=u+Z$ into
$E_i=q E_j+(1-q)C$. The constant term gives
$\prod_{f\in i}(u-u_f)=(1-q)C(u)\ne0$. All but at most one factor
have degree at least $T$, so $(m-1)T\le h+md$. If $s=1$ this implies
$m^2 B\le m(T-d)\le h+T\le2D$, impossible for $m\ge6$.

For $s\ge2$ divide the linear coefficient by the constant term:
$$
 \sum_{f\in i}(u-u_f)^{-1}=C'(u)/C(u).
$$
The right side has order $d$ at infinity since $p>m$ and $d>0$.
All but at most one summand have order at least $T>d$. Thus the
exceptional difference has degree exactly $d$, and its corresponding
$u_f$ has degree at most $d$. Every other $u_f$ has degree equal to
that of $u-u_f$. Consequently
$$
 \sum_{g\in j}\deg u_g
 \le \sum_{f\in i}\deg(u-u_f)-h=md .
$$
This forces every member of $j$ to equal $u$, so $s=m$. Now the
quadratic coefficient divided by the constant term gives a sum of
products of two distinct reciprocal factors. Each has order at least
$d+T>2d$ at infinity, whereas $C^{[2]}(u)/C(u)$ has order exactly
$2d$ since $\binom m2\ne0$ in $K$. This contradiction excludes
repetitions.

For $m=13,14$ score $k$ selected hits in one tuple by
$g(k)=k-c\binom k2$. For the choices below $g$ is nondecreasing.
At a common occupied site the combined score is at most $2g(e_x)$,
otherwise at most $g(m)$. Set
$\beta=\max_{1\le e\le m}(2g(e)-g(m))/e$. Summing and using
$t_{fg}\le D$ for every within-tuple pair gives
$$
 2mA-cm(m-1)D\le n g(m)+\beta D.
$$
Both rows violate this necessary inequality, proving injectivity
for every regular label from order 13 on, independently of $N$.

| $m$ | $c$ | $\beta$ | Left minus right |
|---:|---:|---:|---:|
| 13 | $13/168$ | $17/28$ | $4796973/4$ |
| 14 | $1/13$ | $79/130$ | $3389119651/130$ |

## A recursive mixed moment

Use coordinates $(z,\ell)$ consisting of a finite geometric root
and a positive multiplicity level, retaining just the finite union
of coordinates attained by the list. Message $f$ has color $r$ there
if $\operatorname{ord}_z(u_f-\alpha_r)\ge\ell$, with $\alpha_r$ the
$m$ conjugates. It has at most one color. Let $L_j$ count coordinates
at which all $j$ messages have pairwise distinct colors, and $I_{fg}$
count same-color coincidences. Then
$$
 L_1=m\deg u_f\le mD,\qquad L_m=h_i,\qquad
 t_{fg}+I_{fg}\le D\quad(f\ne g).
$$
Indeed all coefficients of $E_i-C$ vanish modulo $(X-z)^\ell$
exactly when $H_i$ does by primitivity. At level one this requires a
bijection to the conjugates. Evaluating at each conjugate then tests
its unique matching factor to level $\ell$, and the converse follows
by multiplying the factors. The last bound uses disjoint roots of
$f-g$, since no grid value is a conjugate.

Draw $j$ messages independently and uniformly with replacement.
Let $\mathcal G_j$ require every pair to have $t_{fg}\ge T>0$.
Fix an integer $b'>0$, put
$R_j=\mathbb E[\mathbf1_{\mathcal G_j}L_j^{b'}]$, and choose
integers $a_j\ge0$. With $a=a_j$ and $0^0=1$, put
$$
 M_{a,b'}=D^{a+b'}\frac{a^a(b')^{b'}}{(a+b')^{a+b'}},\qquad
 K_j=(m-j+1)^{b'}\left(M_{a,b'}+\frac{A^a}N R_{j-1}\right).
$$
Then $R_1\le(mD)^{b'}$ and $R_j\le K_j/T^a$ for $2\le j\le m$.

To see this, fix $j-2$ messages and give zero contribution if they
fail their pair constraints. Let $\eta_f$ indicate eligibility against
every fixed message, $u_f^{\rm grid}$ be the selected hit indicator
vector, and $w_f$ the coordinate-color indicator restricted to
coordinates on which the fixed messages have distinct colors, deleting
those colors. The adjacency matrix $J$ on each remaining color block
is that of a complete graph on $m-j+2$ vertices without loops.
Its direct sum has operator norm at most $m-j+1$. For the last two
draws $F,G$ we have $L_j=\langle w_F,Jw_G\rangle$. Form the real tensor
$$
 M=\mathbb E_F[\eta_F (u_F^{\rm grid})^{\otimes a}
                         \otimes w_F^{\otimes b'}].
$$
Conditional independence gives
$$
 \mathbb E[\eta_F\eta_G t_{FG}^a L_j^{b'}]
 =\langle M,(\mathrm{Id}\otimes J^{\otimes b'})M\rangle
 \le (m-j+1)^{b'}\|M\|^2 .
$$
Off the diagonal the squared norm uses at most
$t_{FG}^a I_{FG}^{b'}\le M_{a,b'}$ by maximizing under the sum
bound. On the diagonal $t_{FF}=A$ and $\|w_F\|^2$ equals $L_{j-1}$
for $F$ and the fixed messages. The eligibility tests are precisely
$\mathcal G_{j-1}$ there. Averaging the fixed draws therefore bounds
the left side by $K_j$, before imposing $t_{FG}\ge T$. Imposing that
last constraint costs the division by $T^a$. At $j=m$ only two colors
remain, giving norm one.

## Charging the discarded tuples

For $h_i\in[H_0,H_1]$ put $T=C_0-H_1/m$, $U=C_0-H_0/m$.
For any $j$ positions of a discard, $L_j\ge h_i$ and every pair
satisfies (1). In the ranges used below $H_0,T>0$. The last mixed
moment before the final division must contribute at least
$$
 \min_{H_0\le x\le H_1}(C_0-x/m)^{a_j}x^{b'}
 =\min(U^{a_j}H_0^{b'},T^{a_j}H_1^{b'})
$$
on each such subtuple, by log concavity. Thus the probability that
the first $j$ positions can occur in such a discard is at most $K_j$
divided by this minimum.

For $1\le r<m$, if $h_i>rD$, the first $r$ nonleading coefficients
of $E_i$ equal those of $C$, by their degree bounds and divisibility
by $H_i$. Once $m-r$ positions are given, triangular multiplication
determines the missing monic degree-$r$ factor by these coefficients.
Hence the conditional probability of completion is at most $r!/N^r$.

* For $mB\le h_i\le D$ use $j=m$ up to order 12. Higher orders
  have no such discards by pointwise injectivity.
* For $D<h_i\le2D$ start at $\max(D,mB)$, use $j=m-1$ and multiply
  by $1/N$ for completion. At $m=2$ use just $1/N$.
* For $h_i>2D$ use $2/N^2$ directly. At $m=2$ this case is empty.
  From order 29 on, $mB>2D$ so this bound alone suffices.

Every discarded multiset has exactly $m!$ orderings. Its population
fraction among all multisets is therefore at most the probability
of a discard among ordered independent draws, since
$m!\binom{N+m-1}{m}\ge N^m$.

The [verifier](../../../scripts/probes/higher_anchor_moments.py)
uses equal bins in the first two ranges. It chooses moment exponents
by a logarithmic search, then bounds each bin independently by integer
arithmetic rounded upward in units of $2^{-480}$ after normalizing
$R_j$ by $D^{b'}$. All population denominators use $N_0$. No
optimality of the search is needed.

    python3 -B scripts/probes/higher_anchor_moments.py
