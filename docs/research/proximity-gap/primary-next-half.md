# A half-rate reduction at 723,050,000 agreements

On any injective grid of length $n=2^{30}$ over a prime field of
size $p\ge P_{\rm BLS}$, take any positive interleaving width, one
centre, $k=2^{29}$, $D=k-1$ and $A=723050000$. If more than
$\lfloor p/2^{128}\rfloor$ words have at least $A$ hits, a single
irreducible fourth-order factor carries at least
$$
 152824376255419120230302342673215566937
$$
distinct regular trajectories after the cuts below. Here are the
32 possible triples left by this written reduction. For **every**
choice $I$ of $A$ hits of any such trajectory, the excess
$E_I=\sum_{a\in I}g_a-\Delta$ lies between the indicated lower
bound and $\gamma=A-D+4=186179093$. The gap is $\gamma-E_I$.

| Last degree $q$ | Weight $w$ | Total degree $d$ | Excess at least | Gap at most |
|---:|---:|---:|---:|---:|
| 1 | 8 | 17–20 | 172773037 | 13406056 |
| 1 | 9 | 11–16 | 171088960 | 15090133 |
| 1 | 10 | 8–10 | 179993748 | 6185345 |
| 2 | 8 | 12–20 | 160167363 | 26011730 |
| 2 | 9 | 7–16 | 171858290 | 14320803 |

It suffices to cover each alternative by proper sections with
aggregate degree and weight at most $(6897440,3748800)$ and at most
$n^2$ exceptions. This calculation leaves that terminal step separate.
It uses no optional upper grade restrictions.

## Primary support and population

Use [the primary and W reduction](primary-w-half.md) with its scalar
packing, primitive factors over $F(X)$, free order $g_a$, discounted
degree $\Delta$ and grade $\mu=3t+2x$ for total jet degree $t$ and
positive-slot degree $x$. We give the parameter changes and recheck
the inequalities here. In order of contact, weight, total degree,
last degree and grade the two supports are
$$
 (2560,1895,3427,345,12057),\qquad
 (240000,176511,322023,33030,1131402).
$$
At multiplicity $\ell=40$ the primary has counts
$$
 \begin{aligned}
 (Z,P,U,R)&=(58418264879739,121274858134359064,\\
           &\qquad 87086329008051764,39736624634506609),\\
 C_*&=DP-U+nR=107775819295561241770450356,\\
 L&=2560A-39\gamma+\lfloor39\gamma/6\rfloor=1844957179477 .
 \end{aligned}
$$
The support is closed under divisors and
$3427D<1+\lfloor C_* /(Z-1)\rfloor<L$. The
[Hermite rank](hermite-trajectory-rank.md) is at least
$Z-\lfloor C_* /L\rfloor=1830886343$. Use all primary equations of
discounted degree below $L$ with multiplicity 40 along the list.
For their common fourth-order factors of minimum exponent at least
40 take the squarefree product $G_0$. The
[rank modulo a fortieth power](hermite-layers.md#the-resulting-estimate)
would be zero for this product. The tests at shifts $(d,w,q)$
$(69,4,1)$ and $(8,32,1)$ have last layers 49 and 59 and give
lower bounds 456163058 and 511366607 respectively. Thus $G_0$ has
degree at most 68, weight $w_0\le31$ and last degree at most seven.

Use the [first contact cut](primary-w-half.md#multiplicity-forty-and-the-first-contact-cut)
with the new primary and free cutoff $2560A$. For the shifts
$(1,4,1),(3,12,2),(4,12,1),(34,4,1)$ the ceilings of the surplus
divided by the sum of positive shifted counts are respectively
$64004641,190438227,191635158,190258691$. The first exceeds four,
so [saturated contact](saturated-contact.md) supplies four independent
tail differentials on each remaining trajectory. The others exceed
$\gamma$. The simultaneous critical product therefore has degree
at most 33, weight at most eleven and last degree at most two,
using $4q\le w\le3d+q$. Each remaining trajectory solves exactly
one factor regularly outside its maximizing cofactor.

In the [outside and contact counts](primary-w-half.md#population-through-the-w-cut)
replace the primary caps by $X_0=3427$, $y=1895-40w_0$, and use
$V=171$, $T=\lfloor2y/40\rfloor$, $\beta=kn/A$,
$K_2=1+2\beta+4\beta^2$, $L_3=k+80$, $Q_3=8L_3^3/3$.
For $w_0=0,4,\ldots,31$ we have $4\ell\le y\le X_0$,
$V\ge T+1$, $80X_0 K_2\le Q_3$ and
$(2X_0+4VX_0)\beta^2<k^3$. The multiplicity requirement
$\ell^3\le54(\ell-3)^2$ is unchanged. The first contact section
fits $(3495,1895+w_0)$. The maximum ceiling after 112198 endpoint
checks is $636774476527743240955533067212759981$ at zero.

Repeat the maximizing cofactor cut separately on W. With common
filtration $(33,12)$ its additional ceiling is
$\lceil\phi(33,11;322023,176511)Q_3\rceil
=634036890011792957564278786473197568$. Thus
$$
 C_{\rm out}=1270811366539536198519811853685957549 .
$$
All levels fit below $k-2600$ and $80C_{\rm out}<B2^{128}\le p$
at the minimum budget $B=\lfloor P_{\rm BLS}/2^{128}\rfloor$.
The stated remaining population is $B+1-C_{\rm out}$.

## Product and proper sections

The W surplus is $251516640098323222004762956984348394$. Apply
[the W shifted counts](primary-w-half.md#which-factors-can-remain)
with grade shift $\max(3d,5\lceil w/4\rceil,5\lceil(w-q)/3\rceil)$
and slope $d+1/3$, valid for simultaneous spacing $\gamma$ since
$3\gamma>D$. At each **first excluded degree** below the ratio
exceeds $\gamma$, and it only increases with degree.

| $q$ | $w=4$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 31 | 30 | 27 | 25 | 21 | 17 | 11 | 4 |
| 2 | — | — | — | — | 21 | 17 | 11 | 3 |

Weight eleven is impossible by $w\le3d+q$. For a split product both
factors are last-linear of weights at most six. Summing the
[isolated graph charges](isolated-low.md#surviving-factors) over
each compatible partition gives at most
$18264045647215522963095356223678327069$ including $C_{\rm out}$.
For an individual last-linear factor use the graph charges through
weight six and [paired base points](sixteen-base.md) with upper
degree and weight $(30,7),(16,8),(10,9),(7,10)$. For a weight-nine
quadratic use the isolated graph through degree six. The largest
ceiling in these alternatives including $C_{\rm out}$ is
$148794354107775157437565247255553512301<B$.

For a remaining irreducible factor, the
[regular section charge](primary-w-half.md#regular-proper-sections)
with $d'\ge\max(d,w+1)$ gives these total ceilings
$C_{\rm out}+\lceil\phi(d',w;6897440,3748800)Q_3\rceil+n^2$.
All are below $B$, and the section levels fit below $k-2600$.

| $(d',w)$ | Total ceiling |
|---|---:|
| $(20,8)$ | 4625093898788186234499609893991687085 |
| $(16,9)$ | 4945361542534192217141688588391577859 |
| $(11,10)$ | 4579372507939482964640785872204771814 |

## Individual spacing

For a quadratic factor $H$ some remaining word must be off
$H_{Y_4Y_4}=0$, since otherwise that proper section alone suffices.
The [mixed partial estimate](active-products.md#mixed-partials-and-the-active-product)
on the witness gives
$\Delta(H)\ge10(D-4)+4E_I\ge10(D-4)+4\tau_H$
for W spacing $\tau_H$. This argument consumes no section in the
branch with a witness. Thus any rational lower bound $a$ on $\tau_H$
permits a slope $s$ with $sD\le10(D-4)+w+5a$.

At weights eight, nine and ten the initial quadratic W ratios with
$d=\lceil(w-2)/3\rceil$ have ceilings $137091628,154626024,170452315$.
For weight ten the slope 11 test gives ceiling $185992213$, below
$\gamma$. The resulting **unrounded** ratio permits slope $34/3$.
This gives ceiling $186770211>\gamma$, excluding the whole row.

For weight eight write $M=\deg_{Y_0}[Y_4^2]H$. If $M\le9$ the
[frequency estimate](filtered-incidence.md#high-contact-on-the-quadratic-product)
applies since free order at least ten kills the whole coefficient
on that fibre. With $\delta=A-D$ the discounted bound is
$$
 2\delta-n/2+\lfloor\sqrt{n^2-4n\delta+4}/2\rfloor+8
 =132677619 .
$$
Indeed the coefficient has height at most $\Delta-2D+8$ and
$n^2-9\ge n\delta$. At most $n^2$ words can exceed the bound,
including roots of the coefficient. The initial W ratio forces
every remaining word above it. Hence $M\ge10$, $d\ge12$ and
$\mu\ge40$.

Finally use the minimum degree in each opening row, adding grade
lower bound 40 for the weight-eight quadratic. The initial W ratio
$a>D/4$ permits slope $d+1/4$ by $\Delta+w\ge dD$. For quadratics
also test $11,34/3,23/2,35/3$ in order whenever allowed by the
current rational lower bound. Round up only at the end to give
the integral lower bounds on $E_I$ in the opening table. These
hold for all choices of hits by the
[cofactor argument](critical-product.md#one-cofactor-for-all-choices-of-hits).

Run the [verifier](../../../scripts/probes/fourth_order_lists/primary_next_half.py)
with assertions enabled. It exposes the terminal triples in $(q,w,d)$
order and the excess bounds keyed by $(q,w)$.

    python3 -B scripts/probes/fourth_order_lists/primary_next_half.py
