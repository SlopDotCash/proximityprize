# A half-rate reduction at 723,000,000 agreements

Use any injective grid of size $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, $k=2^{29}$, $D=k-1$, any positive interleaving
width and one centre. Put $A=723000000$ and $\gamma=A-D+4=186129093$.
If more than $\lfloor p/2^{128}\rfloor$ words have at least $A$ hits,
**one irreducible fourth-order factor** carries at least
$$
 152129538502644376565462292890637954974
$$
distinct regular trajectories after the cuts below. There are 31
possible triples left by this written reduction. For every choice
$I$ of $A$ hits on each remaining trajectory, excess
$E_I=\sum_{a\in I}g_a-\Delta$ lies between the displayed lower
bound and $\gamma$.

| Last degree $q$ | Weight $w$ | Total degree $d$ | Excess at least | Gap $\gamma-E_I$ at most |
|---:|---:|---:|---:|---:|
| 1 | 8 | 17–21 | 169415095 | 16713998 |
| 1 | 9 | 11–17 | 167714474 | 18414619 |
| 1 | 10 | 8–11 | 176841000 | 9288093 |
| 2 | 8 | 12–20 | 160067680 | 26061413 |
| 2 | 9 | 11–16 | 171726172 | 14402921 |

It suffices to cover each alternative by proper sections of aggregate
degree and weight at most $(100000000,60000000)$ with at most $n^2$
exceptions. Those terminal comparisons are separate. No upper grade
restrictions are needed here.

## Multiplicity 39

Keep the [primary construction](primary-next-half.md#primary-support-and-population)
with the same scalar packing, field $F(X)$, primitive representatives,
free orders $g_a$ and discounted degree $\Delta$ giving $X,Y_i$
weights $1,D-i$ respectively. Use caps on derivative weight, total
jet degree, last degree and grade $\mu=3t+2x$, with $t$ total jet
degree and $x$ positive-slot degree. Take primary order and caps
$(2560,1895,3427,345,12057)$. The counts $Z,P,U,R$ are unchanged.
For $\ell=39$ set
$$
 \begin{aligned}
 L&=2560A-38\gamma+\lfloor38\gamma/6\rfloor=1844985912055,\\
 C_*&=DP-U+nR=107775819295561241770450356 .
 \end{aligned}
$$
Now $3427D<1+\lfloor C_* /(Z-1)\rfloor<L$. The
[Hermite trajectory rank](hermite-trajectory-rank.md) gives at least
$Z-\lfloor C_* /L\rfloor=2740624859$ independent equations below
cutoff $L$ with multiplicity 39 on the listed trajectories. For the
whole family with that cutoff and multiplicity take the squarefree
product $G_0$ of common fourth-order factors of minimum exponent at
least 39. The [rank modulo the 39th power](hermite-layers.md#the-resulting-estimate)
would vanish for $G_0$. At shifts $(d,w,q)=(69,4,1),(8,32,1)$
the last layers are 49 and 59 with positive ranks at least
663712668 and 875776765 respectively. Thus $d(G_0)\le68$,
$w_0=w(G_0)\le31$ and $q(G_0)\le7$.

Apply the [first contact cut](primary-w-half.md#multiplicity-forty-and-the-first-contact-cut)
with the primary caps and free cutoff $2560A$. At shifts
$(1,4,1),(3,12,2),(4,12,1),(34,4,1)$ the ceilings of surplus
divided by shifted mass are respectively
$62663493,186447801,187619651,186272026$. The first exceeds four
and gives four independent Taylor tail differentials by
[saturated contact](saturated-contact.md). The other three exceed
$\gamma$, giving product caps $d\le33,w\le11,q\le2$ by
$4q\le w\le3d+q$. Each remaining word solves a unique factor
regularly outside its maximizing cofactor.

Use the [outside count](eliminant-population.md#outside-the-common-product)
and first contact charge of the primary construction with
$X_0=3427$, $y=1895-39w_0$, $V=\lfloor2X_0/39\rfloor=175$,
$T=\lfloor2y/39\rfloor$, $\beta=kn/A$, $K_2=1+2\beta+4\beta^2$,
$L_3=k+80$, $Q_3=8L_3^3/3$. For $w_0=0,4,\ldots,31$ we have
$4\ell\le y\le X_0$, $V\ge T+1$, $\ell^3\le54(\ell-3)^2$,
$2\ell X_0 K_2\le Q_3$ and $(2X_0+4VX_0)\beta^2<k^3$.
The first section fits $(3495,1895+w_0)$. For each possible
residual multiplicity $r<39$ the squared section uses exponent
$\min(r,39-r)$ and length divisor $2(39-r)$ on the generic locus.
The maximum ceiling after 114748 endpoint tests is
$694916143862353171136849240479230056$ at zero.

## Four tests with one cofactor charge

At order $m=480000$ take the common source with caps
$(353662,646316,66060,2269006)$ and cutoff $mA$. Use the
[maximizing cofactor](active-products.md#one-definition-and-three-tests)
of that source once per factor. All four rows below are contained
in it. Thus each row tests the **same** individual spacing $\tau_H$
or the simultaneous spacing $\gamma$ for a product of critical
factors. Their surpluses $S=mAZ-DP+U-nR$ are as follows.

| Row | Weight | Degree | Last degree | Grade | $S$ |
|---|---:|---:|---:|---:|---:|
| L | 353662 | 645846 | 66060 | 2264404 | 15936774225246631744595026345433569218 |
| T | 350162 | 645846 | 66060 | 2265404 | 15268464730640080994419128650888477757 |
| Q | 349056 | 645816 | 52878 | 2265006 | 14520639431881534292085754355715296706 |
| X | 349056 | 646316 | 56878 | 2269006 | 14829870502519734954601651624400525978 |

With filtration $(33,12)$ the additional cofactor charge is
$\lceil\phi(33,11;646316,353662)Q_3\rceil
=1270732975451926692223012395784339456$. Thus the total ceiling
is $C_{\rm out}=1965649119314279863359861636263569512$. The levels
fit below $k-2600$, and $78C_{\rm out}<B2^{128}\le p$ for minimum
budget $B=\lfloor P_{\rm BLS}/2^{128}\rfloor$. An overflow leaves
at least $B+1-C_{\rm out}$ words, the population stated above.

Use the [height refinement](primary-w-half.md#which-factors-can-remain)
with grade shift $\max(3d,5\lceil w/4\rceil,5\lceil(w-q)/3\rceil)$
and slope $d+1/3$, valid since $3\gamma>D$. For $q=1$ use L except
for weight ten where we use T. For $q=2$ use X except for weight
eight where we use Q. At one degree above each **upper bound** below,
$S/\sum_{i\ge1}Z_i>\gamma$ for the corresponding shifted counts.
The ratio is nondecreasing in degree.

| $q$ | $w=4$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 31 | 29 | 27 | 24 | 21 | 17 | 11 | 4 |
| 2 | — | — | — | — | 20 | 16 | 11 | 4 |

A split product consists of two last-linear factors of weights at
most seven. Summing [isolated graph charges](isolated-low.md#surviving-factors)
over each compatible partition gives at most
$21482339748443051082467859955478367288$ including $C_{\rm out}$.
For an individual last-linear factor use the graph bound through
weight six and at weight eleven through degree four. Use
[paired base points](sixteen-base.md) with upper degree and weight
$(30,7),(16,8),(10,9),(7,10)$. Including $C_{\rm out}$ the largest
of these isolated or split ceilings is
$145359582759600281199703239634715861435<B$.

For a remaining irreducible factor the
[regular differential cut](primary-w-half.md#regular-proper-sections)
with $d'\ge\max(d,w+1)$ gives these ceilings
$C_{\rm out}+\lceil\phi(d',w;100000000,60000000)Q_3\rceil+n^2$.
All are below $B$, with section levels below $k-2600$.

| $(d',w)$ | Total ceiling |
|---|---:|
| $(21,8)$ | 57366585493574375819779560474630416488 |
| $(17,9)$ | 62985804167216346336665733242203749822 |
| $(11,10)$ | 52540852352606589683758380281634860933 |
| $(12,11)$ | 74013791613743363929012563953670416488 |

## A frequency test for every quadratic weight

Let $q=2$, $S_2=[Y_4^2]H$, $v=w-8$, and let $\sigma$ be the
maximum of $b-j-2l$ on terms $Y_0^bY_1^iY_2^jY_3^l$ of $S_2$.
By [the leading coefficient inequality](leading-misses.md#a-weight-layer-of-the-last-coefficient),
if $\sigma+v<10$ then $S_2$ vanishes as a polynomial on every fibre
in $J=\{a:g_a\ge10\}$. For words outside $S_2(j_4f)=0$ the
[backward chart estimate](leading-misses.md#one-proper-section-per-factor)
gives hit order at least $g_a-\min(2,\lfloor g_a/5\rfloor)$ on the
evaluated coefficient. At misses in $J$ the order is at least one.
The evaluated degree is at most $\Delta-2D+8$, so
$$
 E_I\le -2D+8+A+|I\cap J|-|J\setminus I|.
$$
Use the [frequency argument](filtered-incidence.md#high-contact-on-the-quadratic-product)
on any $n^2$ distinct words outside that section, taking one marking
per word. For their frequencies $p_a$, distinct pairs intersect on
at most $D$ sites, giving $\sum p_a^2\le D+(A-D)/n^2\le D+1/n$.
Cauchy on $p_a-1/2$ bounds $\sum_{a\in J}(2p_a-1)$ by
$A-n/2+\sqrt{n^2/4-n(A-D)+1}$. Thus at least one integral excess is
at most
$$
 2(A-D)-n/2+\lfloor\sqrt{n^2-4n(A-D)+4}/2\rfloor+8=132667930.
$$

For weights eight through eleven the X ratios at degree
$\lceil(w-2)/3\rceil$ have ceilings
$138077900,153908946,168340960,183333865$.
These force every excess strictly above that limit. If
$\sigma+v<10$, one proper section $S_2$ and at most $n^2$ exceptions
therefore suffice, contradicting overflow. This works even when
$S_2$ involves derivatives, since it omits $Y_4$ and the charge
covers its entire zero set on the factor.

Consequently $\sigma\ge18-w$. Some term of $S_2$ has $b\ge18-w$,
so the term in $H$ including $Y_4^2$ forces
$$
 d\ge20-w,\qquad \mu\ge3(20-w)+4 .
$$
This excludes weight eleven immediately. Also at least one word
is off $S_2=0$ by the section budget. Applying the
[mixed partial estimate](active-products.md#mixed-partials-and-the-active-product)
there gives $\Delta\ge10(D-4)+4\tau_H$. Neither alternative
spends any section allowance on a surviving row.

At weight ten use X with $d\ge10$, $\mu\ge34$. The ratio without
a height cut has ceiling $182719871$. A rational lower bound $a$
on $\tau_H$ permits slope $s$ when
$sD\le10(D-4)+w+5a$. Using the unrounded ratios successively
permits $23/2$ and $117/10$, giving ceilings $185763756$ and
$186193868>\gamma$. This excludes the whole weight-ten quadratic row.

For the opening excess bounds use each minimum degree, with T for
last-linear weight ten, L for the other last-linear cases and X
for both quadratics. Use the quadratic grade lower bounds just
proved. The initial rational ratio $a>D/4$ permits slope $d+1/4$
via $\Delta+w\ge dD$. Also try $23/2,117/10$ in order for
quadratics whenever permitted by the current ratio. Retain the
largest lower bound and round up only for the integral excess.
The [cofactor argument](critical-product.md#one-cofactor-for-all-choices-of-hits)
makes these bounds valid for every marking.

The [exact verifier](../../../scripts/probes/fourth_order_lists/primary_below_half.py)
exposes the terminal triples in $(q,w,d)$ order. Run with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/primary_below_half.py
