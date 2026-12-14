# Primary reduction at 722,800,000 half-rate agreements

On any injective grid of size $n=2^{30}$ over a prime field of size
$p\ge P_{\rm BLS}$, take $k=2^{29}$, $D=k-1$, one centre and any
positive interleaving width. Put $A=722800000$,
$\gamma=A-D+4=185929093$. If more than $\lfloor p/2^{128}\rfloor$
words have at least $A$ agreements, **one irreducible fourth-order
factor** carries at least
$$
 151193809559160462672404024305490001058
$$
distinct regular trajectories after the cuts below. The table lists
the 61 triples left by this written reduction. Excess is
$E_I=\sum_{a\in I}g_a-\Delta$ for any choice of $A$ hits on such
a trajectory. Its upper bound is $\gamma$.

| Last degree $q$ | Weight $w$ | Total degree $d$ | Excess at least |
|---:|---:|---:|---:|
| 1 | 8 | 17–25 | 155812347 |
| 1 | 9 | 11–22 | 154269990 |
| 1 | 10 | 8–18 | 162282192 |
| 1 | 11 | 7–12 | 174874021 |
| 2 | 9 | 11–22 | 157550187 |
| 2 | 10 | 10–17 | 170776147 |
| 2 | 11 | 9–11 | 184621302 |

It suffices to cover each alternative by proper sections of aggregate
degree and weight at most $(100000000,60000000)$ with at most $n^2$
exceptions. The remaining terminal estimates are separate.

## Primary interpolation

Use the [723 million construction](primary-below-half.md) with
the same scalar packing over $F$, primitive representatives over
$F(X)$, free contact orders $g_a$, and discounted degree $\Delta$
giving $X,Y_i$ weights $1,D-i$ respectively. For a jet monomial
write $t$ for total degree, $x$ for positive-slot degree, and
$\mu=3t+2x$ for grade. Retain the primary order, weight, degree,
last degree and grade caps $(2560,1895,3427,345,12057)$ but use
multiplicity $\ell=35$. The same counts give
$$
 \begin{aligned}
 Z&=58418264879739,\qquad C_*=DP-U+nR=107775819295561241770450356,\\
 L&=2560A-34\gamma+\lfloor34\gamma/6\rfloor=1845100009031 .
 \end{aligned}
$$
Here $3427D<1+\lfloor C_* /(Z-1)\rfloor<L$. Thus the
[Hermite trajectory rank](hermite-trajectory-rank.md) is at least
$Z-\lfloor C_*/L\rfloor=6352913969$. Take the family of all equations
on the support below this cutoff with multiplicity 35 on the list.
Its squarefree product $G_0$ of common fourth-order factors of minimum
exponent at least 35 has degree at most 75, weight $w_0\le35$ and
last degree at most eight. Indeed the [rank modulo a 35th power](hermite-layers.md#the-resulting-estimate)
would vanish for $G_0$. At shifts $(76,4,1)$ and $(9,36,1)$ the
last layers are 45 and 52 and the rank lower bounds are 2406392385
and 2767940418 respectively.

Use the [first contact cut](primary-w-half.md#multiplicity-forty-and-the-first-contact-cut)
with free cutoff $2560A$. The primary surplus divided by shifted
mass gives the following ratios rounded up.

| Shift $(d,w,q)$ | Ceiling |
|---|---:|
| $(1,4,1)$ | 57298902 |
| $(4,13,2)$ | 186262334 |
| $(5,13,1)$ | 187383015 |
| $(38,4,1)$ | 187096623 |

The first exceeds four and [saturated contact](saturated-contact.md)
supplies four independent Taylor tail differentials. In particular
$p>\max(k+3,\Delta+4)$ since every surviving factor divides a
primary equation below $2560A$. Each remaining word solves exactly
one factor regularly outside its maximizing cofactor. The other
three ratios exceed $\gamma$. By $4q\le w\le3d+q$ and $w\le4d$,
the simultaneous critical product has $d\le37,w\le12,q\le3$
**or** $(d,w,q)=(4,13,1)$. We keep this latter possibility until
the next cofactor cut.

## Population and cofactor supports

Use the [outside count](eliminant-population.md#outside-the-common-product)
and first contact charge with $X_0=3427$, $y=1895-35w_0$,
$V=\lfloor2X_0/35\rfloor=195$, $T=\lfloor2y/35\rfloor$,
$\beta=kn/A$, $K_2=1+2\beta+4\beta^2$, $L_3=k+80$,
$Q_3=8L_3^3/3$. For $w_0=0,4,\ldots,35$ we have
$4\ell\le y\le X_0$, $V\ge T+1$, $\ell^3\le54(\ell-3)^2$,
$2\ell X_0K_2\le Q_3$ and $(2X_0+4VX_0)\beta^2<k^3$.
The first section fits $(3502,1895+w_0)$. For multiplicities
$r<35$ use exponent $\min(r,35-r)$ in the squared section and
length divisor $2(35-r)$ on the generic locus. The maximum ceiling
after 131150 endpoint checks is
$1079274530150445313918785591426669412$ at zero.

At order $m=480000$ use a single source with caps
$(353662,646316,66060,2269006)$ and cutoff $mA$. Take one
[maximizing cofactor](active-products.md#one-definition-and-three-tests)
per remaining factor. The two contained supports test that same
spacing since every free equation on either support belongs to
the source. Here $S=mAZ-DP+U-nR$.

| Row | Weight | Degree | Last degree | Grade | $S$ |
|---|---:|---:|---:|---:|---:|
| L | 353662 | 645846 | 66060 | 2264404 | 14664878997367864932921109897433569218 |
| X | 349056 | 646316 | 56878 | 2269006 | 13628900852743279752231881704400525978 |

Charge the proper cofactor sections with common filtration $(37,13)$
if the first critical product has weight at most twelve, and
$(14,14)$ for the weight-thirteen alternative. By linearity in
the actual first pairs the added ceiling is
$$
 \max_{(d',w)\in\{(37,12),(14,13)\}}
 \lceil Q_3\phi(d',w;646316,353662)\rceil
 =1822103532647748442499344629984854016 .
$$
Thus $C_{\rm out}=2901378062798193756418130221411523428$ covers
all discards. The levels fit below $k-2600$ and
$70C_{\rm out}<B2^{128}\le p$ for $B=\lfloor P_{\rm BLS}/2^{128}\rfloor$.
An overflow leaves at least $B+1-C_{\rm out}$ words.

## Product and split cases

Row L at $(4,13,1)$ and X at $(3,12,3)$ give spacing lower
bounds with ceilings 199032843 and 190349418 respectively, both
above $\gamma$. Thus only last degree one or two remains. Apply
the [height refinement](primary-w-half.md#which-factors-can-remain)
on L for $q=1$ and X for $q=2$, with grade shift
$\max(3d,5\lceil w/4\rceil,5\lceil(w-q)/3\rceil)$ and slope
$d+1/3$ since $3\gamma>D$. One degree above each entry in this
table the ratio exceeds $\gamma$. This excludes all larger degrees
at that weight and last degree by monotonicity.

| $q$ | $w=4$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 35 | 33 | 31 | 28 | 25 | 22 | 18 | 12 | 4 |
| 2 | — | — | — | — | 25 | 22 | 17 | 11 | 4 |

A split product consists of two last-linear factors each of weight
four through eight. For each partition of the weight and degree,
respect the product cap and both constituent caps in the table.
The maximum sum of [isolated graph charges](isolated-low.md#surviving-factors)
including $C_{\rm out}$ is
$54697425379691423826816784899324099748<B$.
Thus one irreducible carries the entire remaining population.
For a last-linear factor apply the graph count through weight six
and at weight twelve through degree four. Apply
[paired base points](sixteen-base.md#nearby-degrees-and-the-degree-seventeen-obstruction)
with degree and weight caps $(30,7),(16,8),(10,9),(7,10),(6,11)$.
The maximum ceiling including $C_{\rm out}$ is
$146295311703084195092761508219863815351<B$.

For any surviving weight $w=8,9,10,11,12$ use respectively
$d'=25,22,18,12,13$. These dominate both $d$ and $w+1$.
The [regular differential cut](primary-w-half.md#regular-proper-sections)
gives
$$
 C_{\rm out}+\lceil Q_3\phi(d',w;100000000,60000000)\rceil+n^2<B
$$
at all five pairs, with all levels below $k-2600$.

## Quadratics and the excess bounds

For an irreducible quadratic $H$, the proper section
$S_2=[Y_4^2]H=0$ cannot cover all remaining words, by the section
budget. Thus the [mixed partial estimate](active-products.md#mixed-partials-and-the-active-product)
gives $\Delta\ge10(D-4)+4\tau_H$ on a witness, where $\tau_H$
is the spacing for the common source. Any rational lower bound
$a\le\tau_H$ permits slope $s$ if
$sD\le10(D-4)+w+5a$.

For weights eight through twelve the initial X ratios with
$d=\lceil(w-2)/3\rceil$ have ceilings
$126895917,141444915,154708179,168486911,184575415$.
At weight eight the first ratio permits slope eleven and the
resulting ceiling is 143376531. All five integral excess bounds
now exceed
$$
 2(A-D)-n/2+\lfloor\sqrt{n^2-4n(A-D)+4}/2\rfloor+8=132628899.
$$
The [quadratic frequency argument](primary-below-half.md#a-frequency-test-for-every-quadratic-weight)
applies since $n^2\ge n(A-D)$. In detail, if every coefficient
term $Y_0^bY_1^iY_2^jY_3^l$ in $S_2$ satisfies $b-j-2l<18-w$,
every fibre of free order at least ten kills $S_2$. The frequency
argument then bounds the words off $S_2=0$ by $n^2$, so this
alternative alone would suffice. Thus $d\ge20-w$ and
$\mu\ge3(20-w)+4$. In particular weight twelve is excluded.
No section is spent in the surviving alternatives.

At weight eight this leaves $12\le d\le25$ and $S_2$ is bivariate
of ordinate degree at most 23. Set aside at most 23 polynomial
roots of $S_2(X,f)$ over $F(X)$. For each other word choose
$722000000$ of its marked hits. By [primitivity and the local
block bound](top-jet-contact.md#two-applications-and-the-formal-boundary)
each removed site costs at most $d+w\le33$. The new excess is at
least $143376531-800000\cdot33=116976531$ and at most $185129093$
by regularity on the reduced marking. Hence the
[squarefree layer comparison](squarefree-layers-half.md#interpolation-by-excess-interval)
at last degree two applies. Its needed inputs are nonzero
$S_2(X,f)$, height at most $\Delta-2(D-4)$, the two local order
bounds for $S_2$, excess at least 93000000 and degree at least 12.
All hold here. The three bounded intervals supply proper sections
with aggregate caps $(80688,43872)$, within the allowance.

Finally use the minimum degree in each opening row on L for
$q=1$ and X for $q=2$, including the quadratic grade lower bounds
above. The initial ratio $a>D/5$ permits slope $d+1/5$ since
$\Delta+w\ge dD$. For quadratics try $11,34/3,23/2,117/10$ in
order whenever permitted by the current rational lower bound.
Keep the largest ratio and round up only to obtain the integral
excess. The [cofactor argument](critical-product.md#one-cofactor-for-all-choices-of-hits)
makes the bound valid on every choice of $A$ hits.

The [exact verifier](../../../scripts/probes/fourth_order_lists/primary_7228.py)
exposes the triples in $(q,w,d)$ order and the excess floors keyed
by $(q,w)$. Run it with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/primary_7228.py
