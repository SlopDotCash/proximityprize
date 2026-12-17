# Half-rate list safety through 351,447,602 errors

Let $n=2^{30}$ and $k=2^{29}$. For every injective grid over any prime
field $p\ge P_{\rm BLS}$ and every positive finite interleaving width, each
centre has at most $\lfloor p/2^{128}\rfloor$ list members at **722,294,222
joint agreements**. Thus the written first-failure lower bound is
**351,447,603**, an improvement of 2,291 over the
[marked-contact bound](marked-contact-half.md) and 3,761 over
[combined-722298](combined-722298.md).

We use the earlier written geometric argument and exact arithmetic. The
new finite inequalities and strict crossings have separate Lean proofs.
The exact threshold and any implication for nonjoint MCA remain open.

The strongest schedule uses a two-sided price and changes four supports.
Two intermediate schedules isolate the mechanisms. At 722296729 hits
one can keep the old degree-25 supports. At 722296113, failure of a
common rank comparison forces *every* trajectory to hit an excess of
the same sites. One can then raise the orders on just those sites.
These schedules are alternatives. Their gains do not add.

## One fixed factor and one marking per trajectory

Use the [same reductions](combined-722298.md#reduction-and-case-accounting)
including transcendental packing. An overflow would give a single
primitive irreducible fourth-order equation $H$ with at least
$R=146759943553630590310599705471681762236$ distinct regular trajectories
with independent Taylor tail differentials. Take a finite such population.
Let $D=k-1$, $(q,w,d)$ its last degree, derivative weight and total jet
degree, $\delta=dD-w$, $\Delta=\delta+e$ its discounted height,
$\gamma=A-D+4$ and $B=\delta+\gamma$. Choose any $A$ hits $I_f$ per
trajectory, retaining them throughout the comparisons at this marking.

For the free forward orders $0\le g_x\le d+w$ of $H$ use the
[affine schedule](affine-degree-schedule.md#exact-comparison). Both $g$
and $e$ are common to the population. The allowance
$$
 u_f=B+e-\sum_{x\in I_f}g_x
$$
is nonnegative by the nonzero evaluated separant. More precisely for
$S=H_{Y_4}=\prod_i W_i$ with repetitions, write $h_{ix}$ for the
forward orders of $W_i$ and $B_i=\Delta(W_i)$. The [divisor
identity](occupied-sites.md#the-common-allowance) gives
$$
 u_f=\Delta-D+4-\sum_i B_i+
 \sum_{x\in I_f}(1+\sum_i h_{ix}-g_x)+
 \sum_i(B_i-\sum_{x\in I_f}h_{ix}).
$$
All terms are nonnegative. In particular each factor separately requires
$\sum_{I_f}h_{ix}\ge B_i-u_f$ and $\sum_{I_f}h_{ix}\le B_i$.
The numerical certificate projects to $u_f\ge0$, allowing even profiles
that might violate the individual inequalities. The
[observable test](contact-observable.md) uses the individual factors.

For orders $b-\rho g_x$ take the **minimum integer sum** on the sets
$I_f$ over this finite population as the common cutoff in the
[signed quotient](tilted-sixteenth.md#signed-quotient). Every row used
in the dimension argument meets the cutoff. The minimizing trajectory
need not be a basis row. For that minimizer the actual cutoff equals
$Ab-\rho(B+e-u_f)$. In the notation there put $X=Y-\rho z$ and
$Z_0=\rho z$, both positive. The reported debits include the factor
$n$, so put $\ell_i=(\max_j\mathrm{debit}_j-\mathrm{debit}_i)/n$.
Substitution gives the signed margin
$$
 F_A+Xe+Z_0u_f+\sum_{\rm grid}\ell_{g_x}.                         \tag{1}
$$
Positive margin produces one proper section for the entire population.
No rounding of a rational cutoff or partition of trajectories occurs.

## Exact price for the relaxed histogram

Write $n_i,m_i$ for the counts on the grid and on one marking. Relax
them to nonnegative reals subject to $m_i\le n_i$, totals $n,A$ and
$\sum i m_i=B+e-u$. For this one comparison unmarked sites can all
take zero loss. For any $-Z_0\le p\le X$ define
$c=\min_i(\ell_i+pi)$. Summing $\ell_i\ge c-pi$ on the marks, then
using $(X-p)e+(Z_0+p)u\ge0$, bounds (1) below by
$$
                        F_A+Ac-pB .                             \tag{2}
$$
The best price occurs at a boundary or an intersection of two lines.
The [verifier](../../../scripts/probes/fourth_order_lists/contact_histogram.py)
checks each selected price against every contact. It also puts the marked
mass on the smallest and largest active contacts, clipping $B$ to their
attainable interval and paying any difference as $e$ or $u$. It checks
exact equality of primal and dual costs. This certifies optimality for
the stated relaxation only. It never assigns different histograms to
the same factor when combining supports.

At $A_0=722296729$, exactly four of the 24 degree-25 comparisons need
correction. They have $c=p g_*$ for the displayed maximizing contact.

| $q$ | $\nu$ | $g_*$ | $p$ | Margin (2) |
|---:|---:|---:|---:|---:|
| 1 | 32 | 19 | 100704052074115145258442 | 8403124719989449248119664059310 |
| 2 | 30 | 18 | -125021393408464070621537 | 68376338448308230798782377788707 |
| 2 | 31 | 19 | 130405465516699912949460 | 11223392476229338875242879797437 |
| 2 | 32 | 19 | 140979782659860204319275 | 7882009244307794526223556188 |

The slope for a fixed line is $(b-\rho)z+c-p$. At positive slope $s$
and margin $f$ the least integer marking for that line is
$A-\lceil f/s\rceil+1$. The last row has normalized floor zero, and
its predecessor margin is $-5212093045537555429187004010$. A feasible
relaxed profile at that predecessor has $e=u=0$, exactly 116439247 sites
at contact 18, all marked, and all others at 19. Taking all sites at 19
with the same $e,u$ violates balance. The controls also include a tied
maximum at contacts 2 and 3 with two marks of each, boundary prices of
both signs, and a fractional optimal mixture.

## Four retuned supports

For the strongest schedule return to (2). Use the
[affine schedule](affine-degree-schedule.md#fixed-schedules) except
for these four degree-25 rows. All entries are literal integers,
including the intercept $b$ of the order $b-\rho g$.

| $q$ | $\nu$ | $W$ | $V$ | $c_*$ | $h$ | $b$ | $\rho$ | First strict marking |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 31 | 577860 | 979505 | 115135 | 1270500 | 908661 | 9552 | 722293800 |
| 2 | 31 | 580060 | 979895 | 110735 | 1272250 | 909129 | 9549 | 722290564 |
| 1 | 32 | 23122800 | 39152120 | 4699200 | 50145000 | 36308528 | 381132 | 722294222 |
| 2 | 32 | 581060 | 981975 | 109885 | 1258250 | 910460 | 9548 | 722291178 |

In the search it helped to vary the order at contact 19 independently
of $\rho$ and to estimate the price from contacts 18 and 19. The
certificate recomputes every contact at both count-engine specializations
101 and 100003. The larger last-linear support still satisfies
$V<k-2600$, $bn+5<\lfloor P_{\rm BLS}/2^{128}\rfloor$, the multiplier
guards and the original section hypotheses. Its single-section charge
is $61457461292596679138110988966135070720<R$.

The limiting contact price is $1855538768808351070023659861$.
At $A=722294222$ the corrected numerator is
$1048873410678466695328701340721775069$ and the slope is
$1338874771991081666868612902373184774$. The normalized floor is zero.
At 722294221 hits the relaxed profile with 116394121 sites at 18,
all marked, and the rest at 19 attains the negative comparison, with
$e=u=0$. Even the individual divisor inequalities allow the abstract
data of one separant factor of degree $\Delta-D+4$ and orders $g_x-1$.
The [factor controls](../../../scripts/probes/fourth_order_lists/contact_observable.py)
verify this profile and a two-factor obstruction invisible to the total.
This is the first unresolved marking of this fixed schedule.
On the new limiting row the unpriced comparison also works at 722294222.
The two rows of grade 30 each need the price correction. Their margins
change from $-30937062301936718693151368708841$ to
$48354236114826018500170704755110$ at $q=1$ and from
$-40023805014237790776092261877058$ to
$35726667628726242516014868010513$ at $q=2$.

## When a failed comparison forces common hit bias

As an independent alternative return to the pilot supports.
Only for $(q,w,d,\nu)=(2,11,25,32)$ change the affine order intercept
from 907750 to **908200**. Keep $\rho=9494$ and the same support. Let
$T=\{x:g_x<19\}$, $s=|T|$, $a=19A-B$, $\alpha_0=A_0/n$ and
$C=\ell_{18}=161451669524892367449394$. The finite debit checks give
$$
 \alpha_0 X\ge C,\qquad \alpha_0(\ell_i-C)\ge C(18-i)\quad (i\le18).
$$
If $F_A+Xe+\sum\ell_{g_x}>0$, use (1). Otherwise $Cs\le-F_A$ and,
**simultaneously for every marking**, writing $h=|I_f\cap T|$,
$$
 \begin{aligned}
 a &\le e+h+\sum_{x\in I_f\cap T}(18-g_x),\\
 C(a-h)&\le\alpha_0(Xe+\sum_{\rm grid}\ell_{g_x}-Cs)
           \le\alpha_0(-F_A-Cs),\\
 h-As/n &\ge a+\alpha_0 F_A/C \qquad(A\le A_0).
 \end{aligned}                                                  \tag{3}
$$
This common consequence is stronger here than optimizing the grid
separately for each support.

Use the [eight-interval curvature estimate](nine-ranges.md#occupied-orders-in-eight-intervals)
with its source $(m,W,v,c_*,C_*)=(320000,235968,429120,43904,1510720)$
and $Z,S_A,J,K$ evaluated as there, updating $S_A$ by $mZ$ per hit.
Use displacement $\lambda=12600$ and orders
$$
 z_x=\lambda(\mathbf1_T(x)-s/n),\qquad m_x=\lfloor m+z_x\rfloor.
$$
They are positive and within the verified displacement range at 722
million. We have $\sum z_x=0$, $\sum z_x^2\le\lambda^2s$ and
$\sum |z_x|\le2\lambda s$. Thus the total rank is bounded by
$nR(m)+(J\lambda^2/2+2K\lambda)s$, by monotonicity under rounding.
By (3) the common minimum integer order sum on the marks is at least
$(m-1)A+\lambda(a+\alpha_0 F_A/C)$.

For the [telescoping comparison](seventeen-ranges.md#interpolation-in-each-range)
use lower deficit zero, with no upper limit. The equation has a term
with $t+x=32$, $x\le11$, so $3t+2x\ge85$. Subtracting
$j(25,11,1,85)$ in the degree, weight, last and grade caps bounds
the shifted mass by $\mathcal L=5845801267074786695930417300$.
The actual last degree two permits this relaxation. At step $j$ the
orders $(m_x-jg_x)_+$ have marked sum at least the common cutoff
minus $j(\Delta+\gamma)$. If no step gives a proper section, the
reverse weak inequalities telescope. Using $s\le-F_A/C$, it suffices
to contradict them by
$$
 S_A+(\lambda a-A)Z-\gamma\mathcal L+
 \frac{\alpha_0\lambda Z+J\lambda^2/2+2K\lambda}{C}\,F_A>0.        \tag{4}
$$
At 722296113 hits, $F_A=-26236322162813512645485125675863$.
Multiplying (4) by $5417419066359473250899704414208$ gives
the integer numerator
`5671248120494023557582245022713475968626754642755682303517139485`
and slope
`6715803603364548616529526822164553769466171919108633701549307448`.
The predecessor fails (4) and (2) for this support. This is a limit
of the comparisons, with no claim that a failing word exists.

The displaced section has smaller degree and weight than the original
affine support. Either comparison applies to the *whole* population
according to a common inequality, so the original single-section charge
suffices.

## Weight eight, length eight and thirteen simple roots

Replace the reserved grade-52 test of the [low-weight calculation](fibre-low-weight.md)
on the $(w,d,r,\pi)=(8,22,8,1^{13})$ branch. The coefficient $B_8$
of $Y_1^8$ in $X,Y_0$ has ordinate degree at most 14. The retained
multiplicity-one group consumes 13. Any discarded group would have
multiplicity at least two because groups are by exact multiplicity.
Hence the degree is exactly 13. Its weighted degree is at most
$\Delta-8(D-1)=14D+e$, so its leading ordinate coefficient has
$X$-degree at most $D+e$.

Where this coefficient survives at site $x$, take the order
$j\le13$ of $B_8(x,y_x+Z)$ in $Z$. In the free forward chart set
$U_1=\cdots=U_4=0$. Then $X=x+T$, $Y_0=y_x+TU_0$, $Y_1=U_0$
and the higher jets vanish. The coefficient of $T^j U_0^{j+8}$
is the nonzero coefficient of $Z^j$ just identified. Every term
with exponent $i<8$ on $Y_1$ needs at least $j+8-i>j$ powers of $T$,
and larger exponents exceed the weight. This proves $g_x\le13$
regardless of the other terms and grade.

The ungraded support $(m,W,v,c,j,\rho)=(50000,43030,67183,8831,17,835)$
has orders $64195-835g$. Over $0\le g\le30$ the worst debit is at
18. The minimum saving at $g\le13$ is $57993932323548371163$,
exceeding $X=18518201089972786080$. Thus $Xe+\sum\ell_{g_x}\ge X(n-D)$.
At $A_0$ the corrected surplus is $430517362834850043126840273$.
At 722294222 it is $378369399476313017101291473$. This one section
fits the original caps at all three markings and requires no extra
trajectory removals.

## Coverage and verification

The [earlier partition](combined-722298.md#reduction-and-case-accounting)
is unchanged. The first $172+14+6+8$ cases still use 722283000 or
722000000 hits. Of the 68 remaining, 48 low-weight cases use the
replacement above, six use [graded variance](graded-eleven.md), eight
use the affine schedules with the new degree-25 estimates and six
use [weight twelve](twelve-weight-specific.md) at 722000000.
The low-weight test includes seven redundant cases. For every run
it recomputes charges from actual schedule lengths, summing charges
for distinct sections covering separate ranges.

| Marking | Low-weight triples | Moment patterns | Compressed states | Longest schedule | Maximum bound in the 68 |
|---:|---:|---:|---:|---:|---:|
| 722296729 | 55 | 1208 | 567386 | 31 | 11420927286819433795585197869311776762 |
| 722296113 | 55 | 1208 | 567386 | 32 | 11789344296071673595442784897354092139 |
| 722294222 | 55 | 1208 | 567386 | 36 | 61457461292596679138110988966135070720 |

The 36-section low-weight maximum at 722294222 is
$13263012333080632794873133009523353650$. The largest bound over
all 268 triples is unchanged at
$135716351763242027709850028243660800000<R$. The [combined
replay](../../../scripts/probes/fourth_order_lists/contact_histogram.py)
runs each component in a fresh process with assertions enabled.

```sh
python3 -B -m scripts.probes.fourth_order_lists.contact_histogram --pilot --jobs 8 --report /tmp/pilot.json
python3 -B -m scripts.probes.fourth_order_lists.contact_histogram --displaced --jobs 8 --report /tmp/displaced.json
python3 -B -m scripts.probes.fourth_order_lists.contact_histogram --jobs 8 --report /tmp/retuned.json
```

[SharedContactDual.lean](../../../ArkLib/Research/ProximityGap/Frontier/SharedContactDual.lean)
proves the finite common cutoff, dual inequality, displacement estimate,
leading coefficient saving given the good-site count, strict rounding,
the 37 retuned losses against the supporting line and all three
numerical crossings. The cone counts, chart argument, rank
curvature, geometric reduction and proper-section bounds are outside
these Lean theorems.
