# Vertical factors in the half-rate discriminant estimate

On every injective grid of length $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, at dimension $k=2^{29}$ and every positive
interleaving width, at most $\lfloor p/2^{128}\rfloor$ words have
**723,269,892 agreements** or more with a fixed centre. Thus
**350,471,932 errors** are safe and the first failure is at least
**350,471,933**, a gain of 3,846 over [mixed half](mixed-half.md).
This is a computer-assisted written bound. The exact crossing remains open.

## Supports and ordinary comparisons

Use the [packed scalar argument](half-cuts.md) with $A=723269892$,
$D=k-1$, $\gamma=A-D+4=186398985$ and $\eta_F=132719905$.
Use the [notation and common comparison](mixed-half.md#a-common-comparison)
of mixed half throughout. In particular $S$ includes the positive-width
correction, $T_-$ counts guaranteed early jets and $T_+$ bounds the
positive tail including the multiplier $\gamma$. The verifier sums their
floor formulas directly. The caps $W,v,c,C$ bound derivative weight,
total jet degree $t$, last degree and $3t+2x$, with $x$ the number of
positive-slot factors.

| Stage | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2340 | 1721 | 3116 | 430 | 11032 |
| Light | 1100 | 796 | 1483 | 116 | 5193 |
| Middle | 48000 | 34560 | 64704 | 4560 | 226560 |
| Linear | 480000 | 348576 | 647040 | 65088 | 2266512 |
| Adaptive | 96000 | 68947 | 129408 | 8928 | 452832 |

At multiplicity 33, the primary cutoff $mA-32(A-D)=1686486779888$
exceeds $Dv$ and the two-equation margin is $119961654606556395541$.
Keep the ordinary Light, Middle, Linear and Adaptive tests of mixed
half, raising the graded lower bound $\mu_-$ from 9 to 15 for Middle
at $(d_-,w_-,q)=(3,10,2)$. A monomial of weight at least ten has
$x\ge3$ and $t\ge x$. Keep the [degree-ten marks](mixed-half.md#the-degree-ten-linear-case)
with $l=96$ on the enlarged Linear support. In particular the excess
is $\Delta+9-10D$, the split is at $600000000$, and the verifier
checks $T_-\le2l\rho$ before substituting the upper endpoint.
The marked margin is $93710596536864789129428165255011575$.

## Fixed sites force a vertical factor

For the remaining quadratic comparisons $(w,q)=(8,2)$ write
$B=[Y_4^2]G$, $M=\deg_Y B$, $e=\Delta+8-12D$ and $E=1500000000$.
The Middle frequency test handles $M\le9$ and ordinary Adaptive
handles $M\ge10$ with $e\ge E$. Otherwise
$$
 10\le M\le12,\qquad M+2\le d\le14,\qquad
 3M+10\le\mu\le3d+16,\qquad e\ge(d-12)D.
$$
Let $V$ be the degree of the content of $B$ in $X$, counting
multiplicity. The leading ordinate coefficient gives
$V\le e-(M-10)D$.

If $d\le13$, then $M=10$ or $11$. Apply the
[fixed-set lemma](adaptive-order.md#a-fixed-set-of-sites) with
$J=M-7$ and $c_J=(J-1)A-JD+8$. Its restriction $e<2D$ was used
to obtain $d\le13$. With this degree bound supplied directly,
the same fibre proof applies since $\deg_Y C_i\le13-i$.
It gives a fixed set $H$ of size $h$ with $B(a,Y)=0$ identically
for every $a\in H$. Hence $\prod_{a\in H}(X-a)$ divides $B$ and
$$
                 h\le V\le e-(M-10)D.                         \tag{1}
$$

Use [the fixed-set comparisons](stronger-half.md#raising-orders-also-outside-the-chosen-set)
on Adaptive. For $M=10$ split $h$ at the successive endpoints
$$
 0,\ 710,\ 760,\ 790,\ 798,\ 803,\ 808,\ 820,\ n/10^6
$$
in millions. Use $J=3$ through 803 million and the second variation
$J=2$ thereafter. Use $l=160$ on the first interval and 100 on
all others. For $M=11$, sizes below $c_4=22326040$ use Middle
since $2c_4\le\eta_F$. From $c_4$ through 300 million take
$J=4,l=160$. Larger sizes go to the mixed comparison.

On each interval $[h_0,h_1]$ take $(d_+,\mu_+)=(13,55)$,
$(d_-,\mu_-)=(12,40)$, $\Delta_+=12D+E-8$ and
$\Delta_-=12D+h_0+(M-10)D-8$ by (1). Use
$R_+=\gamma-c_J+h_1$. Writing $r_j$ for the local rank increase
from order $m$ to $m+j$, the affine lower bound
$$
 S-T_++(h-c_J)T_- -hr_{2l}
          -\mathbf1_{J=2}(n-h)r_l
$$
is positive at both endpoints in every interval. Here $h_0\ge c_J$.
The smallest margin is $87039383831505540942390475297$.

## Saving a quarter per vertical degree

Use [the two-scale estimate](mixed-half.md#the-two-scale-estimate).
Write $U$ for the sum of nonlinear ordinate degrees, $h_L$ for
the sum of primitive linear heights and $\lambda_a$ for their
total ordinary multiplicity. Count all factors with repetitions.
Set
$$
 \epsilon=e-(M-10)D-(h_L-(M-U)D),\qquad
 w_a=(g_a-\lambda_a-3/2-3U/8)_+ .
$$
Height is additive and $H(B)\le10D+e$. Thus the sum of nonlinear
height excesses is at most $\epsilon-V$, and
$0\le V\le\epsilon\le e-(M-10)D$. In the mixed contact bound
$g_a\le3/2+3\nu_1(B)/4+\nu_2(B)/4$ a vertical zero of order $v_a$
costs $5v_a/4$. Summing the nonlinear positive parts by (3) of
mixed half and using $\sum v_a\le V$ gives
$$
 \sum_a w_a\le3nU/8+3(\epsilon-V)/2+5V/4
             =3nU/8+3\epsilon/2-V/4.                        \tag{2}
$$
This credit uses the same fixed set for all words. Excluding at
most $M$ polynomial roots gives $\sum_{a\in I}\lambda_a\le h_L$
on any $A$ chosen hits. With $c'=\lceil3A/8\rceil$ put
$$
 R_0=2D-8+\gamma-\lceil3A/2\rceil,\qquad
 R=R_0+(D-c')U+\epsilon .
$$
Indeed $\Delta+\gamma-R=h_L+\lceil3A/2\rceil+c'U$ covers the
unmarked terms on hits. Rounding both costs up is conservative.
As $g_a\le d+8\le22$ by primitivity, $w_a\le21$ and $8w_a$
is integral. All cutoffs and local orders are integral with $l=32$.

The remaining cases are $d=14$ or $d=13,M=11,h>300000000$.
The first has $e\ge2D$ and $\mu\ge42$, the second has
$e\ge D+300000000$ by (1) and $\mu\ge43$. Thus the following
bands suffice, assigning $e=2D$ to the second band if necessary.

| $e_0$ | $e_1$ | $V_{\min}$ | $d_-$ | $\mu_-$ |
|---:|---:|---:|---:|---:|
| $D+300000000$ | $2D$ | 300000000 | 13 | 43 |
| $2D$ | 1170000000 | 0 | 13 | 42 |
| 1170000000 | 1500000000 | 0 | 13 | 42 |

Use Adaptive with $(d_+,\mu_+)=(14,58)$, $\Delta_+=12D+E-8$,
$\Delta_-=12D+e_0-8$. Write $Z$ for the initial jet count and
$\rho=r_{21l}/(21l)$. For the tail use
$R_*=R_0+10(D-c')+e_1\ge R$, by the bounds on $U,\epsilon$.
For the early steps the saving is at least
$\min_{T\in\{T_-,lZ\}}(R-\gamma)T$, using all jets to bound
a loss if $R<\gamma$. The verifier checks
$$
 (D-c')Z\le3n\rho/8,\qquad Z\le3\rho/2,\qquad
                   3(n-4)\rho\ge8c'Z .
$$
For either $T$, subtract $l\rho$ times the right side of (2)
using $V_{\min}$. The first two checks permit increasing $U$ to
$M$ and $\epsilon$ to $e_1-(M-10)D$ in this net saving. The
coefficient of $M$ is now $-c'T+3(n-4)l\rho/8\ge0$ since
$n=2D+2$. Use $M=10$ for a common lower bound. Now $R_*>\gamma$,
so the smaller endpoint $T_-$ suffices. The resulting margin
$$
 S-T_++(R_*-\gamma)T_-
     -l\rho(30n/8+3e_1/2-V_{\min}/4)
$$
has minimum $12803403201908870791251041507$ on the second band.

## Population and replay

Apply [the mixed-half accounting](mixed-half.md#population).
The initial caps remain $(94,52)$ and $(188,104)$ with reserve
$53n^2$. Use the enlarged Linear support on $(39,11)$ through
terminal weight seven and Adaptive on $(94,8)$ through weight four.
Every quadratic deletion now uses Adaptive and consumes at least
four weight units from eight. For retained $(16,8)$ the outside
caps become $X=3116-33\cdot16=2588$, $Y=\max(132,1721-33r)$.
The 4,440 initial and 79,964 conditional cofactor checks pass.
The maximum for this branch occurs at initial weight $r=8$.

| Terminal branch | Rounded population ceiling |
|---|---:|
| Empty or weight through four | 8261133483241559837179535329602127000 |
| Weight five through seven | 128911237764970588215371103391622084152 |
| Other weight at least eight | 153998322175037084524715390228990994313 |
| Retained $(16,8)$ | 153953130461226636242006356388486265097 |

The largest ceiling leaves $96865446921571904106764297910530172$
below the minimum budget. The largest raw degree cap is
$647040<k-2600$. The [verifier](../../../scripts/probes/fourth_order_lists/vertical_half.py)
also checks the rate and characteristic conditions and replays the
249 local discriminant inequalities.

~~~sh
python3 -B scripts/probes/fourth_order_lists/vertical_half.py
~~~

The ordinary Linear minimum at $(11,9,1)$ is
$5903034845056001210339726574640$. At $A-1$ that same comparison
gives $-25333861516551375172079842341$. This only rules out the
unchanged test at the adjacent agreement count.
