# Leading coefficient heights and two rank secants at half rate

On every injective grid of length $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, at dimension $k=2^{29}$ and every positive
interleaving width, at most $\lfloor p/2^{128}\rfloor$ messages have
**723,249,325 agreements** or more with any fixed received word.
Thus **350,492,499 errors** are safe and first failure is at least
**350,492,500**, a gain of 20,567 over [vertical half](vertical-half.md).
This is a computer-assisted written proof. The exact crossing remains open.

The two improvements in the contact argument concern different
coefficients. For a linear equation in the last jet variable, the
leading ordinate coefficient of a term of maximum derivative weight
controls all large site contacts. For a quadratic equation, nonlinear
factors of the quadratic coefficient can account for less than eight
units of the extra order at any site. This permits pricing their
contribution at a smaller slope than the vertical contribution.

## Interpolation and quotient counts

Use [the packed scalar setup and deletion procedure](half-cuts.md)
with $A=723249325$, $D=k-1$, $\gamma=A-D+4=186378418$ and
$\eta_F=132715972$ from the [frequency bound](filtered-incidence.md#high-contact-on-the-quadratic-product).
For a jet monomial let $t,x,b,r$ denote total degree, number of
positive-slot factors, derivative weight and last exponent. Each
support at order $m$ caps $b,t,r,3t+2x$ by $W,v,c,C$ respectively.

| Stage | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2331 | 1732 | 3118 | 377 | 10979 |
| Light | 1100 | 796 | 1483 | 116 | 5193 |
| Middle | 768000 | 552960 | 1035264 | 78336 | 3624960 |
| Linear | 640000 | 465600 | 862720 | 88000 | 3020000 |
| Adaptive | 3840000 | 2768640 | 5176320 | 368640 | 18120960 |

Write $Z$ for the initial jet count, $P,B$ for the sums of $t,b$,
and $F(j)$ for the convex triangular local rank bound at order $j$
on this support. At primary multiplicity 33 the cutoff
$L=mA-32(A-D)=1679930067327$ exceeds $Dv$. The two-equation
margin $L(Z-1)-DP-nF(m)$ is $16272678623240644$.
For the other supports use the signed initial surplus
$S=mAZ-DP+B-nF(m)$. Replacing negative widths by zero can only
increase this lower bound.

For the current primitive squarefree product $G$, let $d,w,q,\mu$
be the maxima of $t,b,r,3t+2x$. Let $\Delta$ be its degree with
weights one on $X$ and $D-i$ on $Y_i$. Write $g_a$ for forward
contact at site $a$. Use the [signed comparison](mixed-half.md#a-common-comparison)
on regular targets, with allowance $\eta=\gamma$ unless specified.
On $A$ chosen hits $I$, use $s_I=\sum_{a\in I}g_a\le\Delta+\eta$.
With nonnegative fixed marks $w_a$ and
$s_I\le\Delta+\eta-R+\sum_{a\in I}w_a$, raise orders to $m+l w_a$.
The strict cutoffs are $mA-i(\Delta+\eta)+\min(i,l)R$.

Here is the exact counting convention of the verifier. At step $i$
count monomials under the four original caps reduced by
$i(w',d',q',\mu')$. For early steps $1\le i\le l$ use upper bounds
for the four reductions and impose $t+fi\le\lfloor mA/D\rfloor$
where $fD\ge\Delta$. Call this count summed over the early steps
$T_-$. For the tail $i>l$ use lower bounds and impose
$$
       s t+u i\le\lfloor s(mA+lR_++W+\eta-1)/D\rfloor,
       \qquad u/s\le(\Delta+w+\eta)/D ,
$$
where $s$ is a positive integer
and $R_+\ge R$. This follows since a contributing monomial is strictly
below the previous cutoff minus $\Delta$, and its weight is at most
$W-iw$. Call the summed tail count times $\eta$ the cost $T_+$.
Both counts use the step index as a sixth lattice coordinate.
A sufficient positive margin is
$$
 S-T_++\min_{T\in\{T_-,lZ\}}(R-\eta)T
   -\sum_a\big(F(m+lw_a)-F(m)\big).                          \tag{1}
$$
For a saving use the guaranteed early jets, and for a loss use all
$lZ$ jets. An ordinary comparison takes $l=0$ and uses
$u/s=d'+\lfloor6(\eta+e')/D\rfloor/6$ given
$\Delta+w\ge d'D+e'$, except where a specific fraction is stated.
All displayed normalized margins are floors after division by $mZ$.

## Ordinary schedule

Follow [the half-rate case split](half-cuts.md#which-factors-are-removed).
After each deletion restart with the remaining product. The ordinary
tests below give $(d',w',q')$. Take $\mu'=3d'$ and $e'=0$ unless
otherwise specified.

* Light covers weight at least twelve with $(3,12,2)$ for $q\ge2$
  and $(4,12,1)$ otherwise. Its $(1,4,1)$ comparison uses allowance
  four for low contact on the final factor.
* For $w\le11$ and $q\ge2$ we have $q=2$. At weights ten and eleven
  use Middle at $(3,10,2)$ with $\mu'=15$, since weight ten needs
  at least three positive-slot factors. At weight nine use Middle at
  $(3,9,2)$ with [the second derivative alternative](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree),
  either $\eta=\gamma-15000000$ or $e'=4368610018$. At weight
  eight use Middle at $(2,8,2)$ with $\eta=\eta_F$ whenever the
  frequency criterion applies. The remaining cases are treated below.
* For $q=1$ and $w\le11$, Middle at $(40,4,1)$ covers $d\ge40$.
  For smaller degrees use Linear one above the retained caps
  $(28,26,23,20,16)$ in weights four through eight, and at
  $(12,9,1)$ in weight nine. At weights ten and eleven use
  $(5,10,1)$ or $(4,10,1)$ with $e'=D$ in the latter case and
  $\mu'=15$ in both. The next section covers the missing degree-four
  range and the two additional degree tests at weight nine.

The minimum ordinary margins for Light, Middle and Linear, including
the following excess tests, are respectively 13130, 109 and 582.

## Leading coefficient height

Suppose $q=1$. Set $e=\Delta+w-dD\ge0$. Choose a positive-slot
monomial of weight $w$ and length $r_0$ with nonzero coefficient
$B(X,Y_0)$, of ordinate degree $M$ and leading coefficient $b(X)$.
Put $j=d-r_0-M$. The discounted degree gives
$\deg b\le jD+e$. At the translated point, the coefficient of $U^M$
in $B(a+T,y_a+U)$ is $b(a+T)$, so
$\nu_2(B)\le M+2\operatorname{ord}_a b$. The
[top-weight contact bound](top-jet-contact.md#statement) gives
$$
 g_a\le d-h-j+2\operatorname{ord}_a b,\qquad
 h=\max(\lceil w/4\rceil,\lceil(w-1)/3\rceil).
$$
Here $0\le j\le d-h$. This does not require the maximum weight and
maximum total degree to occur in the same term.

When $d=4$ and $w\in\{10,11\}$, we have $h\ge3$ and $j\le1$.
If $e<D$, summing over hits gives
$s_I\le\max(A,2D)+2e\le4D-w+e=\Delta$.
Thus Light with allowance four covers this case. Only degree at most
three can remain at weight ten, and $w\le3d+1$ precludes retention
at weight eleven.

For $(d,w)=(11,9)$ use $h=3$, $j\le8$. At $(10,9)$ apply the
[homogeneous version](top-jet-contact.md#two-applications-and-the-formal-boundary)
when the degree-ten part has maximum weight eight or nine. Its
scalar coefficient has degree at most $e$, so the same bound applies
with $h=3,j=0$. Otherwise all terms satisfy $2t+b\le27$ and the
[graded isolated charge](stronger-half.md#controlling-degree-ten-at-weight-nine)
applies.

| $d$ | Excess split $E$ | $l$ | $j_{\max}$ | Marked margin | Ordinary margin |
|---:|---:|---:|---:|---:|---:|
| 11 | 370000000 | 256 | 8 | 8401 | 3858 |
| 10 | 900000000 | 320 | 0 | 16898 | 1480 |

At $e\ge E$ use ordinary Linear with $e'=E$. Otherwise put
$w_a=(g_a-d+3+j)_+$ and $R=dD-9+\gamma-(d-3-j)A+e$.
Primitivity gives $g_a\le d+9$, hence $w_a\le12+j_{\max}$
and $\sum w_a\le2(jD+e)$. Use the rank secant $\rho$ from $m$
to $m+l(12+j_{\max})$. Here $R\ge\gamma$, and the verifier checks
$T_-\le2l\rho$ and $AT_-\le2Dl\rho$. Thus
$(R-\gamma)T_- -2l\rho(jD+e)$ is nonincreasing in both $e,j$.
Use their upper endpoints also for $R_+$. Take $f=d+2$ and
$\mu_+=3d+18$ early, then slope $d+1/3$ and $\mu_-=3d$ in the tail.

## Quadratic comparisons

At $(w,q)=(8,2)$ write $B(X,Y)=[Y_4^2]G$, $Y=Y_0$,
$M=\deg_Y B$, $e=\Delta+8-12D$ and $E=1609000000$.
The frequency comparison covers $M\le9$. For $M\ge10$ we have
$d\ge M+2$, $\mu\ge3M+10$ and $e\ge(d-12)D$.
At $e\ge E$ take ordinary Adaptive with $d'=12,\mu'=40$ and
tail slope $12+107/32$. The normalized margin is 202.
Below $E<3D$ we have $d\le14,\mu\le58,M\le12$ and $\Delta<15D$.
Use $f=15$ in all early quadratic counts.

For $d\le13$ apply [the fixed-set argument](vertical-half.md#fixed-sites-force-a-vertical-factor)
with $J=M-7$, $c_J=(J-1)A-JD+8$. Its fixed set of size $h$ gives
$h\le V\le e-(M-10)D$ for $V$ the vertical degree of $B$.
Use $l=6400$, early caps $(13,55)$ on $d,\mu$ and tail caps
$(12,40)$. On each interval $[h_0,h_1]$ take $R_+=\gamma-c_J+h_1$.
The minimum of
$$
 S-T_++(h-c_J)T_- -h\big(F(m+2l)-F(m)\big)
$$
occurs at an endpoint. At $J=3$ use $0\le h\le660000000$
and tail slope $12+1/3$, giving 22227. At $J=4$ use
$22264339=c_4\le h\le280000000$ and slope $12+4/3$, giving 8257.
Smaller $J=4$ sizes use Middle since $2c_4\le\eta_F$.

### Two prices for the marks

For larger fixed sets and all cases of degree fourteen use the
[two-scale estimate](mixed-half.md#the-two-scale-estimate) and
[vertical accounting](vertical-half.md#saving-a-quarter-per-vertical-degree).
Count factors of $B$ with multiplicity. Let $U$ be the total nonlinear
ordinate degree, $h_L$ the total height of primitive linear factors
and $\lambda_a$ their total ordinary multiplicity. Put
$$
 \epsilon=e-(M-10)D-(h_L-(M-U)D),\quad
 w_a=(g_a-\lambda_a-3/2-3U/8)_+ .
$$
The sum of the nonlinear height excesses is at most $\epsilon-V$,
and $V\le\epsilon\le e-(M-10)D$. Off the at most $M$ exceptional
polynomial roots we have $\sum_{a\in I}\lambda_a\le h_L$.
Thus for $c'=\lceil3A/8\rceil$ use
$$
 R_0=2D-8+\gamma-\lceil3A/2\rceil,\qquad
 R=R_0+(D-c')U+\epsilon .
$$

For a primitive nonlinear factor of ordinate degree $u$, write
$b=\nu_1$, $y=\nu_2-\nu_1$ at the site. We have
$0\le y\le\min(b,u-b)$, and $b(b-1)+y^2$ bounds its discriminant
order from below. Write $P_a$ for the sum of
$(b+y/4-3u/8)_+$ over these factors. Since $b+y/4\le u$,
$P_a\le5U/8\le15/2$. The mixed estimate gives
$w_a\le P_a+5v_a/4$ for vertical multiplicity $v_a$.
Also $g_a\le d+8\le22$ gives $w_a\le21$, with $8w_a$ integral.

For all 249 local cases through $u=12$ the verifier checks
$$
 (b+y/4-3u/8)_+
 +\frac{s_u}{2(u-1)}\left(\frac{u(u-1)}2-b(b-1)-y^2\right)
 \le 3u/8+f_u .
$$
First take $s_2=s_3=1,s_5=4/3,s_6=5/4$ and $3/2$ otherwise,
with $f_u=0$. Then cap the slopes at $4/3$ and allow $f_4=1/36$.
For height $H$ the discriminant degree is at most $(u-1)(2H-uD)$.
Summing and using $n\ge2D$ costs at most $s_u(H-uD)$ beyond
$n(3u/8+f_u)$. At most $\lfloor U/4\rfloor$ factors pay the fee.
Thus $\sum P_a\le C(U,\epsilon,V)$ where
$$
 C=3nU/8+\min\{3(\epsilon-V)/2,\quad
             4(\epsilon-V)/3+n\lfloor U/4\rfloor/36\}.
$$

Use $l=2160$. Let $\rho,\sigma$ be the successive secant slopes
of $F$ at orders $m,m+8l,m+21l$. By convexity the extra rank
cost at site $a$ is at most
$$
 l\rho\min(w_a,8)+l\sigma(w_a-8)_+
       \le l\rho P_a+5l\sigma v_a/4,
$$
since $P_a\le8$ and $0<\rho\le\sigma$. Summing costs at most
$l(\rho C+5\sigma V/4)$. Both affine alternatives in this debit
are nonincreasing in $V$ by $15\sigma\le16\rho$, so substitute
the lower bound $V_0$ throughout the debit.

### Endpoint checks

In the table $m_0=10^6$. Each slope is $12$ plus the listed fraction.
Take $(d_+,\mu_+)=(14,58)$ and $\mu_-=\max(3d_-,3M+10)$.
The first three rows cover $d\le13$ after the fixed-set tests.
The rest use $d=14$ and $e\ge2D$.

| $d_-$ | $M$ | $e_0$ | $e_1$ | $V_0$ | Fraction | Margin |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 10 | $660m_0$ | $E$ | $660m_0$ | $3/2$ | 16784 |
| 13 | 11 | $D+280m_0$ | $950m_0$ | $280m_0$ | $11/6$ | 3598 |
| 13 | 11 | $950m_0$ | $E$ | $280m_0$ | $21/10$ | 7244 |
| 14 | 10 | $2D$ | $E$ | 0 | $7/3$ | 3300 |
| 14 | 11 | $2D$ | $1130m_0$ | 0 | $7/3$ | 519 |
| 14 | 11 | $1130m_0$ | $E$ | 0 | $12/5$ | 1692 |
| 14 | 12 | $2D$ | $1130m_0$ | 0 | $7/3$ | 528 |
| 14 | 12 | $1130m_0$ | $1280m_0$ | 0 | $22/9$ | 1178 |
| 14 | 12 | $1280m_0$ | $E$ | 0 | $8/3$ | 2286 |

Use $R_+=R_0+M(D-c')+e_1-(M-10)D$ in the tail. For each integer
$0\le U\le M$, let $\epsilon$ range from $V_0$ through
$e_1-(M-10)D$. If $U=M$, there are no primitive linear factors,
so raise the lower endpoint to $e_0-(M-10)D$. Split at
$V_0+n\lfloor U/4\rfloor/6$ when it lies in this interval.
On either piece the debit is affine and the early term in (1) is
the minimum of two affine functions. The margin is concave there,
so checking the endpoints suffices even when $R-\gamma$ changes sign.

## Population and replay

Use [the coupled population calculation](mixed-half.md#population)
with the new support caps. The initial and outside pairs are
$(94,52),(188,104)$, and the exception reserve is $53n^2$.
Charge Light on $(94,52)$ including a possible final low-contact
deletion. Through terminal weight seven also charge Middle on
$(94,11)$ and Linear on $(39,11)$. An Adaptive deletion consumes at
least four weight units from eight, so add Adaptive on $(94,8)$ only
through terminal weight four. Retain the 118 isolated charges from
[reduced half](reduced-half.md). For retained $(16,8)$, couple the
outside caps $2590,\max(132,1732-33r)$ to initial weight $8\le r\le52$.
The maximum occurs at $r=8$.

| Terminal branch | Rounded population ceiling |
|---|---:|
| Empty or weight through four | 34508069960766799833968548728375896002 |
| Weight five through seven | 137750599647990109895912069723478169954 |
| Other weight at least eight | 153998598078590784821616481265834625715 |
| Retained $(16,8)$ | 153953268721332956375382978863752764340 |

The maximum leaves 96589543367871607205673261066898770 below the
minimum budget. The verifier checks 4472 initial and 81212 conditional
cofactor inequalities, recounts the primary support, and checks the
characteristic and degree bounds. The largest raw degree cap is
$5176320<k-2600$. At $A-1$ the primary margin is
$-69464674028014342$, so the same profile stops here.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/height_half.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/height_half.py
