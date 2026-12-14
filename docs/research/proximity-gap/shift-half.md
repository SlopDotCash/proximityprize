# Averaged punctures and short syndrome lines at half rate

Take $n=2^{30}, k=2^{29}, D=k-1$ and any injective grid over a prime
field of order $p\ge P_{\rm BLS}$. Write $B=\lfloor p/2^{128}\rfloor$
and $B_0=154095187621958656428822154526901524485$ for its minimum.

* At every positive interleaving width **350,504,915 errors are safe**,
  a gain of 626 over [the earlier schedule](short-half.md).
* At **350,504,916 errors** a list exceeds $B$ iff an intersection of
  at most **3,376** syndrome spans is a line with more than $B$ minimal
  supports. Use supports of size at most the error count throughout.

This is a written argument with [exact arithmetic](../../../scripts/probes/fourth_order_lists/shift_half.py).
The adjacent decision remains open. The [scalar reduction](syndrome-depth.md#the-decision-test)
applies in both cases since the error count times $B+1$ is below $p$.

## Fix the exceptional branch before averaging

Write $a$ for the agreement target, either $A=723236909$ or
$t=A-1$. Use the [short schedule](short-half.md#two-uses-of-the-interpolation-schedule)
at $a$, with $\gamma=a-D+4$ and all frequency, height and population
quantities evaluated at $a$. Change two supports $(m,W,v,c,C)$ only
for the indicated comparisons.

| Test | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| $(16,8,1)$ at lower grade 57 and large excess | 5111935 | 3748800 | 6886422 | 696949 | 24068839 |
| $(10,9,1)$ at lower grade 36 and excess at least 965000000 | 5120000 | 3728800 | 6897440 | 695200 | 24155200 |

Both fit the original Linear charge, which uses only $v,W$.
The larger first-row $c$ satisfies $4c\le W$ and enters the new
rank and width counts. Keep the degree-ten marked test
on the original support. In the [retained linear argument](stopped-half.md#the-retained-linear-factor-of-weight-eight)
use gap $4200000$, moment target $453960/10^6$ and Ordinary for both
the tight weighted and non-tight tests. At $g_0\ge57$ use threshold
$E=457880000$ and slope $6/5$, so $6D/5\le E+\gamma$. The other two
bands stay unchanged. The verifier checks the primary, cofactor
guards, all deletion comparisons including the stopped tests, and
the 233 dual patterns. For small excess the two Ordinary charges
plus 13 are below the single Linear charge
$$
 H=\mathcal B(6897440,3748800)=601901635468271523908032247173255026.
$$

Fix the primary family, factors and deletion path on the entire list.
The only comparison needing punctures is now the first row of the
table. Reaching it fixes **one irreducible** last-linear factor $G$
of degree 16 and weight eight, with $\Delta+8-16D\ge E$. Split off
the regular words with some $a$ hits of total contact above $\Delta+4$.
For everything else [the aggregate accounting](stronger-linear-half.md#population-and-verification)
charges at most
$$
 O(a)=C_3(100,55)+56n^2+J_{\rm Light}(100,55)
       +V_4(3317,1843)K_2+C_3(201,111),
 \qquad K_2=1+2kn/a+4(kn/a)^2 .
$$
Indeed, Middle and Linear deletions from weight at most eleven leave
weight at most seven. Adaptive starts at weight eight and either
finishes or removes at least four. None can precede this terminal
factor. Light includes the low-contact cut on $G$ in its sum over
distinct factors. The full outside caps suffice without subtracting
any exceptional powers. The verifier evaluates this sum separately
from the other terminal branches.

Choose $a$ marked hits per remaining word once. Suppose the comparison
passes omitting $j$ arbitrary sites. For each such set impose the
local conditions only on its complement and target those words whose
marks avoid it. Every target still supplies the full marked sum.
The rank debit decreases by $jR(m)$ as in the short schedule.
The auxiliary may vary with the omitted set but cuts the **same**
$G$ properly. The [proper high-contact bound](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
therefore gives at most $H$ targeted words. Count word–omission pairs
to get the branch ceiling
$$
 \left\lceil O(a)+H\binom nj/\binom{n-a}j\right\rceil .
$$
In particular no outside cost is multiplied by the sampling ratio.
If $f$ sites are fixed first, the number of labels missing all $f$
is bounded in this branch by replacing $n,n-a$ in the ratio by
$n-f,n-a-f$ and using a comparison omitting $f+j$ sites. Only the
remaining $j$ sites are averaged.

## Signed checks and degree discount

At $t$ also test a family of polynomials of degree at most $D'=D-1$.
Keep the entire degree-$D$ argument except for the punctured comparison.
Regrade there with $D'$ and allowance $t-D'+4$. The discounted
degree of $G$ satisfies $\Delta'\ge\Delta-16$, so the excess threshold
survives. Neither local orders nor the grade change. The separant
contact bound applies with the smaller message degree, the initial
surplus gains the total-degree moment, and the quotient widths use
$D'$ throughout. The resulting proper cut still vanishes on the same
targets. Saturation and its charge use the original degree and original
high-contact criterion.

| $a$ | Degree | Full signed margin | Omitted | Resulting margin |
|---|---:|---:|---:|---:|
| $A$ | $D$ | $-5676959899746362653106069040104038574$ | 3 | $1562371329152320085704717497049265089$ |
| $t$ | $D$ | $-14663159580361654334136259014631620685$ | 7 | $2228613287068605389755576238726087862$ |
| $t$ | $D'$ | $-7383767759635159885389971983752363098$ | 4 | $2268673878896417099691076732452041786$ |

At $A$ the averaged ceiling is $21975684751282705222348283444817322645$.
The other branches cost at most $153456709910514601006476566704185130655<B_0$.
This proves safety. At $t$ the other branches cost at most
$C=153456709910534195147913064741186775454<B_0$. Four omissions at
$D'$ give $57680703399107958199040565095165565938<C$, so **every**
degree-$D'$ family has size at most $C$.

At $t,D$ even six omissions fail the signed test. Averaging seven
costs $1528604699189155437310166467199940092010>B_0$. But any overflow
must have reached this exceptional branch. Within that fixed list,
taking $f=3,j=4$ bounds the number missing any triple by
$P=57680704621516588148518384991927199787$. This stronger triple bound
uses the branch of the whole list, without restarting the deletion
schedule on the sublist.

## One greedy family forces a line

Take $M=B+1$ distinct scalar labels in an overflow at $t$ and mark
all actual hits. Write $u=C/(B_0+1)$. Since $3C>2(B_0+1)+P$, each
triple has at least $M-P>3(1-u)M$ labels marking at least one site.
Thus at most two sites have fewer than $(1-u)M$ witnesses. Choose
two distinct labels 1 and 2 covering those sites whenever marked,
adding arbitrary labels as needed. At globally unmarked sites set
the centre to agree with label 1, preserving all hits.
Subtract the first polynomial throughout to obtain $F_1=0$,
centre $y$ and hit sets $T_i$.

Start with both labels and require witnesses for the following.

* Cover each site outside $T_1\cup T_2$.
* For each distinct monic irreducible divisor $Q$ of
  $F_2/\prod_{a\in T_1\cap T_2}(X-a)$, prevent division by $Q$.
  A witness has $Q\nmid F_i$, or, for $Q=X-a$ on the grid with
  $y_a=0$, has $F_i(a)=0$ and $F_i'(a)\ne0$.
* Include a polynomial of degree $D$.

Each requirement has at least $(1-u)M$ witnesses. For the last one
use the degree discount. For a finite divisor, divide all nonwitnesses
by $Q$, and divide the centre off its zeros. At a grid zero with
$y_a=0$ the quotients still vanish by the derivative condition.
If $y_a\ne0$ none of these labels marked that site. The resulting
distinct messages retain $t$ hits and have degree at most $D-1$,
so there are at most $C\le uM$ nonwitnesses.

With $I=|T_1\cap T_2|$ there are at most
$(n-2t+I)+(D-I)+1=164138920$ requirements. If $x$ remain, averaging
gives a label leaving at most $\lfloor ux\rfloor$. Integer iteration
reaches zero in 3374 steps, hence at most 3376 labels in total.

Since $n-t<2(t-D)$, the [shift bound](syndrome-depth.md#a-shift-bound-independent-of-the-field-size)
makes every normalized compatible tuple on the selected labels
a common rational multiple of their $F_i$. A finite pole must divide
$F_2$. A simple root removed by the common locator cannot be a pole
because the tie to label 1 would be lost. Every other candidate has
a witness preventing polynomiality or preventing that same tie at a
zero of the centre. Thus the multiplier is polynomial and the degree
witness makes it constant. Coverage identifies this one-dimensional
space with the intersection of the syndrome spans for the complements
of the selected hit sets. The original $M$ labels give distinct lifts
there. The converse is the syndrome decision test.

Run the verifier with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/shift_half.py
