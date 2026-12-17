# Linear and quadratic factors at weights eleven and twelve

Take $n=2^{30}$, $D=2^{29}-1$, one centre, any positive interleaving
width and an injective grid over a prime field of order at least the
BLS scalar prime. In the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
fix one primitive fourth-order equation $H$ irreducible over $F(X)$,
of last degree $q=1$ or $2$. Write $w,d$ for derivative weight and
total jet degree. Let $\mu$ be the maximum of $3t+2x$ on its monomials
of total degree $t$ and positive-slot length $x$.

For these grade caps the table bounds the regular solutions of degree
at most $D$ with at least **722,382,500 agreements**. The same
bounds therefore apply at 722,385,000 agreements. Regularity means
the evaluated last partial is nonzero.

| $w$ | $d$ | Upper bounds on $\mu-3d$ in degree order | Maximum population |
|---:|---|---|---:|
| 11 | 22–27 | 22, 22, 22, 18, 14, 6 for $q=1$ or 5 for $q=2$ | 2757673701524337802215264121855672374 |
| 12 | 22 | 13 | 2843267528633303010229784037129453612 |

This comparison assumes the displayed restrictions on $H$. The
following test justifies the stronger grade cap in the quadratic
degree-27 case within the residual reduction.

## The quadratic degree-27 test

Suppose $q=2$, $w=11$, $d=27$ and $H$ carries at least the
[residual population](residual-synthesis.md)
$R=146759943553630590310599705471681762236$.
Take $A=722382500$, $\gamma=A-D+4=185511593$ and
$(m,W,v,c,h)=(26000000,19214000,34983000,3595800,122605600)$.
Apply the [separate cofactor test](focused-grades.md#six-degrees-and-four-grades).
The cofactor has level at most $v< D+1-2600$ and its regular charge
$\lceil Q_3\phi(27,11;v,W)\rceil=56150301429112978194354952270512128000$
is less than $R$. Thus this source admits a witness outside its
cofactor section, forcing criticality without any population loss.

If $\mu\ge87$, use shifts $(11,27,2,87)$ in weight, degree, last
exponent and grade. The multiplier last exponent $b_4$ must satisfy
$b_4+2l\le c$ at shift $l$. The height constraint is
$3t+82l\le\lfloor3(mA+W+\gamma)/D\rfloor$ since $3\gamma>D$.
The source surplus $S$ and shifted mass $M$ are
$$
 S=307359171494423235884074162377457194402847413050,\qquad
 M=1653460228755413923583838839072089336418.
$$
Thus $\lceil S/M\rceil-\gamma=376865>0$, contradicting
criticality. This forces $\mu\le86$ in the quadratic case.
The smaller population charge in the opening table is used
after this test.

## Retained degree and grade

Use the [previous coefficient and moment argument](higher-7224.md#extension-to-722389251-agreements).
Take a shortest weight-$w$ positive-slot monomial of length $r$ and
its nonzero coefficient $B(X,Y_0)$. The multiset $\pi$ records the
multiplicities of primitive factors of $B$, repeating each multiplicity
by the ordinate degree of its group and omitting groups of degree one.
For $d_0=r+\sum\pi$ we have
$$
 d_0\le r+\deg_{Y_0}B\le d,\qquad 3d_0+2r\le\mu,\qquad w\le3r+q.
$$
Retained degree at most 21 still uses at most four sections after
marking only 722 million hits. Charge at the actual degree throughout.

At $(w,d)=(12,22)$ the case $d_0=22$ now permits $r=6$ in addition
to 4 and 5, since $2r\le13$. Each such partition also occurs at
$(11,22)$, and none uses the signed comparison. At $(11,27)$ the linear case has $\mu\le87$ and $r\ge4$.
The quadratic case has $\mu\le86$ and $r\ge3$. Thus $d_0\le26$
in both cases. Five retained patterns
need a signed comparison there. Their full lists of multiplicities
are specified below.

## Two intervals

Keep the [eight-interval support and curvature bounds](nine-ranges.md#occupied-orders-in-eight-intervals)
at 722 million, since the largest positive displacement only decreases.
For $A=722382500$ use $\gamma=A-D+4=185511593$ and surplus
$S=1055878622998643284800125597697078892$. For $d_0=22,23$ shift
by $(22,11,1,66)$ in degree, weight, last degree and grade.
For $d_0=24,25,26$ use $(24,11,1,72)$. These lower bounds apply
even when restoring the singleton groups increases the degree.

Use the [two floors](higher-7224.md#paying-for-actual-and-retained-degree-separately)
and the moment comparison $B_\pi-3-QnV_0>U$ for both weights,
using the new $A$ throughout. Here $Q$ includes division by $10^9$.
The subtraction of three covers both weights by the
[adjusted contact bound](higher-weights.md#accounting-for-contact-and-width).

| $d_0$ | Deficit cutoff $U$ | $10^7V_0$ | Uniform floor | Second floor |
|---:|---:|---:|---:|---:|
| 22–23 | 13442899 | 3120 | 109 | 1128 |
| 24–26 | 8690572 | 1990 | 106 | 1021 |

The 1607 moment partitions require 817303 compressed local checks.
The minimum moment margin rounds down to 1244467.

## Signed comparisons

Keep the seventeen retained patterns from the earlier comparison,
including its two doubled supports. Add six more retained patterns.
Exponents below denote repetitions.

| $r$ | $\pi$ |
|---:|---|
| 7 | $1^{10}3^3$ |
| 9 | $1^{16}$ |
| 11 | $1^3 2^2 3^2,\ 1^3 5^2,\ 1^5 4^2,\ 1^7 3^2$ |

Restore all possible singleton groups, just as in
[the signed calculation](signed-7225.md#signed-rows-and-population).
For the restored partition $\pi'$ require $r+\sum\pi'\le d$.
Check every integer grade from $\max(3d,3(r+\sum\pi')+2r)$ through
the cap. There are 54 full patterns including actual degree. The
[twelve new rows](../../../scripts/probes/fourth_order_lists/extended_higher.json)
all use $(100000,80000,134800,16000,474000)$ with the actual
grade subtracted in the multiplier. Six rows come from the new
retained patterns. A seventh is $(d,r,\pi')=(26,10,1^{14})$.
In degree 27 only the following full patterns occur.

| $r$ | $\pi'$ | Grades |
|---:|---|---|
| 6 | $1^{12}2^3$ | 84–87 |
| 6 | $1^{13}2^3,\ 1^{11}2^4$ | 87 |
| 8 | $1^9 2^3,\ 1^6 3^3$ | 85–87 |

All five patterns already contain multiplicity one, so any added
singleton would raise the minimum grade by at least six, beyond
87. The verifier checks
both last degrees, and both alternatives whenever the centred
charge is used. The grade-87 checks also run for $q=2$ as a harmless extra case.
There are 542 comparisons with minimum floor
156052.

At most four sections of caps $(429120,235968)$ suffice in each
case. Apply the [regular differential charge](primary-w-half.md#regular-proper-sections)
at actual degree $d$, including at most $2d$ coefficient roots and
group means. This gives the table by maximizing
$\lceil Q_3\phi(d,w;4\cdot429120,4\cdot235968)\rceil+2d$.
All levels fit below $D+1-2600$, the charges are below the
characteristic and $6A\ge n,\ 10(A-D-1)\ge n$.

Run the [verifier](../../../scripts/probes/fourth_order_lists/extended_higher.py)
from the repository root to check both marking sizes.

    PYTHONPATH=scripts/probes/fourth_order_lists python3 -B -c \
      'import extended_higher as h; h.verify(722382500); h.verify(722385000)'
