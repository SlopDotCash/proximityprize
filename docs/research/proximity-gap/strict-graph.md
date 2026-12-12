# A third cap on the finite Taylor graph at eighth rate

For $n=2^{30}, k=2^{27}$, every injective evaluation grid over a
prime field $p\ge P_{\rm BLS}$ and every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ words agree with a fixed centre on
**310,710,576 sites** or more. Thus **763,031,248 errors** are safe
and the first failure is at least **763,031,249**. This gains 276
errors over [the decreasing-cap bound](decreasing-cap.md).
This is a computer-assisted written result. The exact crossing remains open.

The earlier calculation counts products of positive-slot degree at
most six separately. Here we need a separate count only at
$(d,w,q)=(28,18,3)$, and can afford positive-slot degree through ten.
This permits a drop of eleven per division in the remaining test.

## The three caps

For an irreducible cubic in the last slot use caps
$(d,w,x)=(28,18,10)$ on total jet degree, derivative weight and
degree in $Y_1,\ldots,Y_4$ together. Use the notation and finite graph
of [the two-cap proof](finite-taylor-graph.md#the-smaller-degree-estimate).
Set
$$
 E=(27,15,10),\quad P_i=(28-i,18-4i,10-i),\quad
 R_*=(28,19,11).
$$
The operators $\mathcal P,\partial_z$ increase caps by at most
$(0,1,1),(-1,-4,-1)$ respectively. In particular $C_i$ fits $P_i$
and $R$ fits $R_*$. Give the fractions $t_j=C_{j+1}R^j/S$ cost
$jE$ for $j=1,2$. The [ladder reductions](separant-ladder.md#leading-coefficients-of-monomials-in-the-fractions)
preserve all caps by
$$
 P_{j+1}+(j-i+1)R_*+(i-1)E=P_i+jE\qquad(1\le i\le j).
$$
On ordinary polynomials $\mathcal V=S\mathcal P-R\partial_z$
adds at most $E$. In $\mathcal V t_j$, both
$(\mathcal P C_{j+1})R^j$ and $C_{j+1}R^{j-1}\mathcal P R$
fit $(j+1)E$. The symbols $U=\mathcal PS,W_1=R_z$ fit $E$,
so the other terms of the ladder identity do too. Thus
$N_j=S^jc_{4+j}$ fits $(1,4,1)+jE$. With $h=k+396,L=k+1000$
all sections cleared by $S^h$ still fit $LE$, including powers
of $Y_0$ through 2401. Differentiation and numerator reduction
precede deformation, with an extra cap $10+a-b$ on a formal word
having $a$ raising operators and $b$ last partials. A negative
cap on an inner suffix forces that symbol to vanish.

## Homogeneous pieces in the strict chamber

For caps $(t,w,x)$ with $t>w>x$ and $w<2x$, the normalized leading
form of the monomial count is
$$
 V(t,w,x)=\frac{5tw^4-(25/12)w^5}{24}
 -\frac{5(t-x)(w-x)^4-(w-x)^5}{6}.
$$
Indeed begin with the two-cap count. In the omitted part write
positive length $x+1+l$ and multiplicities $u,v,s$ in slots two
through four. Then $l+u+2v+3s\le w-x-1$, and the slot-one
multiplicity is automatically nonnegative. There are $t-x-l$
choices in slot zero. The simplex for the four nonnegative
variables has volume $(w-x)^4/(24\cdot6)$ to leading order and
mean $l=(w-x)/5$ at that order. Multiplying by $5!$ gives the
displayed subtraction. The exact count is polynomial on each
residue class modulo twelve by the partition generating functions
for weights $(1,2,3,4)$ and $(1,1,2,3)$ and their first moments.

Make the [free substitution](separant-ladder.md#a-finite-free-cover)
$Y_i=V_i^{12}$ and scale all caps and fraction costs by twelve.
The $12^5$ free residue monomials add bounded costs in all three
coordinates. Introduce slack variables $a,b,c$ of the three unit
degrees. Give $V_0$ degree $(1,0,0)$ and $V_i$ degree $(1,i,1)$
for $i>0$. Work on the open where each of the groups
$$
 (a,V_0),\qquad(c,V_1),\qquad(b,V_2,V_3,V_4)
$$
has a nonzero member. Each orbit of the three scalings has dimension
three, since any choice of one degree from each group has full rank.

Every system of scaled degree $12(t,w,x)$ with $t\ge w$ and
$1\le x\le w\le2x$ is generated there. Choose one nonzero member
of each group. In the last two coordinates the second group's
chosen degree is $(i,1)$ with $i=0$ or $1$. If the third choice is
$b$, take $12x$ of the second and $12(w-ix)$ of $b$. Otherwise
the third projects to $(j,1)$ with $2\le j\le4$. Take
$12(w-ix)/(j-i)$ copies of the third and fill to $12x$ with the
second. These exponents are nonnegative integers. The first group
fills the remaining total degree. This covers
$P_0,P_1,P_2,R_*,E$ and the degree $(28,20,12)$ of $Z=\mathcal PR$.
Although $P_3$ is outside this range, $C_3$ enters only as a
coefficient in a reduction or numerator. The leading coefficient
ideals end at $C_2$.

Independent generic $C_0,\ldots,C_j$, $0\le j\le2$, therefore
cut properly or have empty common locus on this open by incidence.
The positive Koszul homology is killed by a power of the product
of the three group ideals. In degree $(t,w,x)$ every monomial has
at least $t-w$ factors from the first group, $2x-w$ from the
second and $(w-x)/3$ from the third, by comparing the three degrees.
All grow linearly along $12sE$ even after fixed shifts. Thus the
homology vanishes in large diagonal pieces. The successive backward
differences compute the coefficient dimensions there. All shifts
preserve the residues, and for large $s$ stay in the strict chamber.

Write $\Phi$ for the symmetric polarization of $V$ with five
arguments, so $\Phi(v,v,v,v,v)=V(v)$. By the ladder summation over
fraction exponents, dividing out the cover degree gives multiplier
$$
 T=\Phi(P_0,E,E,E,E)+\Phi(P_0,P_1,E,E,E)
 +\tfrac12\Phi(P_0,P_1,P_2,E,E)=26676725/48.
$$

## Base subtraction

On the same open impose the five equations
$H=S=R=W_1-U=BZ-U^2=0$ with $B=C_2$. If $B=0$, then $U=W_1=0$,
so six independent conditions on symbol values would hold in
eight variables. The generic locus would have dimension at most
two, too small for an orbit. Else $Z$ gives the fifth independent
condition. The same argument on each boundary $abc=0$ excludes
all boundary solutions. In the chart $a=b=c=1$ the independent
polynomials $H,S,R,W_1,Z$ contain constants and all first-degree
monomials in their allowed supports. Conditional on values their
first derivatives vary freely, and $B$ is a unit. Thus singularity
would impose an extra condition and the generic zeros are simple.
This argument works in the stated characteristic.

The last equation has degree $12(2E)$ since
$P_2+(28,20,12)=2E$. As above positive Koszul homology vanishes
in high diagonal pieces, as does the kernel of restriction from
the quotient to these point orbits, supported on the irrelevant
complement. Fixed affine separators homogenize using the three
slacks. Hence the fifth difference gives exactly $12^5J$ points,
where
$$
 J=\Phi(P_0,P_1,R_*,E,2E)=6534155/12 .
$$
The [simultaneous jet subtraction](finite-taylor-graph.md#subtracting-simultaneous-weighted-jets)
applies unchanged. The parameters $S,T_0,Q_0,BF_0$ fit levels
$3,1,1,2$ respectively, using $BF_0=BZ-(U+W_1)t_1+t_1^2$.
Thus the graph degree is at most
$$
 L^4T-h^4J/6\le150910357936381471348929184907887771183.
$$
It is below $p$, so the finite graph counts all regular trajectories.
For a reducible product a proper split of last degree three has
a linear constituent. Enumerating that constituent and all partitions
of the remaining degree two with the earlier bounds gives a ceiling
of $39527945914409417115869471168088275083$, also covered.

## Numerical application

Use [the same supports and tests](decreasing-cap.md#three-stages-of-deletion)
through Middle at $A=310710576$. The primary margin is $50007904$.
The minimum Early and Middle margins are $200720581026603243778$
and $9884946378012645880893188524170$. Replace Final by
$$
 (m,W,v,c,x)=(57800000,69679206,134096000,10888032,60099362).
$$
For the surviving triple $(29,18,3)$ use $d=29,\mu=0$ regardless
of positive-slot degree. At $(28,18,3)$ use $d=28,\mu=11$ when
$x(G)\ge11$, otherwise stop with the separate graph count above.
Deleting one factor still gives $d\le28,w\le14,q\le2$.

Use [the clipped sum](decreasing-cap.md#decreasing-the-cap) with
$x_j=x-\mu j$ and $L_j=mA+W-j(dD+\gamma)$. For $\mu=11$ the
earlier sufficient condition $18\ge2\mu$ fails. Check the actual
affine inequalities at both ends of $1\le j\le\lfloor c/3\rfloor$.
Writing $h_j=W+1-18j$ and $r_j=c+1-3j$, we have
$$
 h_j>4r_j>0,\quad h_j-1\le2x_j,\quad h_j-x_j-1-3r_j\le0,\quad
 D(h_j-1)\le L_j\le L_j+\gamma\le D(v-dj).
$$
Thus only the sign change at $h_j-x_j-1=0$ requires a split.
Sum $Z_j,jZ_j,X_j$ by residue before forming the integral bounds.
The lower margins at $d=28,29$ respectively are
$$
 \frac{23215172437806197405390196073745860417030387549861520}{134217727},
 \qquad
 \frac{913280193703761824738257033606460635574100660282663327211}{268435454}.
$$
At $A-1$ the first test has upper margin
$-7890772021115674015712081151239794961544907332942282/134217727$.
This obstruction is specific to that test.

Use [the previous population formula](decreasing-cap.md#population-and-characteristic)
at the new $A$ and Final support. The separate case including all
outside costs rounds up to $152060078985963237230001094250530032200$.
The bounds $6A\ge n$, $7(A-k)\ge n$, largest starting cap
$134096000<k-2600$ and selected charges below $10^{44}<p$
continue to hold. The verifier rechecks the characteristic inequalities.

| Maximizer by last degree | Rounded ceiling |
|---|---:|
| $(0,0,0)$ | 23595525575495460986019932633394594329 |
| $(72,16,1)$ | 150830177942030885600396101351097483791 |
| $(49,16,2)$ | 152068056168947265238301271664680015336 |
| $(23,19,3)$ | 152486489621112118960266289188943599772 |
| $(32,17,4)$ | 150957150943474096146940896944821651924 |

The worst ceiling leaves $1608698000846537468555865337957924713$
below the minimum sponsor budget. The [verifier](../../../scripts/probes/fourth_order_lists/strict_graph.py)
checks all four polarizations against covered finite differences,
159,548 cofactor inequalities, 2,557 ordinary terminals and the
separate branch. Run with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/strict_graph.py
~~~
