# One quotient for every local index of a half-rate pencil

Suppose there is a failure at 268,435,457 errors on the first prime at half rate. Choose any triangle pencil from the [paired construction](four-fiber-quadratic-characters.md) and any four distinct geometric target values. The total ramification \(R\) outside their fibers must obey the following bounds.

| Marking | \(\rho\) | \(\delta\) | [Single-index test](half-branch-escape.md) | Simultaneous test |
|---|---:|---:|---:|---:|
| Six doubles | 2 | 1 | 25,565,277 | **29,826,145** |
| Five doubles | 2 | 0 | 25,565,278 | **29,826,146** |
| Triple and three doubles | 1 | 0 | 25,565,278 | **29,826,152** |

These are written necessary conditions. The case of dispersed ramification is still open.

## Why take the quotient?

The degree-seven tests of [the four-value argument](half-branch-escape.md) all vary by a multiple of the same section. Dividing by that section gives a single function whose values record local degrees. Its poles charge only the ramification outside the selected fibers and a few exceptional sites. Interpolating in the original map and this function can therefore count simple, double and triple sites together at low cost.

There is an obstruction to that idea. An entire interpolation space might vanish identically along the two functions. To address it we reserve four independent solutions and use the first two local degrees to control the discriminant of a hypothetical common quadratic factor. These two degrees alone force every zero of the discriminant and make its order even. The third local degree supplies extra zeros of the evaluation without taking part in the discriminant argument.

## The function and its poles

Use the chart and notation of [the input](half-branch-escape.md#input-and-notation). In particular \(d=268435455,\ n=4d+4\), and the maps \(T,r=N/Q,B\) are over the algebraic closure \(k\) at the first prime. Take the four labels \(S\) disjoint from the three fixed marks by replacing marked values with fresh unbranched values. Take the marks, labels, critical images and images of the grid and boundary under \(T\) finite. Write \(P,K\) for the monic cubic of the marks and quartic of the labels. For \(D=PK\) choose \(A\) of degree six with leading coefficient \(-1\), values \(-D'(c)\) and derivatives \(-D''(c)/2\) at the three marks \(c\). Put \(G=D+zA\). These uniquely prescribed polynomials give the fixed triple contacts of the earlier test.

Form the meromorphic section of \(\mathcal O(\rho)\)
\[
             H=\frac{(QT-N)(G(T)-B A(T))}{(T-B)P(T)^2}.
\]
Homogenize both sides of the fraction to bidegree \((7,1)\) in \(T,B\). Use the same letter for the rational function in the affine source frame and let \(h\) be its degree. If \(u\) counts distinct critical sites off the grid and boundary mapping outside \(S\), the pole degree as a section is at most
\[
                 J=R+u+6+\delta\le2R+6+\delta,\qquad h\le J+\rho . \tag{1}
\]
Indeed at fixed sites the three denominator orders cancel. At every other diagonal coincidence over \(S\) both \(D(T)\) and \((T-B)A(T)\) vanish to order at least the local degree \(e\). Outside \(S\), each critical point off the grid and boundary costs \(e\). At a moving contact in \(M\), the factor \(QT-N\) saves at least one, leaving at most \(e-1\). The remaining grid and boundary sites cost at most one above their ramification weights, at no more than \(6+\delta\) sites. These exhaust the poles by the [diagonal calculation](half-successor-critical-points.md#the-auxiliary-map). Dehomogenizing allows an additional \(\rho\) at infinity.

For \(a\in S\) and \(1\le e\le d\) put
\[
  y_{a,e}(x)=\frac{A(a)+(e-1)D'(a)/(2e)}{P(a)^2}\,(Q(x)a-N(x)).
\]
At any off-grid nonboundary point over \(a\) of local degree \(e\), \(H=y_{a,e}\) there. For \(e=1\) use \(T\ne B\), with homogeneous coordinates if \(B\) has a pole. For \(e\ge2\) use the leading ratio \(2e/(e-1)\) of \(T-B\) to \(T-a\). **Keep also the sites in \(M\)** over \(a\). At each such site \(QT-N=0\), the other fraction is regular by the cancellation just proved and both \(H\) and \(y_{a,e}\) vanish.

For fixed \(a\) the labels \(y_{a,e}\) are distinct in \(k(x)\) as \(e\) varies since \(D'(a)\ne0\) and \(p>d\). No label equals \(H\) identically. Clearing the denominator would give exactly the vanishing degree-seven test tuned at \((a,e)\), excluded by the [three untuned fibers](half-branch-escape.md#why-the-evaluation-is-nonzero).

Let \(n_e(a)\) count the indicated sites, \(N_e=\sum_a n_e(a)\). At most \(E=6+\delta\) points of the four fibers are omitted. A group of classes with identical label has total count at most \(J+\rho\) by counting the zeros of the difference of sections. It also has count at most \(h+\rho\) by rational degree. The full fibers have \(2d+2+R\) sites of total degree \(4d\). Summing \(l-e\) for \(l=3,4\), dropping negative terms, gives
\[
 \begin{aligned}
  2N_1+N_2 &\ge 2d+6+3R-2E,\\
  3N_1+2N_2+N_3 &\ge 4d+8+4R-3E.
 \end{aligned}                                                    \tag{2}
\]
In particular \(12(h+\rho)\ge2d+6+3R-2E\), so \(h>40000000\). Write \(W=N_1+2N_2+N_3\). Then
\[
                    W\ge4d+8+4R-3E-8(J+\rho).                  \tag{3}
\]

## Ruling out small linear relations

We may assume \(9R\le d\), since otherwise the table holds outright. There is no nonzero relation of degrees at most \((1000,1,15)\) in \((x,z,Y)\) at \(z=T,Y=H\). A relation independent of \(z\) would be divisible by the primitive graph equation of \(H\), of \(x\)-degree \(h\). Indeed polynomial division over \(k(x)\) gives divisibility by the linear equation in \(Y\), and coprimality of the coordinates of \(H\) gives divisibility over \(k[x]\).

A linear relation gives \(T=U(x,H)/V(x,H)\) after removing common factors. The maximum \(Y\)-degree \(j\) is at most 15 and the \(x\)-degrees at most 1000. The case \(j=0\) is impossible by \(d>1000\). For \(j>0\),
\[
                        jh-30000\le d\le jh+1000 .              \tag{4}
\]
Homogenize the coprime pair to its actual common bidegree (the maximum in each variable). The nonzero homogeneous resultant in \(Y\) has \(x\)-degree at most \(2j\cdot1000\). At each source place use a unit homogeneous coordinate of \(H\). The Sylvester adjugate expresses the resultant times the \((2j-1)\)-st power of that coordinate in the ideal of the pair. Thus every common vanishing order is paid by the resultant, including at infinity. This proves (4).

For \(j\le4\) the upper bound contradicts (1). For \(j\ge6\), \(12(h+2)\le 2(d+30000)+24\), contradicting (2) and the already proved \(R\ge25565277\).

Suppose \(j=5\). For fixed \(a\) let \(m_e\) be the multiplicity of \(y_{a,e}\) as a root of \(U(x,Y)-a V(x,Y)\) over \(k(x)\), zero if absent. This polynomial is nonzero and \(m_1+m_2+m_3\le5\). Up to 10,000 exceptions per class,
\[
                    e=m_e\operatorname{ord}_x(H-y_{a,e}).       \tag{5}
\]
Indeed the first nonzero Taylor coefficient at that label has \(x\)-degree at most 1010. When \(m_e>0\), \(V(x,y_{a,e})\) is nonzero by coprimality and has the same degree bound. Discard zeros of both. When \(m_e=0\) the nonzero constant coefficient already excludes any hit away from its zeros. All counted sites are finite and \(H\) is regular there.

Thus a class contributes at most 10,000 plus \((m_e/e)(h+\rho)\) if \(m_e\) is a positive divisor of \(e\), and at most 10,000 otherwise. The maximum sum of the multiplying ratios with weights \(3,2,1\) is \(16/3\). When \(m_1=1,m_2=2\), at most two units remain for \(m_3\), and only one divides three. Otherwise at least one unit is lost in the first two terms. Consequently
\[
   3(3N_1+2N_2+N_3)\le64(h+2)+720000 .
\]
This contradicts (2) using \(5h\le d+30000\) and \(R\ge25565277\).

## A common quadratic factor would split

Assume first that the eight labels for \(e=1,2\) are distinct over \(k(x)\). Set \(D_0=324\rho\). Seek polynomials \(F(x,z,Y)\) of degrees at most two in \(z\) and fifteen in \(Y\). The coefficient of \(z^iY^j\) may have \(x\)-degree at most \(D_0-j\rho\). At every \(a\) impose the following orders in \(Y\) at \(y_{a,e}\).

| \(e\) | Required order of \(F(a,Y)\) | Required order of \(F_z(a,Y)\) |
|---:|---:|---:|
| 1 | 2 | 1 |
| 2 | 4 | 2 |
| 3 | 2 | 0 |

Each Taylor coefficient of order \(v\) costs at most \(D_0-v\rho+1\) scalar equations. The 44 rows have \(\sum v=36\). Hence the solution space has dimension at least
\[
 48(D_0+1)-360\rho-44(D_0+1)+36\rho=4(D_0+1)-324\rho>3(D_0+1)
\]
over \(k\). Its span over \(k(x)\) has dimension at least four, since projection to as many independent coefficient columns as its rank is injective and each projected entry has degree at most \(D_0\).

Suppose all solutions vanish at \((T,H)\). Choose an irreducible polynomial factor \(f\) of one nonzero solution vanishing there. It has \(z\)-degree two by the linear exclusion. It divides every solution over \(k(x)[z,Y]\). Otherwise the nonzero \(z\)-resultant with that solution has \(x\)-degree at most \(4D_0\) and vanishes at \(H\), contradicting the graph degree. Here \(f\) remains primitive in \(z\) over \(k(x)[Y]\) by irreducibility and Gauss's lemma.

Write \(j=\deg_Y f\) and \(F=g(Y) f\) over \(k(x)\). The multipliers span at least four dimensions in degree at most \(15-j\). Their common divisor therefore has degree at most \(12-j\). Let \(\Delta\in k(x)[Y]\) be the discriminant of \(f\) in \(z\). For each of the eight labels \(y=y_{a,e}\) separately, choose a multiplier with minimum order \(v_y\) at that label. The identity
\[
            g^2\Delta=F_z(a,Y)^2-4F(a,Y)[z^2]F
\]
gives \(\operatorname{ord}_y\Delta\ge2(e-v_y)\). Since the labels are distinct, the sum of these lower bounds is at least \(24-2(12-j)=2j\), the full possible degree. The discriminant is nonzero by irreducibility and odd characteristic. Equality is forced throughout. Every order is even, and \(\Delta\) is a scalar in \(k(x)\) times a polynomial square. Moreover \(\Delta(H)\ne0\) because the polynomial representative has \(x\)-degree at most \(2D_0<h\). It is a square since \(T\) is a root. The scalar is therefore a square in \(k(x)\), contradicting irreducibility by the quadratic formula.

Some solution thus evaluates nontrivially. At each counted site \(T-a\) has order \(e\), while \(H-y_{a,e}\) has order at least one. The Taylor conditions force orders at least \(2,4,2\) for the three respective classes since the remaining quadratic term has order at least \(2e\). The pole budget is \(2d+15J+D_0\). Indeed the coefficient cap absorbs the extra \(j\rho\) at infinity from dehomogenizing the \(j\)-th power of the section. We obtain
\[
                         2W\le 2d+15J+324\rho .                 \tag{6}
\]

## Coincident labels and the final count

If two of the eight labels coincide, one of the two classes has size at most \((J+\rho)/2\). Use a polynomial linear in \(z\) of \(Y\)-degree at most seven. Impose orders \(1,2,1\) for \(F(a,Y)\) at the three respective labels, reducing one order by one in this smaller class only. These 15 conditions on 16 coefficients admit a nonzero solution of \(x\)-degree at most \(105\rho\) by maximal independent minors, since every entry has degree at most \(7\rho\). By the linear exclusion its evaluation is nonzero. Thus
\[
                 W-(J+\rho)/2\le d+7(J+\rho)+105\rho.
\]
Doubling implies (6) since \(225\rho\le324\rho\). Combining (1), (3) and (6) gives
\[
                      6d+16\le54R+37(6+\delta)+340\rho,
\]
which yields the table after rounding.

## Verification and remaining case

The [exact probe](../../../scripts/probes/probe_half_slope_quotient.py) checks 324 expansions off the grid and 48 moving grid expansions at the first prime, nine interpolation matrices, three synthetic collisions, 9,072 discriminant order allocations, and the integer cutoffs. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfSlopeQuotient.lean) checks the discriminant identities and numerical implications, including the two cases of (6). The geometric counts, interpolation and resultant arguments are written.

A pencil with distinct simple branch images can have nearly its full ramification weight outside any four values. The bound does not exclude that pattern, decide the existence of a paired pencil, or change a first-failure threshold.
