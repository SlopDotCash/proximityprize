# Ruling out fourth powers by two adjacent contact orders

At length \(n=2^{30}\), dimension \(k=2^{28}\), over any prime field of
order at least the BLS12-381 scalar prime, **588,103,004 errors are MCA
safe** on every injective grid and at every positive width at tolerance
\(2^{-128}\). The first failure is at least **588,103,005**, an increase
of 4,382 over [the mixed cap](mca-quarter-mixed.md).

This is a written argument with an exact arithmetic replay.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeFourthQuarter.lean)
proves the key coefficient identity, the extension from high sites to all
good sites, the resulting polynomial identity for a witness, and the
arithmetic implication for the two site counts. The rank, geometric and
production arguments remain written. The exact threshold is open.

The reason for using two slopes on the *same* factor is that failure of
both tests constrains the entire received word. Almost all sites must have
order six or seven, with more than half at seven. At such sites the
coefficient of a fourth power identifies a common rational value or
vanishes altogether. The rational case has few bad labels. In the other
case we can restrict the support of the interpolation space.

## The remaining comparison

Put \(A=485638820,\ D=k-1,\ A_0=485643202,\ A_0-A=4382\).
Use the scalar projection and strict assignment of
[the mixed-cap argument](mca-quarter-mixed.md) §§3–5. Retain one message
per bad scalar, its original nonjoint witness set, and any \(A\) marked
hits on that set. Only the final comparison labelled 5 and 6 changes
apart from substituting the new agreement count. Those two IDs describe
a single interval.

The remaining regular irreducible factor \(f\) has maximum jet degree
11, index 4, total degree including the scalar \(165\le h\le214\),
weighted degree \(11D\le\delta\le14D\), and \(\max(j+\ell)=1\).
Here \(s,i,j,\ell\) are exponents of \(U_0,U_1,U_2,U_3\) in ordinary
jets. The weighted degree counts \(X\) with weight one, every jet with
weight \(D\), and the scalar \(Z\) with weight zero. Use a primitive
polynomial representative. Write \(g_x\) for its free Taylor contact at
site \(x\) over the affine received line \(L_x(Z)\). For the marked
support \(I\) of each retained witness the evaluated separant is nonzero,
so \(\sum_{x\in I}g_x\le\delta+A-D\) by
[adaptive contact](mca-adaptive-contact.md) §1.

Alongside the seven caps of the mixed calculation impose the optional
bound \(i+j+\ell\le P\). Thus the caps in order are
\[
 c_0+t\le H,\quad t=s+i+j+\ell\le V,\quad i+2j+3\ell\le W,
 \quad\ell\le L,\quad j+2\ell\le U,\quad j+\ell\le K,
 \quad 2j+3\ell\le M,\quad i+j+\ell\le P ,
\]
where \(c_0\) is the scalar exponent. Put \(H=125000000000\) in all
tests. For the shifted space subtract the actual maxima
\((h,11,4,1,2,1,3,\mu)\), with \(\mu=\max(i+j+\ell)\) when needed.
These maxima add on products. Recentering the value jet preserves
the new cap in both directions. Lowering jet indices preserves it too.

The exact local formula [there](mca-quarter-mixed.md#2-exact-taylor-rank)
requires only one change. At fixed \(t\), bound the first suffix
coordinate by \(\min(t,P)\). In the gain \(G\) replace \(p=\min(s,e)\)
by \(\min(s,e,P-i-j-\ell)\). Indeed the compressed band and integer
pivots use \(t\) only as the upper bound on this first coordinate.
The two projection argument still uses the *actual* \(t\) for its shift.
Thus each monomial contributes \((H+1-t)(q-s-G)_+\) to rank \(R(q)\).
Use zero rank for \(q\le0\) and omit \(V\) in both local counts.
The global population \(N\) and its jet-degree sum \(J\) retain \(V\).

For each row write primes for the shifted counts, \(B=N-N'\),
\(q_g=(m+(6-g)\iota)_+\), and set
\[
 F_g=B[mA_0+\iota(5A_0+D-\delta)]+N'\delta-D(J-J')
       -n\big(R(q_g)-R'(q_g-g)\big),\qquad
 T_g=\frac{F_g}{(m+5\iota)B}.
\]
A proper section exists whenever
\[
                     \sum_x T_{g_x}>4382 n.                 \tag{1}
\]
This uses the [signed minor](mca-signed-minor.md) §1 before replacing
the sum of local costs by \(n\) times the largest one. At each site
multiplication by \(f\) embeds the smaller enlarged image at order
\(q_g-g\) into the larger one at \(q_g\), and every marked evaluation
kills its image. Thus a site with \(v\) marked rows contributes at least
\(v q_g-(R(q_g)-R'(q_g-g))\) to the minor valuation. The marked-order
bound on each row gives the first term of \(F_g\) at \(A\) in place
of \(A_0\). The leading multiplication minor gives the upper degree
\(D(J-J')-N'\delta\) for the complementary ratio if full rank held.
Changing \(A_0\) to \(A\) subtracts exactly \(4382\) from each \(T_g\).
This proves (1) with the same nonmultiple and evaluation conclusion.

| Row | \(m\) | \(\iota\) | \(V\) | \(W\) | \(L\) | \(U\) | \(K\) | \(M\) | \(P\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Base | 1000000 | 46230 | 1765000 | 853600 | 246000 | 492000 | 405000 | 831400 | omitted |
| Shift | 1000000 | 44000 | 1765000 | 853600 | 246000 | 492000 | 405000 | 831400 | omitted |
| Two | 1000000 | 46275 | 1765000 | 853600 | 246000 | 492000 | 405000 | 831400 | 810000 |
| Three | 1800000 | 83404 | 3177000 | 1541880 | 444150 | 888300 | 730800 | 1500120 | 1465200 |

Here are the floors of \(T_g\) at \(\delta=11D\). The last column takes
the minimum outside the two specified orders.

| Row | \(h\) | \(g=6\) | \(g=7\) | Other |
|---|---:|---:|---:|---:|
| Base | 165 | 71 | 70 | 1732027 |
| Base | 214 | 0 | 329 | 1732559 |
| Shift | 165 | 468259 | -430805 | 381867 |
| Shift | 214 | 468187 | -430542 | 382411 |
| Two | 165 | 8541 | 8449 | 1745350 |
| Two | 214 | 8469 | 8708 | 1745883 |
| Three | 165 | 4576 | 4382 | 1742371 |
| Three | 214 | 4445 | 4849 | 1743331 |

The exact value at the floor 4382 is strictly larger, by
\(11335899130937942296667351450692331/15036809617915290996534129707584110\).
The floor zero is also strictly positive. All tests include the first
zero rank pair, after which the same values apply. In every row
\(N'>\iota B>0\), so the minimum over weighted degrees occurs at \(11D\).
The slope of \(T_g\) in \(\delta\) in Base is at least \(1/500\).
Endpoint checks suffice for each comparison after multiplication by the
positive denominator. The resulting expressions are affine in \(h\)
since \(H-214\ge\max(V,m+6\iota+W)\).

## If both unrestricted tests fail

Let \(G\) be the set of sites with order six or seven, \(o=n-|G|\),
and \(b\) the number with order seven. Failure of (1) for Base gives
\(1700000o\le4382n\) and \(\delta-11D\le500\cdot4382\). Failure for
Shift gives
\[
              468000n-899000b-87000o\le4382n .
\]
In particular, putting \(E=2400000,\ O=3000000\), we get
\[
 \delta<11D+E,\qquad o<O,\qquad b>2(D+E+O)=547670910 .          \tag{2}
\]
The inequalities count sites over the entire grid. There is no
assumption on which of those sites any individual witness hits.

## A fourth power determines the received values

Write \(Y=U_0,\ v=U_1\) and
\[
 f=F(X,Z,Y,v)+B_2(X,Z,Y,v)U_2+S(X,Z,Y,v)U_3,\qquad
 Q(X,Z,Y)=[v^4]F .
\]
The index bound gives \(\deg_vF\le4\). Work first over
\(\mathbb F_p(Z)\). At a site of order \(g\) write \(T=X-x\)
and \(l=L_x(Z)\). We claim that
\[
 (Y-l)^g\mid Q(x,Z,Y),\qquad
 (Y-l)^{g-4}\mid Q_X(x,Z,Y) \quad (g=6,7).                   \tag{3}
\]

Indeed the free chart substitutes
\(Y=l+Tv-T^2 U_2/2+T^3 U_3/6-T^4 E'\).
Put \(E'=U_2=U_3=0\) to get \(T^g\mid F(x+T,Z,l+Tv,v)\).
The chart substitution of \(TS\) is also divisible by \(T^g\), by
applying \(T\partial_{U_3}+\partial_{E'}/6\) to the substituted equation.
Now set \(U_2=E'=0\) and change the first jet to \(v-T^2U_3/6\), so
\(Y=l+Tv\). Taking the coefficient of \(U_3\) gives
\(S-T^2 F_v/6\) divisible by \(T^g\) at the centred values. Consequently
\(T^{g-3}\mid F_v(x+T,Z,l+Tv,v)\).

Expand \(F(x+T,Z,l+V,v)\) by homogeneous degree \(j\) in \(T,V\).
Each part with \(j<g\) vanishes at \(V=Tv\), hence is divisible by
\(V-Tv\). For \(j<g-3\) its partial derivative in \(v\) vanishes
there too, so it is divisible by \((V-Tv)^2\). In each case the
coefficient of \(v^4\) is divisible by the corresponding power of \(T\)
because the whole part has degree at most four in \(v\). Taking \(T^0\)
and \(T^1\) proves (3).

Suppose \(Q\ne0\). Its weighted degree in \(X,Y\) is at most \(7D+E\)
and its degree in \(Y\) is at most seven. One of two nonzero polynomials
\(R\) of degree \(d\) in \(Y\) will have weighted degree at most
\(dD+E+O\), order at least \(d-1\) in \(Y-l\) at every site in \(G\),
and at least \(d\) at the order-seven sites.

* If \(\deg_Y Q=7\) take \(R=Q,\ d=7\).
* Otherwise every order-seven site kills \(Q(x,Z,Y)\) identically.
  Degree six is impossible since the coefficient of \(Y^6\) has site
  degree at most \(D+E<b\). At degree at most five all of \(G\)
  kills the specialization by (3). Divide \(Q\) by
  \(W(X)=\prod_{x\in G}(X-x)\). The quotient has weighted degree
  at most \(3D+E+O\), hence \(Y\)-degree at most three. Its value at a
  site in \(G\) is \(Q_X(x,Z,Y)/W'(x)\), so (3) gives the required
  multiplicities for \(d=3\). If its degree were smaller, the
  order-seven sites would kill the quotient identically there.
  Dividing again by their site product would leave weighted degree
  at most \(3D+E+O-b<D\), hence independence of \(Y\).
  The original quotient would then be independent of \(Y\) and vanish
  on all of \(G\). This would force \(W^2\mid Q\), impossible since
  \(2|G|>7D+E\). Take \(R=Q/W,\ d=3\).

Let \(a,c,e\) be the top three coefficients of \(R\) in descending
order. Their site degrees are bounded by \(E+O,D+E+O,2D+E+O\).
At an order-seven site the specialization is a pure power
\(a(x)(Y-l)^d\), possibly zero. Thus the polynomial
\[
                    2d a e-(d-1)c^2
\]
vanishes at all \(b\) of these sites, exceeding its degree by (2).
It is zero identically. At any site in \(G\), write the specialization
as \((Y-l)^{d-1}(a(x)Y+y)\). Direct substitution in the same expression
gives \(-(d-1)(y+l a(x))^2\). It follows that
\[
                   d a(x,Z)L_x(Z)+c(x,Z)=0 \quad(x\in G).   \tag{4}
\]
This conclusion also holds at zeros of the leading coefficient.

All coefficients in (4) are polynomials in \(Z\) of degree at most
\(h\) before multiplying by the affine line, since the division above
uses only a monic polynomial in \(X\) over the base field. Each retained
message \(P_z\) has more than \(D+E+O\) marked sites in \(G\). Hence
\(d a(X,z)P_z(X)+c(X,z)\) vanishes identically by its site-degree bound.
Choose \(k\) fixed sites in \(G\) where \(a(x,Z)\) is nonzero as a
polynomial. This is possible since \(|G|-(E+O)\ge k\). At a cost of
at most \(k h\) scalars all these leading coefficients remain nonzero.
By (4) each remaining message agrees there with the received line.
It must be the specialization of the unique affine family interpolating
those \(k\) lines. On its original nonjoint witness set some site must
have a nonidentical affine discrepancy with this family. Each such
site accounts for at most one scalar. This gives at most \(k h+n\)
labels in the case \(Q\ne0\).

## Finishing the comparison

If \(Q=0\), then \(\mu\le3\). Indeed four positive jets at index at
most four would all be first jets. Since the actual index is four
and an individual jet has index at most three, \(\mu\ge2\). Use Two
or Three with the actual value. Both satisfy (1) on their whole interval.
This proves that one proper section or the small rational count always
suffices when the factor is in the interval of IDs 5 and 6.

Use the [cleared section](mca-quarter-cleared.md) and
[the original terminal cuts](mca-quarter-mixed.md#5-geometric-price-and-joint-coverage)
with the largest caps of the four rows. The cleared section has caps at
most \((H+213L,V+10L,W+L)=(125094603950,7618500,1986030)\). It costs
at most \(131248348595358858291390173234222400000\) labels, also covering
the rational case. The choice of row concerns the whole remaining
factor, so these prices are alternatives. After Middle only one such
factor can remain.

All six uniform rows and the signed comparisons 0–4 and 7–9 pass at
the new \(A\). Among the 64,360 triples the direct cases remain 6,800
at index three, 1,372 plain at index four, and 214, 173, 172, 154
filtered at degrees eight through eleven. There are no direct cases
at index five. The common cost is
\(11912322335043173712368360843975860760\) and the largest final
cost is still the direct degree-eleven count
\(141602600211923288538579279344567984375\). Their sum
\(153514922546966462250947640188543845135\) leaves
\(580265074992194177874514338357679350\) under the BLS budget.
Projection and monotonicity give the stated bound.

## Reproduction

Run the [full exact replay](../../../scripts/probes/probe_pp26_fourth.py),
[small checks](../../../scripts/probes/probe_pp26_fourth_checks.py)
and Lean module from the repository root.

~~~sh
python3 -B scripts/probes/probe_pp26_fourth.py --workers 4
python3 -B scripts/probes/probe_pp26_fourth_checks.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeFourthQuarter.lean
~~~

The first program checks both height endpoints and all contacts through
the first zero pair. At orders six and seven it also repeats the ranks
at a second specialization of the lattice counter. The second program
checks 18 forced fourth-power coefficients by direct elimination on
the original free chart, 9,000 compressed bands, 1,200 substitution
matrices over the BLS field and 24 small boxes with and without the
jet-degree cap in local counting.
