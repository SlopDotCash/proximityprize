# Simultaneous derivative tests on private classes

Use the [first-prime punctured quartet](first-prime-punctured-four-list.md)
at 268,435,457 errors, the [marked pencils](four-fiber-quadratic-characters.md)
and the [critical-point notation](half-successor-critical-points.md).
Put \(d=2^{28}-1\). A triangle with three distinct pair intersections
has a degree-\(d\) map, well defined up to constant projectivity.
Write \(g_i\) for the number of distinct critical points of the triangle
omitting head \(i\) on the **private** error sites of that head.
The following bounds hold independently of how many critical points
lie outside the grid.

| Marking | Any valid pair, sum of two counts | Any valid triple, sum of three counts | All valid triangles combined |
|---|---:|---:|---:|
| Six doubles | 402,653,195 | 536,870,911 | 715,827,881 |
| Five doubles | 402,653,197 | — | 402,653,197 |
| Triple | 402,653,189 | 536,870,910 | 536,870,910 |

The triple bound follows from one differential identity over the
original field. The pair bound uses the [moving quartic theorem](half-quartet-velocities.md).
The results constrain every candidate, including indecomposable maps.
They leave existence open.

## A common obstruction for three classes

In the [marked notation](half-quartet-exceptional-ratios.md) use
\([s]=X-s\), \(P_i=\prod_{x\in U_i}[x]\), and write the marks
\(a,b,c,d_0,e,f\) for edges 02,03,12,13,01,23 when present.
Write \(F,G\) for the two pencils with respective unit classes
\(U_2,U_3\), and \(R=F/G=N/D\) in lowest terms of degree \(r\).
The four targets of \(F\) are \(0,\infty,1,R\).
For six doubles relabel the desired three omitted heads 0,1,2 and
take \(T=F\). For the triple marking with 023 the triple, take
\[
 T=R(F-1)/(F-R).
\]
Here the private classes in target order are now \(U_2,U_3,U_0,U_1\).
All private targets are distinct in these two markings.

In either chart the triangles omitting the classes with targets
\(0,\infty,1\) are, up to constant projectivity,
\[
   (1-T)/(1-R),\qquad (1-1/T)/(1-1/R),\qquad T/R.
\]
Indeed for \(F=(D_2-D_1)/(D_2-D_0)\) and
\(G=(D_3-D_1)/(D_3-D_0)\) the first two expressions with \(T=F\)
simplify to \((D_3-D_1)/(D_3-D_2)\) and
\((D_3-D_0)/(D_3-D_2)\), respectively. In the triple chart
the expressions become \(F/(F-R), F/(F-1), (F-1)/(F-R)\), constant
projectivities of \(G,F,(1-F)/(1-R)\), respectively.

Write \(T=A/B\) in lowest terms. For six doubles \(A,B\) have
degree \(m=d\), \(r=2\), and at \(b,d_0,f\) the targets of
\(T,R\) coincide at \(0,\infty,1\) respectively.
In the triple chart \(A,B\) are nonzero constants times
\(NP_2,DP_3\), with \(N\propto[c],D=[d_0]\), so both have
degree \(m=d+1\), \(r=1\). The same coincidences occur at
\(c,d_0,e\), since \(T-1=(R-1)F/(F-R)\) and \(F(e)\ne1\).

At a private critical site of the indicated omitted triangle,
the respective conditions are
\[
  T'=R'/(1-R),\qquad (1/T)'=-R'/(R(R-1)),\qquad T'=R'/R .
\]
Put \(W=A'B-AB'\), \(J=N'D-ND'\). Every such site kills
\[
 E=DN(N-D)W-J\big(DA^2+2(N-D)AB-NB^2\big).
\]
Indeed substitute the three target values using \(W/B^2=T'\) or
\(-W/A^2=(1/T)'\). The three marked coincidences also kill \(E\).
Moreover on the fourth class \(T=R\) the equation is \(T'=3R'\).
One can therefore add **all** such fourth-class sites to each
triple sum in the table. For six doubles these include the matches
\(\lambda_T=3/2\) in the notation of the critical-point paper.

The Wronskians lose two degrees by leading cancellation,
so \(\deg E\le 2m+3r-2\). To prove nonvanishing form the rows
\[
 P=(AD+NB)(N-D)^2,\qquad Q=(AD+(N-2D)B)N^2 .
\]
Direct differentiation gives
\[
 P'Q-PQ'=-2DN(N-D)E.
\]
Here \(Q\ne0\), since otherwise \(B\mid D\) by coprimality
and \(m>3r\). If \(E=0\), the rows are proportional since their
degrees are at most \(m+3r<p\). Indeed cancel their gcd, then each
remaining factor divides its derivative and must be constant.
Writing \(P=uQ\) gives
\[
 A D((N-D)^2-uN^2)+ B(N(N-D)^2-u(N-2D)N^2)=0.
\]
The first coefficient is divisible by \(B\) and has degree below
\(m\), so both coefficients vanish. Substitution gives
\(2D(N-D)^2=0\), impossible. Subtracting the three marked roots
gives \(2m+3r-5\). Summing the four inequalities for six doubles
counts each private critical site three times.

## A simultaneous ratio bound for two classes

Take any valid pair and relabel the common edge 01. Use the original
\(F,G,R\) above. Write \(\lambda_F=F'/(F'-R')\) on \(U_3\)
and \(\lambda_G=G'/(G'-(1/R)')\) on \(U_2\). Both denominators
are nonzero by unit-fiber simplicity. On these classes \(R\) avoids
\(0,1,\infty\), even with five doubles. For any rational predictors
of degrees \(t_F,t_G\), the number of finite matches combined is
at most the pair column of the table **plus** \(t_F+t_G\).
The zero predictors give the critical counts.

To see this put \(F=A/B\) and now set
\[
 H=(F-1)/(F-R)=P/Q,\qquad
 P=D(A-B)/Z,\quad Q=(DA-NB)/Z.
\]
Take \(Z=[d_0][f]\) for six doubles and \([d_0]\) otherwise.
In the two double patterns \(P,Q\) are constants times
\([a]P_2,[b]P_3\), and in the triple pattern constants times
\(P_2,P_3\). Thus they are coprime of equal degree \(m\)
with simple nonzero roots and \(\beta\) extra roots apiece.
For the quartic \(\Psi=PQ(P-Q)(NP-DQ)\),
\[
 \Psi=AB(A-B)(DA-NB)D^2(N-D)^2/Z^4 .
\]
Substituting the private locators gives
\(K\Psi\propto J_0(X^n-1)\) with the following data.
Here \(z\) is the puncture, \(w\) the all-agree mark, \(t\) the
triple mark. In the five-double case write \(N-D=[e]E_1\),
where \(E_1\) may be constant or have a root at an existing mark.
No cancellation assumption on \(J_0,K\) is needed.

| Marking | \(m\) | \(\beta\) | \(J_0\) | \(K\) | \(L=\deg K+r\) | \(j=\deg J_0\) at most |
|---|---:|---:|---|---|---:|---:|
| Six doubles | \(d\) | 1 | \([a][b][e]\) | \([c][z][w][d_0][f]\) | 7 | 3 |
| Five doubles | \(d+1\) | 1 | \([a][b][e]E_1^2\) | \([c][z][d_0]\) | 5 | 5 |
| Triple | \(d\) | 0 | \([e]\) | \([c][t][z][d_0]\) | 5 | 1 |

The four generic roots are \(0,\infty,1,1/R\), so the moving
quartic theorem applies. On the private zeros and poles respectively
one has the identities
\[
 (1-\lambda_G)XH'=XR'/(R(1-R)),\qquad
 (1-\lambda_F)X(1/H)'=XR'/(1-R).
\]
For the first identity use \(F=1\) and \(G=F/R\), which give
\(1-\lambda_G=R'/(RF')\). For the second use \(F=R\).
Write the predictors as \(a_i/b_i\). Unless one is identically
one, use the common denominator
\[
 S=ND(D-N)(b_F-a_F)(b_G-a_G).
\]
The two velocity numerators are
\(XJD b_G(b_F-a_F)\) and \(XJN b_F(b_G-a_G)\), with
\(J=N'D-ND'\). These are valid cross-multiplied equations at every
match, even at a zero of \(S\). All three degrees are at most
\(3r+t_F+t_G\). If a predictor is identically one then its matches
require \(R'=0\), at most \(2r-2\) sites, already sufficient.

With \(e'\) private misses and the \(2\beta\) additional roots
the moving quartic inequality gives
\[
 e'+t_F+t_G\ge
 \left\lceil (m-L-2j)/2\right\rceil-3r-2\beta.
\]
The floors are 134,217,713, 134,217,713 and 134,217,721.
Subtract from \(2(d-1),2d,2d\) respectively to obtain the table.

## Four simultaneous predictions with one linear constraint

One can also vary all the derivative targets, using the moving quartic
theorem for nonvanishing. Use the original \(F=A/B\) and \(R=N/D\)
in every marking. Choose polynomials \(S,u_0,u_1,u_2\) of degrees
at most \(l\), with \(S\ne0\). On the private classes in order
count sites satisfying the corresponding equation
\[
 \begin{aligned}
  S(1-R)F' &= u_0 R', &
 -SR(R-1)(1/F)' &= u_1 R',\\
  SR F' &= u_2 R', &
  SF' &= (u_0+u_1+u_2)R'.
 \end{aligned}
\]
Exclude a possible extra private site with \(R=1\) in the five-double
case. No division by \(R'\) or \(S\) is required. For
\(l+3r\) strictly less than the original velocity floor
(134,217,721, 134,217,723 or 134,217,724, respectively), the total
number of matches on **all four** classes is at most
\[
             2d+3r-2+l-\nu,\qquad
 \nu=3,2,1\text{ respectively}.
\]

Indeed, the polynomial
\[
 SDN(N-D)W-
 J\left(Du_1A^2+((N-D)u_2-Du_1+Nu_0)AB-Nu_0B^2\right)
\]
vanishes on the indicated sites by substitution. It also vanishes
at the marked coincidences \(b,d_0,f\), or \(b,d_0\), or \(d_0\),
respectively. The degree bound is immediate. If the polynomial vanished
identically, multiply by \(X\) to get
\[
 M(B\theta A-A\theta B)=a_2 A^2+a_1 AB+a_0 B^2,
 \qquad M=SDN(N-D),\quad \theta=X\,d/dX.
\]
Here all coefficients have degrees at most \(l+3r\).
By coprimality,
\[
  (M\theta A-a_1A-a_0B)/A=(M\theta B+a_2A)/B
\]
is a polynomial of degree at most \(l+3r\). Rearranging yields
a polynomial matrix for \(M\theta(A,B)^t\) of this same degree,
contradicting the moving quartic theorem in the original chart.
The linear constraint on the fourth prediction matters. Predicting
one on the first three classes requires predicting three on the fourth.
This argument does not count all four critical classes in one pass.

[Exact checks](../../../scripts/probes/probe_half_private_critical.py)
verify the production numbers and the transformations on three
sixteen-site controls. Those controls test the identities only.
