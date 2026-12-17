# The common grid behind a low projection rank

Two independent polynomial generators can explain many locators
without explaining their roots. To make the roots visible we need
the generators to vary slowly as functions of the parameters. There
is room to choose such generators if we relinquish a small number
of shifts. The price is a determinant in the physical coordinate.
Its degree can be controlled **in aggregate** for the two generators
by choosing the shortest member first.

The resulting dichotomy has a concrete consequence for the original
messages. At low rank there must be more than 410 million sites at
which almost none of the messages hit. The same sites work
simultaneously. Even among the exceptional messages there is a
much smaller bound on the number with many hits there.

## Statement

Use the data, notation and [rational branch test](mca-rational-multiplicity.md)
with the **full** agreement sets. In particular take the BLS scalar
prime, an arbitrary injective grid $G$ of size $n=2^{30}$,
$k=n/2$, $A=553650580$, $J=A-k$, $e=n-A$ and
$M=154095187621958656428822154526901524486$ genuine bad labels.
Let $c$ be the rank of the one generic projection there.

1. Necessarily $c\ge 2J+440001=33999337$.
2. If $c<3J=50339004$, there is one subset $F\subset G$ of at
   least **410,091,245** sites such that
   $$
    \begin{aligned}
      \#\{i:S_i\cap F\ne\varnothing\}&\le10025765331450481755,\\
      \#\{i:|S_i\cap F|\ge J\}&\le1311090946539 .
    \end{aligned}
   $$

These are written results. In the second alternative, puncturing
the received pair to $G\setminus F$ preserves all agreements and
genuineness of every label outside the first exceptional set.
The resulting higher-rate problem and the large-rank alternative
remain open.

## 1. The common roots have a meaning before any choices of bases

Recall the affine matrix $L(T,Z)$ of the rational branch argument,
with kernel dimension $c$ generically, and $z_i=(t_i,\lambda_i)$
the point recording a challenge and the generic projection of its
message. We use the bound $N(B)=nB+35B^2$ for the number of these
points on a nonzero polynomial of degree at most $B<p$.

On polynomials of degree at most $e$ impose
$L(T,Z)(X^jP)=0$ for $0\le j<J$. Let $F$ consist of all common grid
roots of the generic solution space. Outside the vanishing locus of
one maximal nonzero minor of degree at most $e+1$, all these roots
persist for the entire specialized kernel by row reduction.
At any retained label the kernel contains the locator of **every**
genuine trimming to $A$ agreements. Any one hit can be retained in
such a trimming. Take $k$ sites defining both interpolants, a
witness of failure of joint interpolation, and the desired hit,
using at most $k+2\le A$ slots. Thus $S_i$ misses every site in
$F$. This proves the first exceptional population bound $N(e+1)$.

Write $s=e-|F|$ and $u=A+s$. We have $s>17300000$. Otherwise
the Johnson slack on the remaining grid exceeds $10^{-6}$, and
[the Johnson MCA theorem](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenConjectureResolution.lean)
bounds the retained population by $342u^2\,10^{18}/k<M-N(e+1)$.
The same bound will be used again for grids of size between $A$
and $A+17300000$.

Write $E$ for the generic kernel of
$$
      P\longmapsto L(T,Z)(Z_F P),\qquad \deg P<s+J,
$$
and $c_0=\dim E\le c$. All vector spaces in this part are over
$K(T,Z)$. We will prove
$$
                c_0>2J+440000,\qquad
             s\ge110000000\ \Longrightarrow\ c_0\ge3J .          \tag{1}
$$

## 2. A basis organized by the number of permitted shifts

Set $d_*=s+J-1$. For $0\le t\le d_*$ let
$$
      I_t=\{P:\deg P\le t,\ X^jP\in E\ (0\le j\le d_*-t)\}.
$$
Take $I_t=0$ for negative $t$. There are generators $B_i$ of
levels $b_i$ with
$$
         I_t=\bigoplus_{b_i\le t} B_i K(T,Z)[X]_{\le t-b_i}.
$$
Indeed choose at each step a basis for a complement of
$I_{t-1}+XI_{t-1}$ in $I_t$. The overlap
$I_{t-1}\cap XI_{t-1}=XI_{t-2}$ shows by induction that the displayed
spanning family has the right size. Here the level of a generator
can exceed its ordinary degree. A generator at level $s-a$ costs
$J+a$ dimensions of $E$.

For contradiction assume one of the two failures of (1). In both
cases $c_0<3J$ and $c_0<s+J$. There are exactly two generators
through level $s$. To check this, $I_s$ is nonzero and has no
common root on the remaining grid by construction. At general
retained specializations this last property persists by excluding
one more minor per site, formed by adjoining evaluation to the
defining matrix. The specialization also contains a monic split
locator of degree $s$ on that grid, so has no common root anywhere.
One generator at positive level would either give a common root
or force all degrees below $s$ at such a specialization.
A generator at level zero would give $c_0=s+J$.
Three generators would cost $3J$.

Call the two generators $B_1,B_2$, at levels $s-a,s-b$ respectively.
Put $\delta=a+b$. In the first case $\delta\le440000$, in the
second $\delta\le J-1$. Choose a relaxation $g$ as follows.

| Case | Upper bound $d$ on $\delta$ | $g$ |
|---|---:|---:|
| First | 440000 | 30000 |
| Second, no third generator through $s+160000$ | $J-1$ | 160000 |
| Second, third generator through $s+160000$ | 160000 | 0 |

In the first case a third generator through $s+g$ would cost
$J-g$ more, exceeding $c_0$. In the last case
$2J+\delta+J-160000<3J$ gives the claimed bound. In every row
only the two generators occur through level $s+g$.

For specialization we can maintain **all** the dimensions of $I_t$
through $s+g$ using at most $n$ maximal minors, each of degree at
most $n$. Hence the generator counts through every such level
persist. One can choose a fresh basis after specialization.

## 3. The two small parameter degrees

When $g>0$ set
$$
             h=\left\lceil 2(s+g+1)/(g+1)\right\rceil .
$$
At every level $t\le s+g$, the rational span of the polynomial
solutions of parameter degree at most $h$ has codimension at most
$g$ in $I_t$. Indeed the system has $t+1$ columns and generic rank
$r$. Keep only independent rows. There are at least
$$
 (t+1)\binom{h+2}2-r\binom{h+3}2
$$
independent polynomial solutions over $K$. If the rational span has
dimension $v$, projection to $v$ independent coefficients bounds this
quantity above by $v\binom{h+2}2$. Thus the codimension is at most
$2r/(h+1)<g+1$.

Choose a nonzero such member $P$ at the least possible level $p$.
Write $P=B_1A_1+B_2A_2$ in generator coordinates. The two
coefficients are coprime. A nonconstant common factor could be
removed, lowering the level and preserving the parameter bound.
Indeed after making the factor primitive over $K[T,Z]$, Gauss's
lemma gives a polynomial quotient and parameter degrees are additive
in the product. At every level $t\ge p$ through $s+g$ the members
proportional in generator coordinates over $K(T,Z)(X)$ are polynomial
multiples of $P$, with multiplier degree at most $t-p$. For the
degree assertion at least one nonzero coordinate attains the cap at
level $p$, by minimality of that level.

Choose a second small member $Q$ at least possible level $q$ with
independent generator coordinates. Such a member exists since at
$s+g$ the rational span has dimension at least $\delta+g+2$, while
multiples of $P$ have dimension at most $g+\max(a,b)+1$. At $q-1$
the same span bound gives
$$
                 2q-2s+\delta-g\le q-p,
                 \qquad p+q\le 2s-\delta+g.                   \tag{2}
$$
When $g=0$ use the two original generators themselves with
$h=s+1$. At each generator level cleared Cramer solutions of that
height span the kernel, so we can choose the required complements
among them. Equation (2) still holds.

## 4. A common set of reliable evaluations

View $P,Q$ as the two entries of a row
$$
                 (P,Q)=(B_1,B_2)\mathcal A .
$$
The first column of $\mathcal A$ has degree caps $p-s+a,p-s+b$,
the second $q-s+a,q-s+b$. The determinant is nonzero and has
degree at most $g$ by (2). Omit its at most $g$ roots from the
remaining grid **only for the interpolation test**. Call the other
sites reliable.

Here is why the choice of sites continues to work under specialization
even though the generators can change. Set $t=s+g$. Evaluation of
the two generator coordinates at $x$ identifies
$$
                     I_t/(X-x)I_{t-1}
$$
with the two-dimensional coordinate space. Indeed both degree caps
are nonnegative at level $t$, and dividing a vanishing coordinate by
$X-x$ lowers its cap by one. Thus independence of the two columns at
$x$ is tested by a two-column matrix. Send a member $R$ of $I_t$
to its value $R(x)$ followed by the defining equations of $I_{t-1}$
applied to $(R(X)-R(x))/(X-x)$. The kernel is exactly
$(X-x)I_{t-1}$. On $P,Q$ the entries have parameter degrees at most
$h+1$, so one minor of degree at most $2(h+1)$ per reliable site
suffices. Exclude its zeros. Also $(P(x),Q(x))$ cannot be zero at
these sites since $I_s$ has no common grid root there.

For a retained point write the stripped locator $R_i$ as
$(B_1,B_2)w_i$ in the specialized basis, with coordinate caps $a,b$.
Using the specialized matrix put
$$
        y_i=\operatorname{adj}(\mathcal A)w_i,\qquad
        (P,Q)y_i=(\det\mathcal A)R_i .                          \tag{3}
$$
Its two coordinate caps are $d_1=q-s+\delta$ and $d_2=p-s+\delta$,
whose sum is at most $d+g$ by (2). The vector is nonzero. At reliable
sites it is zero exactly when both coordinates of $w_i$ vanish,
so this happens at at most $\delta$ such sites, even when one
coordinate of $w_i$ is identically zero.

## 5. Weighted interpolation and exceptional branches

Use a homogeneous interpolant of projective degree $\ell$ and
parameter degree at most $H$, as in the rational branch test.
Give its coefficient of $Y_1^j Y_2^{\ell-j}$ the strict physical
degree cap
$$
                r(s-g)-j d_1-(\ell-j)d_2
$$
and omit it if the cap is nonpositive. Require multiplicity $r$ at
each reliable site $x$ and its response $[Q(x):-P(x)]$. These are
conditions on the physical and projective coordinates, imposed over
the entire parameter plane. To impose them substitute
$$
     X=x+U,\qquad (Y_1,Y_2)=V(Q(x),-P(x))+W b_x ,
$$
where the constant column $b_x$ is independent of the response
over the parameter field. Set each coefficient of
$U^iV^{\ell-j}W^j$ with $i+j<r$ to zero. These have parameter
degree at most $H+\ell h$. At a specialization one can use any
independent column, by the change of basis preserving the response
line, or exclude the zeros of the determinant with $b_x$.

A sufficient strict dimension inequality is
$$
 (\ell+1)(2r(s-g)-\ell(d+g))(H+1)(H+2)
       >u r(r+1)(H+\ell h+1)(H+\ell h+2).                     \tag{4}
$$
The left side uses the sum of the signed caps, which only
underestimates the available coefficients. By (3) substitution
of $y_i$ gives order at least $r$ at every reliable error. This
holds even at a common zero of its coordinates by homogeneity
and $\ell\ge r$. There are at least $s-g$ reliable errors, and
the cap on the result is strictly below $r(s-g)$. Hence the
specialized interpolant vanishes identically on $y_i$.

Use the following parameters in the three cases.

| $d$ | $g$ | $r$ | $\ell$ | $H$ |
|---:|---:|---:|---:|---:|
| 440000 | 30000 | 12 | 395 | 500000000 |
| $J-1$ | 160000 | 20 | 112 | 50000000 |
| 160000 | 0 | 1 | 10 | 6000000000 |

For $g>0$ bound $h$ from above by $2(s+g+1)/(g+1)+1$.
The left side minus the right side of (4) is then concave in $s$
on the indicated interval, since the right side is a product of
three positive increasing affine functions and the left side is
affine. The same applies with $h=s+1$ in the last row.
The [integer replay](../../../scripts/probes/probe_mca_common_miss_core.py)
checks the endpoints.

Divide $y_i$ by the common factor of its coordinates and use the
[oversized determinant](mca-rational-multiplicity.md#3-keep-both-parameters-in-the-interpolant)
with degree bound $D=d+g$, size $2D+1$ and detection order $D+1$.
An irreducible factor without a generic geometric rational root
of degree at most $2D$ costs, together with all other factors of
the same type, at most
$$
             N\!\left(\left\lceil
             2(2D+1)(4D+1)\ell H/(D+1)
                            \right\rceil\right).
$$
All the physical degrees of the interpolant are below $re$.
Thus the divided derivative and Wronskian arguments are within
the characteristic limits.

## 6. Generic roots force a *fixed* set of misses

Consider one of the remaining irreducible factors $B$ and a generic
geometric rational root. At every reliable site the conjugate roots
either all equal the response or all differ from it. Let $E_B$ be
the sites of equality. On those sites the binary form obtained
by evaluation at $x$ is a scalar times a pure power of the linear
form for the response. This follows by factoring into primitive
linear forms over the enlarged constants as in the rational branch
test. No physical content appears. In particular this equality
continues to hold at every specialization where the response is
defined and the binary form is nonzero. One can cross multiply
coefficients of the two forms before specializing.

On $E_B$ exclude the zeros of one nonzero coefficient at each
site, and on the other reliable sites exclude the zeros of the
test of $B$ at the response. The total parameter degree per site
over all factors is at most $H+\ell h$.
For every remaining label assigned to $B$ the following two
statements hold.

* Every reliable error at which $y_i$ is nonzero belongs to $E_B$.
  Thus $|E_B|\ge s-g-\delta$ whenever any label remains.
* At every site of $E_B$, the reduced rational pair of the label
  equals the response, hence the unreduced pair is in its linear
  span, possibly zero. By (3) and invertibility of $\mathcal A$
  there, the site is an error of the stripped locator. This
  implication holds at **every** site of $E_B$ for **every**
  such label.

In the second statement an error of a trimmed locator need only
mean that its witness avoids the site. That suffices here.
After deleting the fixed $E_B$ the labels assigned to $B$ retain
genuine witnesses on at most
$$
                   A+g+\delta\le A+17300000
$$
sites. The Johnson count in Section 1 applies, once per factor.

For accounting, all the rank charts, grid basepoint exclusions,
two-column tests and auxiliary-column choices together cost at most
$(5n+10)N(3n)$. The tests at reliable sites cost at most
$nN(H+\ell n)$. Content, leading coefficient and separant exclusions
cost $N((2\ell+1)H)$. Add the oversized determinant charge and
at most $\ell$ Johnson counts. In each case the sum is below $M$,
as checked in the replay. This proves (1).

## 7. Labels that use many sites outside the common grid

The first consequence of (1) is the asserted lower bound for $c$,
since $c\ge c_0$. When $c<3J$ we have $s<110000000$ and therefore
$|F|\ge410091245$. Section 1 controlled the **full** hit sets
before choosing any trimming, proving the first population bound.

At every $z_i$, including the points excluded in every preceding
step, the kernel of $L(z_i)$ contains at least $c_0$ dimensions
of polynomials divisible by $Z_F$, by specialization of the
restricted matrix. If $|F\cap S_i|\ge J$, the first $J$ shifts of
the full locator are independent modulo that subspace. Indeed
evaluation on $J$ of these sites gives a Vandermonde matrix with
nonzero row multipliers, and kills the divisible subspace.
This forces the kernel dimension to increase from $c$ by at least
$c_0+J-c\ge440001$. Thus any nonzero generic rank minor of $L$,
of degree at most $k$, vanishes there to order at least $440001$.
The plane multiplicity count bounds this second exceptional set
by $N(\lceil k/440001\rceil)=1311090946539$.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaCommonMissCore.lean)
checks the change of generators, its implication at a fixed match,
the joint degree and third generator inequalities, the length after
restriction, and the final defect estimate. The basis construction,
interpolation, geometry and the application to MCA are written proofs.
