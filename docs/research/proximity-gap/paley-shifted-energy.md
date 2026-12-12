# Shifted ratios and Paley rectangles with multiplicative structure

Let $p$ be an odd prime. Write $\chi(0)=0$ for the extension of the
quadratic character. For $A\subset\mathbb F_p$, $B\subset\mathbb F_p^\times$
of sizes $m,n$ and $t\in\mathbb F_p$, put
$$
             D_t(A,B)=\frac{\|(\chi(a-t-b))_{A\times B}\|_{\rm op}}{\sqrt{mn}}.
$$

**Two distinct centers.** Fix $\beta,\epsilon>0$. There are
$\kappa,\delta>0$ depending only on them such that for
$m,n\ge p^\beta$, $A,B\subset\mathbb F_p^\times$ and $t\ne0$,
$$
 \begin{gathered}
 |AA|\le p^\kappa m,\qquad |BB|\le p^\kappa n,\qquad
             mn\max(m,n)\ge p^{1+\epsilon}\\
 \Longrightarrow\qquad D_t(A,B)\ll_{\beta,\epsilon} p^{-\delta}.
 \end{gathered}                                                     \tag{1}
$$
For instance this gives cancellation for two multiplicative subgroup
cosets with any prescribed nonzero relative shift when the sides
have equal size at least $p^{1/3+\epsilon}$. The norm permits arbitrary
complex vertex weights. A common projectivity of the two sides
preserves the bound since rescaling the lifts of points only introduces
row and column signs in the determinant kernel.

**One additive side.** Replace $|AA|\le p^\kappa m$ by
$|A+A|\le p^\kappa m$, allow all $t$ and $0\in A$, and require
$m^2 n\ge p^{1+\epsilon}$. The conclusion still holds.
For fixed additive doubling the [intercept argument](paley-intercept-cover.md)
already covers an arbitrary partner in other parameter ranges.

The argument below is written. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyShiftedEnergy.lean)
proves the amplification by affine copies in each ratio class and
its squared sum, with the affine identities. The
[finite probe](../../../scripts/probes/probe_paley_shifted_energy.py)
checks the copy counts, incidence interpretation, repeated product
representations, Gram overlaps and complete moment identity.

The size threshold in (1) also follows from the earlier
[surface estimate](paley-projective-surfaces.md). For $m\ge n$ the
$mn$ distinct affine maps $z\mapsto jt+(j/i)z$, $j\in A,i\in B$,
embed the same rectangle into the enlarged sets $AA,BB$ by using
$ja,ib$. The argument here gives explicit dependence on the copy
counts and a bound for arbitrary first sets with adaptive partners.

## Why counting pairs is useful

Expand the structured partner as products $xi$. For each $x$ this
moves the other side into $(A-t)/x$. A large normalized norm forces
many correlated pairs of rows in those images, tested against the
**same** set of labels $i$. A complete character estimate limits
their total number. To exploit it, count how often the same pair
occurs as $x$ varies. Counting just single rows would lose the
extra factor that gives $m^2 n$ in (1).

This leaves a multiplicative energy at a prescribed center. To
bound it we use the [triple ratio energy](paley-ratio-dispersion.md)
from the single-set cubic Paley test. The additional observation
is that we can multiply the population of every ratio class by
the number of distinct images of the center. A shift by zero in
the multiplicative case would give only one such image.

## A finite estimate for the character matrix

For now suppose $t\notin A$. Let $I\subset\mathbb F_p^\times$ be
nonempty, $X=B/I$, $K=|X|/n$ and $k\ge1$ an integer with
$|I|^{2k}\ge p$. Define
$$
 R_t(r)=\#\{(a,a')\in A^2:a-t=r(a'-t)\},\qquad
 E_t(A)=\sum_{r\ne0}R_t(r)^2.
$$
Then
$$
                  D_t(A,B)^{4k}\ll_k
           K^{2k}\frac{\sqrt{p E_t(A)}}{m^2\sqrt{|X|}}.             \tag{2}
$$

Indeed each $b\in B$ has exactly $|I|$ representations as $xi$.
Extend a unit column vector $v$ by zero outside $B$ and write
$v_x(i)=v(xi)$, so $\sum_x\|v_x\|^2=|I|$. For $Z_x=(A-t)/x$,
the matrix with columns indexed by $i$ is, up to a global sign
and row relabeling, the ordinary matrix on $Z_x\times I$.
The triangle inequality and Cauchy–Schwarz give
$$
 D_t(A,B)^2\le K\mathbb E_{x\in X}D_0(Z_x,I)^2 .
$$
Set $H(z,w)=\mathbb E_{i\in I}\chi((z-i)(w-i))$.
Bounding the fourth power of the operator norm by the sum of fourth
powers of singular values gives
$D_0(Z_x,I)^4\le m^{-2}\sum_{z,w\in Z_x} H(z,w)^2$.
Raising to powers by Jensen twice yields
$$
 D_t(A,B)^{4k}\le\frac{K^{2k}}{m^2 |X|}
         \sum_{z,w}\lambda(z,w)|H(z,w)|^{2k},\qquad
 \lambda(z,w)=\#\{x\in X:z,w\in Z_x\}.
$$

The full sum of $|H|^{4k}$ is $O_k(p)$. On expansion this is the
average square of $\sum_z\chi(\prod_{j=1}^{4k}(z-i_j))$.
Tuples with all multiplicities even have probability
$O_k(|I|^{-2k})$ by pairing, and contribute at most $p^2$ each.
Otherwise the odd-multiplicity roots define a monic squarefree
polynomial of even degree between two and $4k$. Use
[the squarefree character bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean#L1196)
and correct at most $4k$ deleted roots to get $O_k(\sqrt p)$
before squaring.

Finally
$$
 \sum_{z,w}\lambda(z,w)^2
 =\sum_{x,x'\in X}|Z_x\cap Z_{x'}|^2
 =\sum_{r\ne0}\#\{(x,x')\in X^2:x=rx'\}\,R_t(r)^2
 \le |X| E_t(A).
$$
Cauchy–Schwarz proves (2).

## Amplifying the energy at a prescribed center

Suppose $J$ indexes affine maps $g_j$ of nonzero slope such that
$g_j(A\cup\{t\})\subseteq Y$ and the $g_j(t)$ are pairwise distinct.
Write $h=|J|>0$, $s=|Y|$. Then
$$
            E_t(A)\ll m^2+\frac{s^4}{h^2}
                         \left(\log(2p)+\frac{s^2}p\right).         \tag{3}
$$
For $r\ne0,1$ each contributing pair gives $h$ distinct triples
$(g_j(t),g_j(a),g_j(a'))$ with ratio $r$. These triples determine
$j$ by the first entry and then recover both labels. If $N_Y(r)$
counts all ordered distinct triples in $Y$ with
$(x-y)/(x-z)=r$, we have $hR_t(r)\le N_Y(r)$. The diagonal $r=1$
contributes $m^2$ to $E_t(A)$.

The sum of squares of $N_Y$ counts ordered triples on affine graphs
of nonzero slope in $Y\times Y$. The equality is
[formalized here](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioAffine.lean).
It is bounded by the sum of cubed occupancies over graphs with
at least two hits. By [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2)
this is $O(s^4(\log(2p)+s^2/p))$, including $s>\sqrt p$.
Indeed ordered pairs of different hits determine the graph, so
occupancies up to $2(1+s^2/p)$ contribute $O(s^4(1+s^2/p))$.
For larger $l$, if $M$ graphs have at least $l$ hits, then
$lM/2\le3(s^2M)^{2/3}+s^2$, hence $M\ll s^4/l^3$ since $l\le s$.
Sum over dyadic ranges to finish (3).

## Deducing the power saving

In the multiplicative case orient the rectangle so that $m\ge n$,
interchanging sets and negating $t$ if necessary. This changes the
matrix only by transposition and an overall sign. In the additive
case keep the stated orientation. Delete $t$ from $A$ if present,
at a cost of at most $1/\sqrt m$ in normalized norm from a single
row. Write $A_0$ for the original set and retain $m$ for its size,
using $|A|\ge m/2$ after deletion.

Use $I=B^{-1}$, so $X=BB$ and $1\le K\le p^\kappa$.
Choose $k=\lceil1/(2\beta)\rceil$. For (3) take the following maps.

| Hypothesis | Index $j$ | $g_j(z)$ | $Y$ |
|---|---|---|---|
| Small product set and $t\ne0$ | $j\in A_0$ | $jz$ | $A_0A_0\cup tA_0$ |
| Small sumset | $j\in A_0$ | $j+z$ | $(A_0+A_0)\cup(t+A_0)$ |

In either case $h=m$ and $s\le2p^\kappa m$. Substituting (3)
in (2), for the remaining matrix we get
$$
 D_t(A,B)^{4k}\ll_k p^{(2k+3)\kappa}
       \left(\sqrt{\frac{p\log(2p)}{m^2 n}}+\frac1{\sqrt n}\right).
$$
Taking $\kappa=\min(\epsilon,\beta)/(8k+12)$ proves (1) and the
additive variant. In the multiplicative case the symmetric product
condition $mn\ge p^{2/3+\epsilon}$ suffices by $\max(m,n)\ge\sqrt{mn}$.

## Arbitrary first set and adaptive partners

Even with $A$ arbitrary, few centers can be bad in a quantitative
sense. Suppose $m\le\sqrt p$ and for each bad $t$ there are
$B_t,I_t\subseteq\mathbb F_p^\times$ with $|B_t|\ge n$,
$|I_t|^{2k}\ge p$, $|B_t/I_t|\le K|B_t|$ and $D_t(A,B_t)\ge d$.
There is a constant $C_k$ such that, if
$$
                     d^{8k}m^2 n\ge C_k K^{4k}p ,
$$
then the number of bad centers is
$$
             O_k\left(\frac{K^{6k}p^{3/2}\log(2p)}
                                {d^{12k}m^2 n}\right).              \tag{4}
$$
Here $0<d\le1$. The hypothesis allows deleting the row $t$ at
cost at most $d/2$, since $n\le p$ and $K\ge1$. For this argument
use the exact overlap sum in (2) before the last inequality.
For $X=B_t/I_t$ let $r$ be a ratio of two independent uniform
elements of $X$. Then
$$
   \mathbb E_r R_t(r)^2\gg_k d^{8k}K^{-4k}m^4/p
$$
using the rows other than $t$. The atom bound $1/|X|\le1/n$ shows
that $r=1$ costs at most $m^2/n$ and occupancies below two cost
at most one. Both are absorbed by choosing $C_k$ large.
Power means and the same atom bound show that the sum of cubed
occupancies over nonidentity maps $z\mapsto t+r(z-t)$ with at least
two hits is $\gg_k n d^{12k}K^{-6k}m^6/p^{3/2}$.
Distinct centers give disjoint families of such maps by uniqueness
of their fixed points. Sum and use the preceding incidence estimate
for $A$ to prove (4).

At a common multiplicative center there is no general bound of
the form (3) from multiplicative doubling alone. If $t=0$ and
$A$ is a subgroup then $E_0(A)=m^3$, since every ratio in $A$
occurs exactly $m$ times. This limits the proof. It does not
resolve the corresponding character sums or unrestricted Paley
discrepancy.
