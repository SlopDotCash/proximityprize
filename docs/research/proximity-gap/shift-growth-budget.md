# Counting locator powers from growth of the message space

At the smooth half-rate predecessor put
$$
 n=2^{30},\quad D=536870911,\quad A=549453955,\quad
 B=154095187621958656428822154526901524485 .
$$
Take a field of characteristic zero or $p>100n^2$ containing the grid.
Suppose $M>B$ distinct messages of degree at most $D$, at any positive
finite interleaving width, agree with one word at $A$ or more sites each.
Mark exactly $A$ hits per message. Suppose the affine dimensions of the
messages and monic complementary locators satisfy $r+s=134$.

**Theorem.** In the common parameter the locator degree is at least
$s+13$, and there are at least **159 active parameter values**. This
holds for every marking with the indicated dimension sum. At exactly
159 active values the only possible message dimensions are
$64,67,68,69,70,71$. More generally let $h$ be the height of the common
parameter, $L=\lceil(A-D)/h\rceil$, and use the intrinsic message and
locator degrees $d,c$. Write $k=d-r+1$ and $w=c-s$. The bounds are

| Surplus $L$ at least | Minimum $k$ | Minimum $w$ | Minimum active values |
|---:|---:|---:|---:|
| 4 | 7 | 13 | 159 |
| 5 | 10 | 18 | 167 |
| 6 | 12 | 21 | 175 |
| 7 | 14 | 24 | 182 |
| 8 | 16 | 27 | 190 |

The columns give separate necessary bounds. The last column keeps the
dependence between the two degrees at each split. The prior
[degree count](dense-grid-fibres.md#4-combined-dimension-134) gave 156
at surplus four, and the [quartic argument](quartic-locator-descent.md)
gave $w\ge11$. The dimension-134 case and the unrestricted first failure
remain open.

The proof uses the same shifts twice. A small product space for
the messages gives a direct list bound. If that space is large, then
relations on a shortened message space must have large degrees.
These degrees reduce the space available for powers of the locators.

## 1. One quotient word and the first count

[Field rigidity](pp26-fieldrigidity.md), the
[Schwarzian bound](schwarzian-fibres.md#6-application-to-the-list-predecessor)
and [common-agreement descent](common-agreement-quotient.md) give a
common parameter after scalar packing and translation, $55\le r,s\le79$,
$L\ge4$ and at least $d+c+L$ active values. Work over an algebraically
closed extension and keep $N_0=d+c+t+1$ of those values for any
$3\le t\le\min(7,L-1)$. On this grid there is a word $y$, distinct
translated messages $p_i$ in an $r$-dimensional space $U\subset P_d$
and nonzero locators $Q_i\in P_c$ spanning dimension $s+1$. Here
$P_j$ consists of polynomials of degree at most $j$. Wherever $Q_i$
is nonzero the message $p_i$ hits $y$. Some roots of $Q_i$ may be
outside the retained grid.

Write $UP_j$ for the span of all products and put
$$
       \nu=\dim UP_t-r-t,\qquad 0\le\nu\le k.
$$
The lower inequality follows by adding successive shifts of an element
of maximal degree, the upper by $UP_t\subseteq P_{d+t}$. At least
$t+1$ positions of $Q_i$ are nonzero with $y\ne p_j$ for $i\ne j$,
since $p_i-p_j$ has at most $d$ roots. Thus the spaces
$(y-p_j)P_t$ of error products have dimension $t+1$ each and meet
the crossing requirement with the locator lines. Their common ambient
space has dimension at most $\dim UP_t+t+1$. By
[subspace separation](shared-locator-rank.md#restriction-to-whole-subspaces),
$$
 M\binom{s+t}{t}\ \le\ \binom{134+2t+\nu}{s}.             \tag{1}
$$
Let $K$ be the first nonnegative integer for which the right hand side
with $\nu=K$ exceeds $B\binom{s+t}t$. Then $k\ge\nu\ge K$.

## 2. Keep a whole symmetric power on each label

For $a\ge0,b\ge1$, let $W_{a,b}(U,P_m)$ consist of polynomials in
$a$ message variables $X_i$ and $b$ locator variables $T_j$,
symmetric separately, with each slot in the specified space and
vanishing on every diagonal $X_i=T_j$. Symmetric tensors here mean
invariants, with bases given by orbit sums over distinct permutations.

With $m=c+t$ we have
$$
 M\binom{b+t}{t}\ \le\ \sum_{a\ge0}\dim W_{a,b}(U,P_m).     \tag{2}
$$
Indeed, on each label take the symmetric tensors of order $b$ of
$Q_iP_t$. Each space has dimension $\binom{b+t}t$. From their direct
sum map $(F_i)_i$ to
$$
                 \sum_i F_i(T_1,\ldots,T_b)\prod_{j=1}^a p_i(X_j).
$$
Intersect the kernels successively, starting with the whole direct
sum at degree zero. On the kernel of all preceding maps, the new image
lies in $W_{a,b}$. On a diagonal the factor $p_i(T_j)$ acts on the
$j$-th slot by the **same linear map** for every label, multiplication
by the interpolant of $y$ modulo the grid vanisher. Indeed it sends
$Q_i f$ to $p_i Q_i f$ for every $f\in P_t$, since both agree on the
grid and $d+c+t<N_0$. The degree-$a-1$ tensor is zero. The final
intersection is zero because a linear functional taking distinct
values on the finitely many messages gives a Vandermonde system.
This proves (2), including the multiplier factor on the left.

## 3. Cut away the linear relations

Put $\delta=\dim UP_1-r$, so $1\le\delta\le r$, and
$$
                  J=\{f\in U:Xf\in U\}.
$$
The space $J$ has dimension $r-\delta$, by taking the kernel of
$f\mapsto Xf\bmod U$. Cut $U$ by evaluation at $r-\delta$ independent
generic points, obtaining $U_*$. The evaluations on $J$ are an
isomorphism, since each fresh generic point cuts any remaining
nonzero space by one. In particular $\dim U_*=\delta$, and no
nonzero $f\in U_*$ has $Xf\in U_*$. Moreover for every $j\ge0$
$$
      U_*P_j= UP_j\cap\ker E,\qquad
      \dim U_*P_j=\dim UP_j-(r-\delta),                      \tag{3}
$$
where $E$ is evaluation at those points.

For the reverse inclusion in (3), let $R$ interpolate the evaluations
in $J$. If $p\in UP_j$ then $p-REp\in U_*P_j$. At $j=0$ this follows
by subtraction. For a shift $Xp$ use
$$
   Xp-RE(Xp)=X(p-REp)+XREp-RE(Xp).
$$
The last difference lies in $U$ and vanishes on the cut points
since equal evaluations remain equal after a shift. This proves the
claim by induction and linearity. Interpolation also gives the dimension
formula. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ShiftShortening.lean)
proves these statements for a general linear shift and an interpolation
section with the stated properties.

For any polynomial space $C$ of dimension $u+1$ with basis $f_i$,
take the polynomial-vector relations $\sum_i f_i(T)v_i(T)=0$.
They are free of rank $u$ over the polynomial ring in $T$, as a
submodule of a free module over a principal ideal domain. Choose
a basis of relations minimizing the sum of the vector degrees
$m_1,\ldots,m_u$. The leading vectors are linearly independent.
Otherwise subtract polynomial multiples of the other vectors from a
vector of maximal degree in a dependence to reduce its degree. The
operation preserves the basis. Thus combinations have the predicted
maximum degree, and rank-nullity gives
$$
 \dim CP_j=(j+1)(u+1)-\sum_i\max(0,j+1-m_i)
           =u+1+j+\sum_i\min(j,m_i-1).                      \tag{4}
$$
Constant relations are impossible. A linear relation is precisely
a nonzero pair of elements of $C$ related by multiplication by $-X$.

Apply this to $C=U_*$. All $m_i\ge2$, and
$\sum_i\min(t,m_i-1)=\nu$ by (3) and (4). In particular
$\delta>1$ since $K>0$. If $\delta-1<10$ put $u=\delta-1$.
Otherwise put $u=10$ and cut down further to dimension eleven, still
with no linear relations. In both cases put $b=r-u$ and let $C$
be the result of $b-1$ fresh generic cuts on $U$. Its relation degrees
satisfy
$$
    m_i\ge2,\qquad u=10\quad\text{or}\quad
    \sum_i\min(t,m_i-1)\ge K.                               \tag{5}
$$
The cutoff ten only shortens the finite calculation.

## 4. Price each relation in the symmetric tensors

For $b=1$ and first space $C$, fixing the last variable $T$ makes
every message slot a relation on the basis of $C$. These relations
form a direct summand over the polynomial ring. The quotient is
isomorphic to the image ideal, which is free. In a basis adapted to
that summand the vanishing conditions in all slots require every
slot to lie in it. The symmetric tensors therefore have a basis of
orbit sums of the relation vectors, indexed by multiplicities
$\alpha\in\mathbb N^u$ with $|\alpha|=a$. The leading tensors are
independent, by the leading-vector property and the disjoint orbits
in a tensor basis. Consequently
$$
  \dim W_{a,1}(C,P_m)=
       \sum_{|\alpha|=a}\max(0,m+1-\alpha\cdot\mathbf m),       \tag{6}
$$
where $\mathbf m=(m_i)_i$. This also holds for $a=0$.

For more locator slots, evaluate one at an independent generic point.
By symmetry the kernel has every locator slot divisible by the
corresponding linear factor. Dividing these out preserves the
diagonal conditions. The image has every message slot cut by
evaluation there. Thus for $b>1$ and $U'$ the one-point cut,
$$
 \dim W_{a,b}(U,P_m)\le
 \dim W_{a,b}(U,P_{m-1})+\dim W_{a,b-1}(U',P_m).
$$
At $m=-1$ the space is zero. Summing in $m$ and using (6) after
$b-1$ such cuts gives
$$
 \dim W_{a,b}(U,P_m)\le
   \sum_{|\alpha|=a}\binom{b+m-\alpha\cdot\mathbf m}b .
$$
A term of charge greater than $m$ means zero. All branches reaching
(6) have the same relation degrees by (4), since ranks after a fixed
number of independent generic cuts are independent of the names of
the indeterminates. Combining with (2) proves the general estimate
$$
 M\binom{b+t}t\le
    [z^{c+t}]\,(1-z)^{-b-1}\prod_{i=1}^u(1-z^{m_i})^{-1}.      \tag{7}
$$

## 5. Finite certificates

Write $W_0$ for the desired lower bound on $w$ in a given row.
To exclude $w<W_0$, increase $c+t$ on the right of (7) to
$m=s+W_0-1+t$. Put $N=b+m$ and $x=m/N<1$. The term of charge $j\le m$
is bounded by $\binom N b x^j$ by comparing consecutive binomials.
Thus the right of (7) is at most
$$
                  \binom N b\prod_i(1-x^{m_i})^{-1}.          \tag{8}
$$
For $u=10$ lower all weights to two. Otherwise put $e_i=m_i-1$,
cap each at $t$, and decrease to a total $\max(K,u)$ keeping
$e_i\ge1$. This is possible by (5). The expression in (8) is largest
when as many $e_i$ as possible equal one or $t$, with at most one
intermediate entry. Moving one unit of excess from a smaller interior
entry to a larger one decreases the denominator, by direct multiplication.

For each row $(k_0,w_0,q_0)$ of the table use
$$
             W_0=\max(w_0,q_0-134-t-K).
$$
The tests run over $55\le r\le79$ and $1\le u\le10$, omitting only
$u<10$ with $tu<K$. Exactly one test needs (7) itself. At
$(t,r,u)=(4,70,3)$, $K=12$ forces all three weights to be at least
five. Here $b=67,m=85$, so use
$$
       \sum_{j=0}^{17}\binom{j+2}{2}\binom{152-5j}{67}.
$$
In every test the resulting bound is at most $B\binom{b+t}t$.
This proves $w\ge W_0$, and $d+c+t+1=134+t+k+w$ proves the last
column. For the six possible dimensions at 159, the verifier repeats
the comparison with successively higher $W_0$. When doing so, it uses
the exact coefficient for the extreme weights. This is valid also
for the coefficient. For two weights $a\le b'$ the change from
$(a,b')$ to $(a-1,b'+1)$ in the product of reciprocal factors has
numerator $(1-z)(z^{a-1}-z^{b'})$ over the four factors. The two
copies of $1-z$ divide out against $(1-z)^{-b-1}$ in (7) since
$b\ge1$. All remaining coefficients are nonnegative.

[ShiftGrowthBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/ShiftGrowthBudget.lean)
checks the geometric comparison, the two-weight transfer for (8), all
939 numerical tests, and the table implication from the two population
inequalities. [The independent verifier](../../../scripts/probes/probe_shift_growth_budget.py)
uses exact fractions and integer coefficient sums. It also compares the
mixed tensor estimate to 3,281 direct matrix computations on 564 small
polynomial subspaces, including positive characteristics dividing the
factorials. The six-dimension refinement, the tensor argument, the
polynomial relation basis and the application to the original list
remain written mathematics with the specified finite checks.

~~~sh
python3 -B scripts/probes/probe_shift_growth_budget.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ShiftShortening.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ShiftGrowthBudget.lean
~~~
