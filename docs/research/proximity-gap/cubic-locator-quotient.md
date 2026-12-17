# Cubic multipliers on a locator quotient

At $n=2^{30}$, $D=2^{29}-1$ and $A=549453955$, put
$$
 B=\lfloor p_{\rm BLS}/2^{128}\rfloor
  =154095187621958656428822154526901524485 .
$$

**Theorem (written proof).** Over a field of characteristic zero or
greater than $n$, on an arbitrary injective grid, let more than $B$
distinct polynomial messages of degree at most $D$ agree with the same
word at $A$ or more sites each. Mark exactly $A$ agreements per message.
Let $r,s$ be the affine dimensions of the messages and the monic
complementary locators. When $r+s=133$, the intrinsic degree $c$ of
the locator series satisfies
$$
 c\ge s+9,\qquad
 c\ge s+10\ \text{if }r\le64,\qquad
 c\ge s+11\ \text{if }r\le62.                         \tag{1}
$$
This holds for every marking and every positive finite width. At
$(r,s)=(66,67)$ the necessary degree rises from 74 to **76**.
For the $j$-th product of the original locator series $V$, the
[hyperplane argument](pp26-castelnuovo.md) now gives
$\dim V^j\ge(s+9)j-8$ for $j\ge1$.

There are two ideas. Use a basis of evaluation functionals as a fixed
set of positions. Small subsets that can all be omitted give a triangular
family of independent products. If too few triples can be omitted,
several large polynomial subspaces may occur. Quotienting by the
message space turns each of them into at most a line. The exceptional
sets can then be counted together, by gluing two local interpolants
on their union.

## 1. The fixed grid for the argument

Use the [locator quotient](pp26-maximal-support.md#1-a-quotient-using-only-the-locator-parameter)
and the [dimension range](pp26-sandwich.md). Thus $61\le r\le72$.
We may work over an infinite extension. There is a grid $\Omega$ of
$q$ parameter values, a common word $y$ and distinct scalar polynomials
$p_i$ with
$$
 d=q-c-2,\quad \deg p_i\le d,\qquad
 Q_i\subseteq\Omega,\quad |Q_i|=d+2,\qquad p_i|_{Q_i}=y|_{Q_i}.
$$
Here $Q_i$ denotes a **set of marked hits**. The complementary monic
polynomials $L_i$ have degree $c$ and span dimension $s+1$. The affine
span of the $p_i$ has dimension at most $r$. A larger set of true
agreements is allowed. No unmarked site is assumed to be an error.

We will use the following price repeatedly. If a subfamily has all its
differences in $F\cdot K[X]_{\le k}$ for a common polynomial $F$, then
its size $m$ satisfies
$$
                     m(s+1)\le {s+k+3\choose s}.                \tag{2}
$$
Indeed form the planes spanned by $y-p_i$ and $X(y-p_i)$ on the grid.
They lie in dimension at most $k+2+2$ from the multiplied differences
and one reference plane. On another member's marked set a nonzero
difference has at least two nonzero evaluations, so every nonzero
vector in a plane meets every other locator. Apply
[separation of subspaces](shared-locator-rank.md#restriction-to-whole-subspaces)
with the locators as lines, using the original ambient dimension $s+1$
even for a subfamily. A singleton satisfies (2) directly.

If $d+1<r$, (2) applies to the entire list with $k=r$ and gives the
fixed-population bound below at $a=0$. Otherwise enlarge the difference
space to a space $U\subseteq P=K[X]_{\le d}$ of dimension $r$.
This enlargement is purely linear. The labels and grid stay unchanged.

## 2. A family of products distinguished by omitted positions

On a marked set $Q_i$, evaluation of $U$ has rank $r$ even after
deleting any single site. Write $D_i$ for a matrix whose row space
is the orthogonal complement of that evaluation code. For a subset
$S\subseteq Q_i$, the following quantity is its column nullity:
$$
 k(S)=|S|-\operatorname{rank}D_i[S]
     =\dim\{f\in U:f|_{Q_i\setminus S}=0\}.                    \tag{3}
$$
In particular all the columns are nonzero. Choose $r$ sites $R\subset Q_i$
that give an evaluation basis of $U$.

For every subset $S\subseteq R$ with $|S|\le3$ independent in $D_i$,
the evaluations outside $S$ still span by (3). Extend $R\setminus S$
to an evaluation basis $B_S\subseteq Q_i\setminus S$. Take the product
of its $r$ coordinate functions on the space of polynomials of degree
at most $c+3$. On
$$
                    P_j=L_j\cdot K[X]_{\le3}
$$
this product vanishes for $j\ne i$, since some basis coordinate detects
$p_j-p_i$ and hence is a zero of $L_j$. On $P_i$ it is a nonzero
scalar times the product of the evaluations of the cubic multiplier.

These products are independent on $P_i$. For each $S$, restrict to
multipliers vanishing on $S$. The product indexed by $S$ is nonzero
there, as witnessed by the vanisher of $S$ itself. Every product
indexed by $S'$ with $S\not\subseteq S'$ vanishes there, since
$R\setminus S'\subseteq B_{S'}$. Descending in $|S|$ proves independence.
The argument works in any order in place of three. It requires neither
a generic matroid nor a formula for the full span of basis products.

Suppose that **every** subset of $Q_i$ of column rank at most two
has size at most $H<r$. Write $x$ for the largest parallel class
size on $R$. There are at least two classes, $x\le H-1$, and any two
sizes sum to at most $H$. The sum of the squares of the sizes is at most
$$
            \max\{\lfloor rH/2\rfloor,(H-1)^2+r-H+1\}.
$$
For $x\le H/2$ use size times $H/2$ in each class. Otherwise use
$x^2+(r-x)(H-x)$ and convexity on $[H/2,H-1]$. Thus, putting
$$
 \begin{split}
 P_2&=r^2-\max\{\lfloor rH/2\rfloor,(H-1)^2+r-H+1\},\\
 J(r,H)&=1+r+\lfloor P_2/2\rfloor+\lfloor P_2(r-H)/6\rfloor,
 \end{split}
$$
there are at least $P_2$ ordered independent pairs. Each extends to
a triple in at least $r-H$ ways. The products therefore supply at
least $J(r,H)$ dimensions at this label. Across all labels satisfying
this condition the different products are independent by restriction.
For their population $m_{\rm rest}$ we obtain
$$
                  m_{\rm rest} J(r,H)\le {r+c+3\choose r}.      \tag{4}
$$

## 3. The large sets of rank at most two

For $T\subseteq Q_i$ let $W(T)\subseteq P$ be the full space of
polynomials vanishing on $T$. Write $k_T=\dim(U\cap W(T))$, and
$b_T$ for the dimension of the image of $W(T)$ in $P/U$. For
$S=Q_i\setminus T\ne\varnothing$, (3) and
$\dim W(T)=|S|-1$ give
$$
                 k_T=k(S),\qquad b_T=\operatorname{rank}D_i[S]-1.
$$
Both $k_T$ and $b_T$ depend only on $T$. Consider all sets $T$ lying
in some $Q_i$ with $b_T\le1$. If their maximum $k_T$ is at most
$2r/3$, take $a=\lfloor r/3\rfloor$ and charge all labels to (4).
Otherwise write that maximum as $k_0=r-a$. In either case use
$$
           0\le 3a\le r,\qquad H=\lfloor(r+a)/2\rfloor+2.    \tag{5}
$$
In the first case $H=\lfloor2r/3\rfloor+2$. In the second call a set
**large** if it is among the sets just considered and $2k_T>r+a$.
Call a label fixed if its $Q_i$ contains a large set. All other
labels qualify for (4), since $|S|\le k_T+2$ on every rank-at-most-two
set. It remains to show
$$
              m_{\rm fixed}(s+1)\le(a+1){136-a\choose s}.      \tag{6}
$$

In the second case take the family of inclusion-minimal large sets.
One of them, $T_0$, has $k_{T_0}=k_0$, by shrinking a maximizer.
Any family of labels with $T$ among their marked sites has differences
in $W(T)$, which is a fixed vanisher times polynomials of degree at
most $k_T+b_T-1\le r-a$. Its population is bounded by (2).
In particular a single minimal set suffices for (6).

For distinct minimal sets $T,T'$, their two subspaces in $U$ have
dimensions summing to more than $r$. Hence $W(T\cup T')\ne0$, so
$|T\cup T'|\le d$ and the ordinary dimension formula gives
$$
                 W(T)+W(T')=W(T\cap T').
$$
If their images in $P/U$ together spanned dimension at most one,
the intersection $T\cap T'$ would be large, contradicting minimality.
Consequently their images are distinct lines and $W(T\cup T')\subset U$.

All pairwise unions are the same set $C$. Indeed for any two other
minimal sets $T_1,T_2$ we have $k_0+k_{T_1}+k_{T_2}>2r$.
Thus the triple intersection of the three subspaces in $U$ is
nonzero. For any permutation $(i,j,l)$ of $(0,1,2)$, applying the
dimension formula to $T_i\cup T_j$ and $T_l$ shows that
$W((T_i\cup T_j)\cap T_l)$ has image of dimension at most one,
because $W(T_i\cup T_j)\subset U$. Minimality gives
$T_l\subseteq T_i\cup T_j$. This proves the union assertion, also
when there are only two sets.

## 4. Counting the fixed labels once

Now $W(C)\subseteq U$ and the nonempty sets $E_T=C\setminus T$ are
pairwise disjoint. Put $w=\dim W(C)$ and $\beta=r-w$. The image $A$
of $U$ on $C$ has dimension $\beta$. Its subspace supported in $E_T$
has dimension $\delta_T=k_T-w$, since this is the image of
$U\cap W(T)$. In particular $\delta_{T_0}=\beta-a$.

In fact the received values on $C$ can be interpolated by a member of
the translate of $U$ containing all messages. Choose two minimal sets $T,T'$ and
corresponding messages $p,p'$. Their difference vanishes on $T\cap T'$.
Write $p-p'=f+f'$ in $W(T)+W(T')$. In $P/U$ the two summands lie
on distinct lines and sum to zero. Hence $f,f'\in U$ and
$p-f=p'+f'$ interpolates $y$ on $T\cup T'=C$.

Subtract that interpolant on $C$. The residuals of the messages
marked on $T$ now lie in the $\delta_T$-dimensional subspace of
$A$ supported in $E_T$. If $\delta_T=0$ they agree on all of $C$.
Count these labels with the $T_0$ population by their actual hits,
even if their markings differ. The other subspaces are disjoint
summands. After the $\beta-a$ dimensions for $T_0$ there is room
for at most $a$ more positive-dimensional subspaces.

Thus at most $a+1$ applications of (2) suffice. Counting a label
twice in these upper estimates is harmless. This proves (6). The
argument keeps the affine offset of the received values, even when
individual marks omit other true hits.

## 5. Exact verification and scope

In (4) take $c=s+8$, or $s+9$ for $r\le64$, or $s+10$ for $r\le62$.
Smaller values only decrease the numerator. The largest combined
integer bound from (4) and (6) over the twelve splits and the allowed
$a$ is
$$
         150334559236740881313530621764097805032 < B,
$$
at $(r,a)=(64,0)$. This proves (1). The full-budget application
uses the quotient and the written linear algebra above.

There is a useful strengthening in the normalized parameter. Let
$\mathcal V$ be the span of the residual locators as degree-$c$ forms.
In (4) the actual linear span of all $P_i$ has dimension
$w=\dim(\mathcal V\cdot K[X]_{\le3})$, so the numerator can be replaced
by $\binom{r+w-1}r$. The proof of (4) uses no upper bound on $c$. Neither do the fixed-population estimates. Consequently
$$
              w\ge s+13,
$$
with one extra dimension when $r\le64$ and two when $r\le62$.
Indeed $w\le s+12$ would yield the same comparison as $c\le s+8$.
This conclusion also holds for the original series multiplied by the
cubic forms in its parameter, since clearing denominators and fixed
factors preserves dimension.

## 6. Reproduction

[The Lean module](../../../ArkLib/Research/ProximityGap/Frontier/CubicLocatorQuotient.lean)
proves the triangular independence criterion, the forcing and triple
intersection lemmas, the gluing implication and the uniform population
comparison from (4) and (6). The fixed-grid application and derivation
of those two inequalities remain written. [The exact verifier](../../../scripts/probes/probe_cubic_locator_quotient.py)
checks the 274 arithmetic cells, the parallel-class estimates, affine
gluing and triangular products on small grids, including instances with
more than one marking. These tests do not supply the universal hypotheses.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicLocatorQuotient.lean
python3 -B scripts/probes/probe_cubic_locator_quotient.py
~~~

The comparison at $r=67$ with $c=s+9$ can exceed $B$. This limitation
of the upper estimate does not imply existence of a corresponding list.
The argument by itself leaves larger degrees, larger dimension sums
and the unrestricted first failure open.
