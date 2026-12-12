# A pole and a partially used fibre at half rate

Take a smooth multiplicative coset of order $n=2^{30}$ in a finite field of size $q$,
$k=n/2$, and any positive interleaving width. The first error count at which the list
exceeds $\lfloor q/2^{128}\rfloor$ satisfies the following upper bounds.
The proof combines a polynomial construction with the exact integer
[palette count](../../../scripts/probes/sponsor_ceilings/pole_palette.py).

| Field range | Difference vectors | Additional agreements $g$ | First failure at most |
|---|---:|---:|---:|
| $q<2^{256}$ | 61,317 | 34 | 524,287,967 |
| $q<2^{255}$ | 18,159 | 115 | 524,287,886 |
| BLS12-381 scalar field | 15,981 | 131 | 524,287,870 |

The [earlier construction](sponsor-regime-ceilings.md) used a 129-set of quotient roots,
a full fibre over 1, and part of the fibre over $-1$. Here the denominator has a zero
at 1. This costs that full fibre but permits a 130th quotient root, and the common
vanishing polynomial can use the pole fibre. All 254 quotient points other than
$1,-1$ are available. The second change is to select individual difference vectors
by their actual populations after imposing the cardinality constraint. Rounding their
costs first can pay for a large number of nearly empty classes.

## The locator constraints

Normalize the coset to the subgroup, put $h=2^{22}$ and choose a generator $\zeta$ of
$\mu_{256}$. For $T\subseteq\{1,\ldots,255\}\setminus\{128\}$ with $|T|=130$ put
$$
 L_T(Y)=\prod_{j\in T}(Y-\zeta^j),\qquad r_T=\sum_{j\in T}j\pmod {256}.
$$

The 127 nodes of a complete binary tree are the inverse pairs
$\{a,256-a\}$ with representatives $1\le a\le127$. Its root is 64, and node
$2b$ has children $b,128-b$ in that order. The leaves are the odd representatives.
Let $x_a$ count selected sites in node $a$. Require every root-to-leaf path to have
sum **7**. For each sibling pair record the signed difference
$d_{2b}=x_b-x_{128-b}$. Call the resulting vector $d$.

Define $U_a=(1-\zeta^a)(1-\zeta^{-a})$. The identities
$U_{2b}=U_b U_{128-b}$ and $U_a=U_{256-a}$ follow by multiplication. Thus
$$
 L_T(0)=\zeta^{r_T},\qquad
 L_T(1)^2=\zeta^{r_T}\prod_a U_a^{x_a}
         =\zeta^{r_T}\prod_{a\text{ odd}} U_a^7.
$$
The sign in the square vanishes because 130 is even. Each pair of sibling
leaves has equal occupancy, so $r_T$ is even. At most 128 choices of $r_T$
and two choices of $L_T(1)$ give at most **256** classes.

At $-1$ negating the roots exchanges every two sibling nodes and fixes the root.
The product of the roots is unchanged. The new path sums are known given $d$,
because the change at each nonroot node is its sibling's occupancy minus its own.
Thus in one of the 256 classes, for each $d$ the square of $L_T(-1)$ is fixed.
This gives at most two values even if some of the vectors coincide in the field.
All identities hold over the base field. No lifting of a nonvanishing assertion
from characteristic zero is used.

## Exact counting

Below a given node, exclude that node and tabulate the number of subsets with
common path sum $u$ and size $s$, for a specified vector of sibling differences.
For a leaf the table has one entry $(0,0)\mapsto1$. For a fixed parent difference
$d$ and child tables $A,B$, sum over $a,b\in\{0,1,2\}$ with $a-b=d$,
adding
$$
 \binom2a\binom2b A(u,s) B(v,t)
$$
to the entry $(u+a,s+t+a+b)$ whenever $u+a=v+b$. The choice factors count the
orientations of the two child pairs. Every subset has exactly one such decomposition.
At the top include the root occupancy $x$, weighting by $\binom2x$, and keep
$u+x=7$, $s+x=130$. The program groups identical tables with their multiplicity.
The child positions are ordered. Multiplicities multiply even when two child
tables agree. A running sum of absolute differences discards vectors outside
the chosen radius. None of those discarded subsets are needed.

Among vectors with $\sum |d_i|\le5$, the program obtains 8,213,445 nonempty
vectors in 11,306 population classes. Sort by decreasing population and take
the shortest initial segment with total $N>256B$, where $B$ is the largest
integer budget for the stated range. Ties can be broken arbitrarily.

| Budget | $N$ | Guaranteed list size $\lceil N/256\rceil$ |
|---|---:|---:|
| $2^{128}-1$ | 87112606077639998267872047239013005823736 | 340283617490781243233875184527394553999 |
| $2^{127}-1$ | 43556919749971017611979878806767308601976 | 170144217773324287546796401588934799227 |
| $\lfloor p_{\rm BLS}/2^{128}\rfloor$ | 39450243506692381201180188937362166646904 | 154102513698017114067110113036570963465 |

Select a largest class for $(r_T,L_T(1))$ within those vectors. The column on
the right follows by pigeonhole. For $K$ selected vectors the number of values
of $L_T(-1)$ in this class is at most $2K$.

## Why the radius cutoff suffices

For these three budgets the displayed $K$ is minimal **for the test
$N>256B$ using whole difference vectors**, at size 130 and common path sum 7.
The [tail verifier](../../../scripts/probes/sponsor_ceilings/pole_palette_tail.py)
checks all larger radii by bounding the population of any single omitted
vector. Group the tables by cost $\min(8,\sum |d_i|)$, starting at cost
zero on a leaf. For each pair of child costs $i,j$ and sibling difference
$d$, perform the same merge as above using the child upper bounds. For
each entry of the resulting table take the maximum over all such merges
with the same cost $\min(8,i+j+|d|)$. This works by induction because
every coefficient of the merge is nonnegative. Allowing a different
maximizing vector at each entry can only increase the bound.

After summing over the root occupancy the largest of the three bounds
at costs $6,7,\ge8$ is $372530555104058235897641154300542976$. It is
less than $451056028733598839546046378706117632$, the smallest selected
population across all three budgets. Thus the discarded vectors cannot
replace any of the largest $K$, and the largest $K-1$ do not suffice.

Both signs at $-1$ really can occur for every one of the 256 classes
even at $d=0$. Start with occupancy one everywhere, set nodes
$64,10,118$ to zero and nodes $32,96,5,123,59,69$ to two. This preserves
every path sum and gives size 130. Flipping a singleton from $a$ to
$256-a$ multiplies $L_T(1)$ by $\zeta^{128-a}$, its value at zero by
the square of that factor, and $L_T(-1)$ by $\zeta^{-a}$. Flip
$1,2,125$ together to preserve the class and switch the sign. Among
the other singletons the weights $128-a$ include $1,\ldots,24$ except
$3,5,10$. Their subset sums cover $0,\ldots,255$ since each successive
weight is at most one plus the sum of its predecessors. This example
rules out dropping a sign universally.

## Can choosing the signs separately improve the gain?

Fix size 130 and path sum 7. Allow a free choice of the common
$(r_T,L_T(1))$ and then any selection of individual labels $(d,L_T(-1))$,
charging each selected label for its own $g$ sites over $-1$.
**The maximum gains in this model are exactly 34, 115 and 131** at
the three budgets. The following upper bound includes all difference
vectors and does not assume that the signs occur equally often.

For one occupancy pattern, let $s$ be the number of singleton nodes.
Starting at the low endpoint of each, record every flip of $a$ by
$(128-a,1)$ in $\mathbf Z/256\times\mathbf Z/2$. The sum records
the change of $L_T(1)$ by a power of $\zeta$ and the additional
sign of the change of $L_T(-1)$. Thus fixing both values specifies
at most one sum. By character orthogonality each sum occurs at most
$$
                        2^s/512+2^{64}
$$
times. To prove the error bound, let $\omega$ be a complex primitive
256th root. At a nontrivial character $(b,c)$ the Fourier product
has absolute value
$$
       \prod_{a\text{ singleton}}|1+(-1)^c\omega^{b(128-a)}|.
$$
When $b=0$ the product vanishes unless $s=0$. Otherwise replace
every factor by its maximum with 1 and include every weight $1,\ldots,127$.
By reflection, the square of this bound is at most the product over
all 256 weights. The image of the character on the first coordinate
has even order. Its values, with multiplicity, pair into opposites.
For $|z|=1$ we have
$\max(1,|1+z|)\max(1,|1-z|)\le2$, by $|1-z^2|\le2$ when both
factors exceed 1. Thus the original product is at most $2^{64}$.
The Fourier inversion uses only the abstract finite group.

The same tail recurrence with every orientation multiplicity replaced
by 1 bounds the number of occupancy patterns per vector by
$A=159868837758$. Consequently one label for a vector of population
$w$ serves at most $w/512+A\,2^{64}$ words. Duplicate every vector's
population to account for its two signs. The top $2K$ entries sum to
$2N$ and the smallest among them is $w_*$, the last selected
population. For gain $g+1$ at most $J=\lfloor 2^{22}/(g+1)\rfloor<2K$
labels fit. The [verifier](../../../scripts/probes/sponsor_ceilings/pole_palette_tail.py)
checks in each case that
$$
       \left\lfloor\frac{2N-(2K-J)w_*}{512}\right\rfloor
                  + J A\,2^{64}\le B .
$$

In characteristic zero, different $d$ give different physical
values of $L_T(-1)$ within one class. Indeed equality of their squares
forces the same transformed leaf sums by
[primitive chord independence](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPrimitiveChords.lean).
At each parent the mean of the transformed sums on the left leaves
minus that on the right leaves is $-2d_{\rm parent}$. Ancestor
contributions coincide and lower sibling changes cancel in pairs.
Thus the vector can be recovered. In finite fields, two distinct
vectors may coincide in value. This optimality statement leaves
such savings open, as well as other path sums or a different use
of the available sites.

## A single centre

Fix a locator $R$ from the selected class and let
$$
 Q_T(Y)=\frac{R(Y)-L_T(Y)}{Y(Y-1)}.
$$
The common values at 0 and 1 give divisibility. The two leading terms cancel,
so $\deg Q_T\le127$. Let $H$ be the monic locator of any $h-1$ points of
$\mu_n$ above $1$ under $X\mapsto X^h$. The candidate polynomials
$P_T(X)=H(X)Q_T(X^h)$ have degree at most $128h-1=k-1$.

For $y=x^h$ outside $\{1,-1\}$ prescribe the received value
$H(x)R(y)/(y(y-1))$. The matching ordinary fibres are exactly those in $T$,
so all listed words are distinct. On $y=1$ prescribe zero, giving $h-1$
common agreements. For each of the at most $2K$ different values $v=L_T(-1)$
allocate $g=\lfloor h/(2K)\rfloor$ disjoint sites over $-1$ and on them
prescribe $H(x)(R(-1)-v)/2$. The characteristic is odd since the field
contains a root of order 256. Every word has at least $130h+(h-1)+g$
agreements. Subtracting from $256h$ gives $125h+1-g$ as claimed.

Multiplying the input by the inverse coset representative preserves the degree
bound and the agreement counts. Repeating the row gives the result at every
positive width. No matching list upper bound is known at the preceding error
counts. The construction improves a failure certificate only.

## Verification scope

[The Lean construction](../../../ArkLib/Research/ProximityGap/Frontier/PolePalette.lean)
proves polynomial divisibility and the degree bound, constructs the common
centre, and proves injectivity and the agreement count for an arbitrary
input family and a palette satisfying the displayed constraints.
It assumes the fibre data and the locator conditions. The counting
argument, construction of these inputs and passage to the prize statement
are written proofs. As an independent test the main script evaluates
all 1,001 size-ten supports on the fourteen ordinary quotient sites at
length 256 in each of $\mathbf F_{257},\mathbf F_{12289}$ and the BLS
scalar field. It checks distinctness within each class and checks the
agreement inequality word by word.

## Changing the size and path sum

One could reserve extra sites for the common vanishing factor to
change the distribution at the remaining anchor. Take size
$s\in\{128,129,130\}$ and reserve $130-s$ of the two quotient sites
$\pm\zeta^{64}$ in addition to $1$. Omit the reserved sites from $T$.
The root orientation weights for occupancies zero, one and two become
$(1,0,0)$, $(1,1,0)$ and $(1,2,1)$ respectively. The common path sum
can now be chosen afresh. The signs in the formulas for $L_T(0)$ and
$L_T(1)^2$ both acquire the factor $(-1)^s$. For each fixed size and
path sum there are still at most 256 classes and two values per
difference vector within each class.

The degree of $Q_T$ is at most $s-3$. Use $(131-s)h-1$ zeros of $H$
over the reserved sites including $1$, and prescribe zero there.
This leaves one unused position on those fibres. The degree bound is
$(s-3)h+(131-s)h-1=k-1$. On the ordinary and reserved fibres we get
$sh+(131-s)h-1=131h-1$ agreements, before the gain at $-1$.

The [variant verifier](../../../scripts/probes/sponsor_ceilings/pole_palette_variants.py)
computes the gains $g$ below. The three entries use the three budgets
at the top of this note, in order. A zero indicates that the population
within cost five does not pass the test $N>256B$.

| Size | Path sum 6 | Path sum 7 | Path sum 8 |
|---|---|---|---|
| 128 | 10, 27, 31 | 0, 7, 8 | 0, 0, 0 |
| 129 | 6, 31, 43 | 11, 29, 34 | 0, 7, 8 |
| 130 | 7, 20, 23 | 34, 115, 131 | 15, 51, 60 |

None improves the original choice within this search. This test charges
two labels per whole vector. The tail estimate for size 130 and sum
seven above has not been extended to the other eight entries.
