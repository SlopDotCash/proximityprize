# Exact smooth MCA cutoffs at budget fifteen

Let $B=\lfloor q/2^{128}\rfloor=15$. On every supplied smooth
domain of dyadic length $n\ge16$, at every positive width, the first
failing **integer** error counts are as follows.

| Length | Half | Quarter | Eighth | Sixteenth |
|---|---:|---:|---:|---:|
| 16 | 5 | 7 | 7 | 11 |
| 32 | 8 | 12 | 14 | 15 |
| At least 64 | 15 | 15 | 15 | 15 |

This is a written proof with an
[integer verifier](../../../scripts/probes/probe_mca_budget_fifteen.py).
It complements the [classification through budget nine](sixteen-mca-cubics.md#extending-the-budget-range).

## All intermediate budgets

The [eleven-scalar exclusion](mca-eleven.md) settles the missing
half-rate case. For $10\le B\le15$, the complete table of first
failing counts is

| Length | Half | Quarter | Eighth | Sixteenth |
|---|---:|---:|---:|---:|
| 16 | 5 | 6 if $B\le13$, else 7 | 7 | 9 if $B=10$, 10 if $11\le B\le13$, else 11 |
| 32 | 8 | $\min(B,12)$ | $\min(B,14)$ | $B$ |
| At least 64 | $B$ | $B$ | $B$ | $B$ |

At length 16 and half rate, exactly ten bad scalars are possible at
four errors for $10\le B\le14$. The upper bound of fifteen suffices
when $B=15$. The construction below works in all of these cases.
The [constant-code counts](sixteen-mca-constants.md) at eight through
eleven errors are 10, 11, 14 and 18. At rates below half with $k\ge2$,
the [apolar endpoint theorem](apolar-unique-range-all-rates.md#exact-endpoint-for-rates-through-one-third)
gives $M_e=e+1$ before $a=(n-k)/2$ and $M_a=2a+2$.
Only $n=16,k=4,B\ge14$ needs the additional construction at $a+1$ below.
At length 32 and half rate $M_7\le9$ and $M_8\ge18$.
At length 64 and half rate the uniform apolar bound is at most $e+1$
for $e\le14$. Indeed for $e\le10$ use $3e\le32$, and at $11,12,13,14$
the second term in the maximum is $6,6,6,9$ respectively. At larger
lengths use the three-support bound. The usual spike gives $B+1$ labels
at $B$ errors whenever the table uses a pre-endpoint value $B$.

Together with the [earlier table](sixteen-mca-cubics.md#extending-the-budget-range)
this classifies every budget through fifteen on all supplied dyadic
domains of length at least sixteen, at every positive width. A positive
first failure $e$ means that the real good radii stop strictly below
$e/n$. When $B=0$, already radius zero fails.

## Four heads valid in every admissible characteristic

The [four-head census](../../../scripts/probes/probe_successor_four_head_census.cpp)
suggests an attack at length 16. One needs four degree-six polynomials
that each fit ten assigned values, with every site missed by some
polynomial. The useful feature of this example is that the polynomials
are even. On the eight squares the equality tests then involve only
cubics. This allows us to certify the same assignment over every field
containing a primitive sixteenth root.

Scale to the subgroup, let $z$ have order 16, put $w=z^2$ and write
$x_j=z^j$. For $I\subseteq\{0,\ldots,7\}$ let
$G_I(Y)=\prod_{i\in I}(Y-w^i)$. Use
$$
 I_0=\{0,1,2\},\qquad I_1=\{2,3,7\},\qquad I_2=\{0,1,3\}.
$$
Take $f_i(X)=G_{I_i}(X^2)/G_{I_i}(w^5)$ for $i<3$ and $f_3=0$.
All denominators are nonzero. The equality sets for $f_i(x_j)=f_l(x_j)$
are exactly the following residues of $j$ modulo eight.

| Pair | Residues |
|---|---|
| 01 | 2, 5, 6 |
| 02 | 0, 1, 5 |
| 03 | 0, 1, 2 |
| 12 | 3, 4, 5 |
| 13 | 2, 3, 7 |
| 23 | 0, 1, 3 |

The common zeros and normalization give all entries except 6 for
pair 01 and 4 for pair 12. For
$E(A,B;i,j)=G_A(w^i)G_B(w^j)-G_A(w^j)G_B(w^i)$, expanding modulo
$w^8-1$ gives
$$
\begin{aligned}
 E(\{0,1\},\{3,7\};5,6)&=2(1+w-w^2-w^3)(1+w^4),\\
 E(\{2,7\},\{0,1\};4,5)&=0.
\end{aligned}
$$
These are the two missing cross products after removing the common
factor of the corresponding cubics. Both vanish because $w^4=-1$.
Each difference of normalized cubics is nonzero and has at most
three roots, proving exactness even after reduction.

Use
$$
 (a_0,\ldots,a_{15})=(0,0,0,1,0,0,0,1,0,0,0,1,1,0,2,1),
 \qquad y_j=f_{a_j}(x_j).
$$
By the table, each $C_i=\{j:y_j=f_i(x_j)\}$ has ten sites and their
intersection is empty. Receive $(x_j y_j,y_j)$. For each $j$ choose
$i$ with $j\notin C_i$. At scalar $-x_j$ the message $(X-x_j)f_i$
of degree at most seven agrees on $C_i\cup\{j\}$. A joint explanation
would equal $(Xf_i,f_i)$ on ten sites and hence identically. It
fails at $j$. Thus all sixteen scalars are bad at five errors.

## Safety and the other entries

Use the [apolar bound](apolar-unique-range-all-rates.md) for $2e\le n-k$,
$$
 M_e\le\max\left(e+1,\left(1+\left\lfloor\frac{n-e}{n-k+1-e}\right\rfloor\right)
              \left(1+\left\lfloor\frac{e}{n-k+1-2e}\right\rfloor\right)\right).
$$
At length 16 it gives 15, 14 and 7 respectively at
$(k,e)=(8,4),(4,6),(2,6)$. At seven errors for $k=4,2$, receive
$(0,0)$ on one half and $(x,1)$ on the other. Use the opposite
head at $-x$ to get nine agreements, with joint explanation
impossible by uniqueness on eight sites. For dimension one the
[constant classification](sixteen-mca-constants.md) gives 14 and
18 labels at ten and eleven errors respectively.

At length 32 put $a=(32-k)/2$. Substitution gives at most 15 at
$a-1$. At $a$ use a core of $k-2$ sites with vanisher $g$ and two
groups of size $a+1$. Receive zero on the core and first group and
$(xg(x),g(x))$ on the second group. The two heads have degree below
$k$ and agree jointly on the core. At $-x$ for each group site,
the opposite head gives one extra agreement. Its original core and
group already have at least $k$ sites, so a joint explanation is
impossible. This gives $2(a+1)>15$ bad labels.

At length 64 and half rate the apolar comparison at fourteen errors
gives 15. At every lower rate there, and every rate from length 128
onward, $3\cdot14\le n-k$, so the three-support bound gives 15.
The spike on sixteen sites gives sixteen bad scalars at fifteen
errors. Apply interleaving stability to all the scalar conclusions.
