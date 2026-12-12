# Exactly 35 lines at three agreements on sixteen sites

Let the evaluation domain be a coset of a multiplicative subgroup of
order 16, in characteristic zero or characteristic $p>2^{77}$. At every
positive interleaving width the largest list of affine linear messages
agreeing with one received word at **three or more sites** has size
$$
                  L(3)=35.
$$
This is a computer-assisted proof. The [four-anchor verifier](../../../scripts/probes/sixteen_lines/line_verify.py)
and the [four-star argument](line-stars.md) are parts of the proof. The
result has no Lean formalization here.

For the finite-field prize problem put $B=\lfloor |F|/2^{128}\rfloor$.
In the stated characteristic range the first failing closed ball at rate
$1/8$ has **14 errors for $35\le B\le119$**. At two agreements there are
at most $\binom{16}2=120$ messages, and the received word $x^2$ attains
this because no three of its points are collinear. At four agreements
each listed message uses at least six distinct pairs of sites, so
$L(4)\le20$. A [geometric estimate](#four-agreements-and-the-budget-boundary)
improves this to 16. The [six-crossing calculation](disjoint-lines.md)
subsequently gives $L(4)=10$, hence **first failure at 13 errors for
$10\le B\le34$**.

## Why count ordinary lines?

Scale the abscissae to $x_i=z^i$ for $i\in\mathbb Z/16$ and a primitive
sixteenth root $z$. This only changes the slopes. A pair of sites
determines a unique affine linear message. For a scalar centre $y$,
its exact support is a maximal collinear set of graph points
$(x_i,y_i)$. A four-point line therefore contributes just one listed
message. An **ordinary** line contains exactly two points.

The product construction gives 35. For $y(x)=x^2-1/x$, intersection
with $y=ax+b$ is given by
$$
                     x^3-ax^2-bx-1=0.
$$
Each triple of distinct sites of product one determines exactly such
a line, and no line has a fourth intersection. The sixteen product
classes have equal size since rotation multiplies the product by $z^3$.
Thus there are $\binom{16}3/16=35$ distinct listed lines.

A pair count alone permits 40. The extra information is local. At a
site on seven three-point lines there is only one ordinary neighbour.
Two such sites cannot be ordinary neighbours of each other. This makes
a putative list of 36 use every available pair in a prescribed way,
even when there are several four-point lines. The rest of the proof
excludes the two possible kinds of incidence pattern.

## Preserving the complete incidence pattern

For a triple $S=(a,b,c)$ let the row $R_S$ have entries
$$
                   (x_b-x_c,\ x_c-x_a,\ x_a-x_b)
$$
on those three columns and zero elsewhere. Its evaluation on $y$
vanishes precisely when the triple is collinear. Knowing all 560 such
tests determines every exact support of size at least two. Start with
any pair and append exactly those sites that give a vanishing triple.

The same criterion works with vector ordinates, requiring a zero
vector on each collinear triple. A linear functional on the ordinate
space preserves the entire pattern if it misses the hyperplane of
functionals killing each nonzero triple evaluation. Fewer than $|F|$
proper hyperplanes cannot cover a finite-dimensional vector space
over $F$. Over finite fields this follows by counting, and over an
infinite field the product of finitely many nonzero linear forms cannot
vanish everywhere. Conversely the scalar construction embeds into one
component, with zeros in the others. Thus the scalar and interleaved
extrema coincide.

### Uniform ranks

Every subfamily of the 560 rows has the same rank over
$\mathbb Q(\zeta_{16})$ and over every field in the theorem containing
a primitive sixteenth root, for any choice of that root.

Write $z=\zeta_{16}$ in characteristic zero. Divide each row by $1-z$.
The new rows are integral over $\mathbb Z$ since each nonzero entry
is a signed geometric sum. Their common denominator is invertible
upon specialization to any primitive sixteenth root.

For a pair of distinct sites the mean of $|x_i-x_j|^2$ over the eight
embeddings of $\mathbb Q(z)$ into $\mathbb C$ is two unless the pair
is antipodal, in which case it is four. Indeed
$\sum_{h=1,3,\ldots,15}z^{h(i-j)}$ vanishes unless $8\mid i-j$.
At most one pair in a triple is antipodal. Consequently the mean squared
Euclidean length of the original row is at most eight. By the
arithmetic-geometric mean inequality and $N(1-z)=2$,
$$
   \prod_{\sigma}\left\|\sigma\left(\frac{R_S}{1-z}\right)\right\|_2
                     \le \frac{8^4}{2}=2048.
$$
The verifier checks the sharp maximum independently by multiplying
the four conjugate squared lengths for $h=1,3,5,7$ in
$\mathbb Z[z]/(z^8+1)$.

All rows annihilate the two-dimensional code. A nonzero minor of
order $r$ thus has $r\le14$ and, by Hadamard's inequality applied at
each embedding, its determinant $D$ satisfies
$$
                     0<|N(D)|\le2048^{14}=2^{154}.
$$
If rank drops after reduction at a primitive root $u$ in characteristic
$p$, it also drops at $u^{-1}$. Indeed inverting the sites multiplies
the original entry in column $a$ by $-x_a/(x_ax_bx_c)$, and similarly
in the other two columns. This gives a row scaling and a common column
scaling, and the normalization adds only another nonzero scalar.

Choose a minor witnessing the original rank. Then $D$ vanishes at both
$u$ and $u^{-1}$. The integer matrix of multiplication by $D$ in the
basis $1,z,\ldots,z^7$ has determinant $N(D)$. Its reduction has two
independent left null vectors given by evaluation at these distinct
roots. This rank bound holds over $\mathbb F_p$ even when the roots
lie in an extension, since matrix rank is unchanged by field extension.
Thus $p^2\mid N(D)$, for instance by Smith normal form. This contradicts
$p>2^{77}$. Rank cannot increase since identically vanishing minors
remain zero.

### Pattern transfer

If $T$ is the set of vanishing rows for a centre,
every row outside $T$ raises the rank when appended to $T$. This
condition is sufficient too. In the kernel of $T$, avoid the at most
560 proper hyperplanes cut out by the other rows. The argument above
therefore transfers complete patterns in both directions. In particular
we may work in characteristic zero for the next argument and then in
the computational field
$$
                 P=2^{128}-159,\qquad z=5^{(P-1)/16}\pmod P.
$$
The [prime check](../../../scripts/probes/sixteen_cubics/heights.py)
factors $P-1$ completely, checks primality of its factors by trial
division and checks Lucas witnesses. For each prime power
$r^e\parallel P-1$ these witnesses force $r^e$ to divide the multiplicative group
order modulo every prime divisor of $P$. Hence $P$ is prime.
The check $z^8=-1$ certifies the required order.

All relabellings $i\mapsto ui+v$ modulo sixteen with $u$ odd preserve
realizability of a complete pattern. Translation scales the abscissae,
and multiplication by $u$ acts by Galois conjugacy on the row ranks in
characteristic zero. Transfer gives the assertion in the computational
field as well.

## Two matchings and the leaf obstruction

Subtract a line through anchors of abscissae $a,b$ so that both
ordinates become zero. Suppose a set of other sites with nonzero
ordinates carries two perfect matchings given by triple lines through
these anchors. For example, on a pair $x,x'$ matched through $a$,
$$
                     \frac{y_x}{x-a}=\frac{y_{x'}}{x'-a}.
$$
The union of the matchings consists of alternating even cycles.
Bipartition each cycle and collect the two sides in $U,V$. Multiplying
the slope identities across the two sides and cancelling the nonzero
ordinates gives
$$
             \prod_{x\in U}\frac{x-a}{x-b}
              =\prod_{x\in V}\frac{x-a}{x-b}.                 \tag{1}
$$

Say that a site is a leaf if it lies on seven exact three-point
lines. It has exactly one ordinary neighbour. If two leaves were
ordinary neighbours of each other, all fourteen remaining sites
would carry the two matchings above. Work in characteristic zero.
Write $v$ for the common product in (1) and $r=b/a$. The derivative
of $X^{16}-1$ at $a,b$ gives
$$
           v^2=\prod_{x\ne a,b}\frac{x-a}{x-b}
              =-\frac{a^{15}}{b^{15}}=-r.
$$
Conjugation multiplies each ratio by $r$. Since $|U|=7$,
$$
                   1=v\bar v=r^7 v^2=-r^8.
$$
Thus $-r$ is a primitive sixteenth root and $v$ has order 32. But
$v$ belongs to $\mathbb Q(\zeta_{16})$, of degree eight, whereas a
primitive 32nd root has degree sixteen. This proves that **no two
leaves are ordinary neighbours**.

## What equality would require

Let $t_j$ count lines with exactly $j$ sites, $e=t_2$, and
$L=\sum_{j\ge3}t_j$. Let $W$ be the sites on no line of size at
least four, $w=|W|$, and let $c$ of these sites have ordinary degree
at least three. All sites of $W$ have positive odd ordinary degree
because their triple lines each use two of the fifteen other sites.
The $w-c$ others are leaves, so they require distinct ordinary edges.
Hence
$$
                   2e\ge w+2c,\qquad e\ge w-c,
                   \qquad 4e\ge3w.
$$
Counting the 120 pairs and using $w+\sum_{j\ge4}jt_j\ge16$ gives
$$
\begin{aligned}
  4(120-3L)
    &=4e+\sum_{j\ge4}\left(4\binom j2-12\right)t_j\\
    &\ge 3w+\sum_{j\ge4}3j\,t_j\ge48 .
\end{aligned}
$$
In particular $L\le36$. Equality forces $t_j=0$ for $j\ge5$ and
all four-point lines to have disjoint supports. Equality in the degree
bounds forces ordinary degree zero outside $W$, ordinary degree three
at the $c$ sites and exactly one leaf on each ordinary edge. The ordinary
graph on $W$ is a disjoint union of three-leaf stars.

If there are no four-point lines then there are 36 triples and
exactly four stars. The [four-star exclusion](line-stars.md) handles
that case. If there is even one four-point line, each of its four
anchors pairs the twelve outside sites into exact triples, since that
anchor has no ordinary neighbour and lies on no second four-point line.

## Restricting the four anchors

In this section indices denote exponents. For anchors $a<b$, omit
two further indices $c,h$. On the remaining twelve sites check (1)
with $a,b$ there replaced by $x_a,x_b$. The verifier tests all
$\binom{16}2\binom{14}2$ choices. Put $r_i=(x_i-x_a)/(x_i-x_b)$.
For each of the $\binom{11}5=462$ balanced partitions, putting the
least remaining index in $U$ removes the symmetry of the sides.
The test is
$$
                    \left(\prod_{i\in U}r_i\right)^2
                        =\prod_{i\ne a,b,c,h}r_i .
$$
A nonsquare right side permits immediate rejection. The function
`allowed_pairs()` records the possible $c$ for each $(a,b,h)$. Exactly
496 keys have one choice, 608 have two, and the rest have none.
This is also the table used in the four-star exclusion. For two
leaves sharing ordinary neighbour $h$, omit $h$ and the third site
$c$ on their triple line. The same two matchings exist on the rest.

For a four-point line, all six anchor pairs must pass the test with
the other two points omitted. Of the 1,820 candidate supports the
sixteen passing supports are precisely
$$
               \{i,j,i+8,j+8\}\quad\text{with }i-j\text{ odd}.
$$
They form one orbit under the relabellings already proved valid.
We can take $Q=\{0,1,8,9\}$.

## Excluding four simultaneous matchings

Subtract the line on $Q$. Outside $Q$ all ordinates are nonzero,
and we scale to $y_2=1$. For every assigned exterior site $i$ and
each $q\in Q$, record the pair
$$
                   (q,v),\qquad v=y_i/(x_i-x_q).
$$
Every such pair must occur exactly twice when all ordinates have been
assigned. At a partial assignment let $S$ be those occurring once and
$T$ those occurring twice. A third occurrence is impossible.

For each unassigned site $j$ form the multiset
$$
                    \{v(x_j-x_q):(q,v)\in S\}.
$$
Its largest multiplicity is an upper bound on the number of current
singletons that site $j$ can complete, since $y_j$ has only one value.
If the sum of these **capacities** over unassigned sites is below $|S|$,
no completion is possible.

Otherwise take the least $(q,v)\in S$ in lexicographic order, using
the least nonnegative residues for slopes. Its partner must be an
unassigned $j$ with $y_j=v(x_j-x_q)$. Try every such $j$. Let $K$ be
the four pairs that it adds. Reject $K\cap T\ne\varnothing$, and
otherwise replace $S,T$ by $S\mathbin{\triangle}K,\ T\cup(S\cap K)$
using their old values. Each branch fixes another ordinate. Every
genuine solution follows at least one branch until $S$ is empty, even
if this happens before all sites are assigned.

The exhaustive check visits 3,082 states and never reaches an empty
$S$. The counts include the initial state and any state rejected by
the capacity bound.

| Assigned sites | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10–12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| States | 1 | 11 | 110 | 990 | 1,728 | 201 | 24 | 10 | 7 | 0 |

This excludes every case involving a four-point line. Together with
the four-star exclusion it rules out 36, proving the claimed maximum.

## Four agreements and the budget boundary

Here is a short independent bound for the preceding grid point.
By pattern transfer work over $\mathbb C$. Use the
[real projection for roots of unity](six-cubic-agreements.md#why-the-real-bound-applies-to-roots-of-unity),
choosing any unit complex number $a$ outside the sixteen sites. In
detail, transform
$$
    (x,y)\longmapsto
       \left(\mathrm i\frac{x+a}{x-a},\ \frac{y}{x-a}\right).
$$
This is projective, so it preserves collinearity, and the first
coordinates are distinct real numbers. Replace each transformed
ordinate $v$ by $\operatorname{Re}(\lambda v)$. Every triple determinant
is linear in the ordinates with real coefficients. Each nonzero
determinant excludes only one real line of complex choices for
$\lambda$, so we may preserve all incidences and nonincidences.

If all points are collinear there is just one listed line. Otherwise,
dualize the sixteen real projective points to great circles on the
unit sphere by taking the planes orthogonal to homogeneous point
vectors. Each line on $j\ge2$ points corresponds to two antipodal
vertices of degree $2j$. The arrangement is connected. Every face
has at least three sides. A two-sided face would be bounded by two
semicircles between antipodal vertices, and a third circle missing
these vertices would cut their interiors. Such a third circle exists
by noncollinearity.

With vertex and edge counts $V=2\sum t_j$, $E=2\sum jt_j$ and face
count $f$, Euler's formula and $3f\le2E$ imply
$3\le\sum_{j\ge2}(3-j)t_j$. Combining this with the pair count gives
$$
  120\ge 3+\sum_{j\ge4}\left(\binom j2+j-3\right)t_j
     \ge 3+7\sum_{j\ge4}t_j .
$$
This proves $L(4)\le16$. Together with $L(3)=35$ and $L(2)=120$
it gives the window at fourteen errors and the subinterval
$16\le B\le34$ at thirteen errors.

## Reproduction

From the repository root run

```sh
python3 -B scripts/probes/sixteen_lines/line_verify.py
```

The script checks the prime, row lengths, product witness, allowed
omissions, four-point supports and four simultaneous matchings. It
uses only Python's standard library and arithmetic helpers in the
repository. Complete the independent no-four-point-line case with the
[commands in the four-star proof](line-stars.md).
