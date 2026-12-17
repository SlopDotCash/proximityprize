# Five cubics on thirty-two roots at list budget four

**Computer-assisted theorem.** Let $F$ be a field of characteristic zero
or prime characteristic $p>2^{104}$, containing a primitive thirty-second
root of unity. On every nonzero coset of $\mu_{32}$, for the Reed–Solomon
code of dimension four, every closed ball of twenty errors contains at most
four words. A ball of twenty-one errors contains five distinct words.
Both assertions hold at every positive finite interleaving width, with
joint column agreement. Consequently the first failing integer for list
budget **four**, rate **$1/8$** and length **32** is **21**. The operational
supremum is **$21/32$**, excluded.

The lower construction actually works in every characteristic admitting
this subgroup. The upper bound is a written completeness and characteristic
transfer proof with an exhaustive standard-library Python checker. It is
**not kernel-checked**.

The existing [length-32 cubic result](mu32-list-threshold-large-characteristic.md#dimension-four-at-the-same-length)
settles budget three, whose first failure is twenty errors, and supplies
four words at twelve agreements. Pair counting alone permits five at that
agreement count. The new exclusion of five, together with the new five-word
eleven-agreement certificate, settles the adjacent budget-four integer.
In particular the maximum at twelve agreements is exactly four.
The designated length-$2^{30}$ list thresholds remain open.

## A concrete sponsor input

Take
$$
 p=(2^{65}+94)2^{65}+1
  =1361129467683753857321486315584468549633,
 \qquad z=514396923735585674686581568049091160487.
$$
The checker certifies primality and verifies $z^{16}=-1$ and $z^{32}=1$.
It also checks $p>2^{104}$, $p<2^{256}$ and
$\lfloor p/2^{128}\rfloor=4$. Thus this literal prime field, on every
coset of the displayed subgroup and at every positive width, has first
list failure **21** at tolerance $2^{-128}$.

For the primality certificate put $D=3\cdot2^{65}$. The checker verifies
$D\mid p-1$, $D^2>p$,
$$
 5^{p-1}\equiv1\pmod p,\qquad
 \gcd(5^{(p-1)/q}-1,p)=1\quad(q=2,3).
$$
For any prime divisor $r$ of $p$, these conditions force the order of
5 modulo $r$ to contain the entire 2-part and 3-part of $p-1$.
Hence $D\mid r-1$, so $r>\sqrt p$. A composite $p$ has a prime
factor at most $\sqrt p$, a contradiction. This is a deterministic
certificate.

## Two units of slack force a small search

Suppose five distinct cubics $P_0,\ldots,P_4$ each have at least twelve
agreements with one received word. At site $x$, partition the five heads
by equal value. Let $M_x$ be the largest block size and $E_x$ the
number of equal unordered pairs. Define the local penalty
$$
 c_x=E_x-(M_x-1)\ge0.
$$
Let $r_{ij}$ be the number of domain roots of $P_i-P_j$ and put
$$
 d=\sum_{i<j}(3-r_{ij}),\qquad C=\sum_x c_x.
$$
Since each nonzero difference has degree at most three,
$$
 60\le\sum_x M_x=32+\sum_{i<j}r_{ij}-C=62-d-C.
 \tag{1}
$$
Thus **$d+C\le2$**. Call an edge full if $r_{ij}=3$.

There are at most two nonfull edges. Some vertex is incident to no
nonfull edge; subtract its polynomial, calling it zero. Each of the
remaining four polynomials is a nonzero scalar times a monic vanisher
$F_A(X)=\prod_{a\in A}(X-z^a)$ of a three-element exponent set.
Two of these root sets cannot coincide because three sites with a triple
block would already give $C\ge3$.

We can choose two remaining heads $A,B$ with all three edges of
$0,A,B$ full, with $A\cap B=\varnothing$, and such that each of the
last two heads is joined by a full edge to $A$ or $B$. Here is the
complete case argument.

* If another vertex $A$ has only full incident edges, it has full
  edges to all three other nonzero heads. At most two of those heads
  can share a root with $A$. Each shared root gives a triple block
  containing $0,A$, while a site shared by two such heads would be
  a quadruple block, whose penalty is already three. Choose the
  remaining, disjoint head $B$. Every other head is a full neighbor
  of $A$.
* Otherwise, the two nonfull edges form a matching on the four
  nonzero heads. Both have deficiency one, so $d=2$, $C=0$.
  All four root sets are disjoint. Choose any full edge $AB$.
  A vertex cannot be nonfull to both $A$ and $B$, since the
  nonfull edges form a matching.

This also covers a single edge of deficiency two and two nonfull edges
with a common endpoint, since these leave a second vertex with only full edges.

Scale $A$ to be monic. For fixed $A$, every full neighbor $cF_B$
with a different root set is found as follows. Put $h=|A\cap B|\le2$.
At sites outside $A\cup B$, count the occurrences of each nonzero ratio
$F_A(x)/F_B(x)$. Exactly those ratios occurring $3-h$ times give a
full neighbor. Common roots account for the other $h$ roots; sites
belonging to just one support cannot be roots of the difference. This
exhausts the neighbors and involves only $\binom{32}{3}=4960$ supports.

For each disjoint full triangle $0,F_A,c_BF_B$, form the union of
its two full-neighbor sets, scaling the neighbors of $F_B$ by $c_B$.
Remove the two existing heads. A fourth head $V$ must pass
$$
 d_V=6-r_{AV}-r_{BV},\qquad
 d_V+\bigl(32+12+r_{AV}+r_{BV}-\sum_x M_x(0,A,B,V)\bigr)\le2.
 \tag{2}
$$
The constant twelve counts the three edges to zero and edge $AB$.
This deletion is safe because adding a head to a value block of size $s$
increases the local penalty by $s$ minus either zero or one; joining
a new singleton increases it by zero. Thus the penalty cannot decrease.
The checker tests this fact independently on all 52 partitions of five
labels.

Finally consider every pair $V,W$ retained by (2), with different
root sets. Require
$$
 d_V+d_W+3-r_{VW}\le2,
$$
then directly evaluate $\sum_x M_x(0,A,B,V,W)$. No optimization solver,
heuristic clique cutoff or assumed extremal family is used. A score
below sixty contradicts (1).

## Complete characteristic transfer

The preceding reduction works in the original field. It also fixes all
four scalar factors by a spanning tree of full edges. For example write
$A,B,C,D$ for the four root sets. Select $s\notin A\cup B$ with
$F_A(s)=c_BF_B(s)$. Such a site exists because the full edge has three
roots and the intersection of the two supports has at most two. Then
$$
 c_B=F_A(s)/F_B(s).
$$
Each remaining head is a full neighbor of $A$ or $B$, so its scalar
has one of the forms
$$
 c_C=F_A(t)/F_C(t),\qquad
 c_C=\frac{F_A(s)F_B(t)}{F_B(s)F_C(t)}.
 \tag{3}
$$
All denominators are products of differences of distinct dyadic roots.

Interpret these same formulas in $K=\mathbb Q(\zeta_{32})$. Every
required pair equality, after cancelling any common scalar in (3), is
$U=V$, where each of $U,V$ is a product of at most **four cubic
vanisher evaluations**, hence at most twelve root differences. The only
four-factor case compares heads attached to different anchors:
$$
 F_A(s)F_B(t)F_D(x)F_C(u)
 =F_A(u)F_C(x)F_B(s)F_D(t).
 \tag{4}
$$
If both heads attach to $B$, their common scalar $c_B$ cancels, leaving
three factors on each side. Other cases have at most three. Equalities
with the zero head are just the prescribed root sets.

Whenever a factor vanishes, its zero is an equality of exponent labels,
so it vanishes in every specialization. Otherwise $U,V\ne0$.
Conjugation sends $x-a$ to $-(x-a)/(xa)$. In every displayed comparison
the two sides have the same multiset of support factors and the same
multiset of evaluation arguments, with multiplicity. Hence they acquire
the same conjugation multiplier, and `U/V` belongs to the real subfield
$E=\mathbb Q(\zeta_{32}+\zeta_{32}^{-1})$.

Put $Z=U-V$. If $Z\ne0$, every complex embedding gives
$|\sigma Z|\le2^{13}$, so
$$
 0<|N_{K/\mathbb Q}(Z)|\le2^{208}.
 \tag{5}
$$
At every odd prime, $V$ is a unit since the norm of any nonzero difference
of thirty-second roots is a power of two. If the original comparison
vanishes in characteristic $p$, the real element $Z/V$ has positive
valuation at some prime of $E$ above $p$ and nonnegative valuation
at all the others. Thus its real norm has numerator divisible by $p$.
The norm from $K$ of a real element is the square of its norm from
$E$. Multiplication by $N(V)$, a signed power of two, therefore gives
$$
 p^2\mid N_{K/\mathbb Q}(Z).
$$
This contradicts (5) when $p>2^{104}$. Every required equality lifts
simultaneously. No inference is drawn from sampling small primes, and
no assumption is needed that the primitive root lies in the prime field.
The same argument handles extension fields of arbitrary degree.

The lifted heads retain their four distinct three-root supports, so they
remain distinct. Every original equality is preserved, which can only
increase the largest block at each site. They would still have total
maximum-block size at least sixty. Conversely, these identities
specialize at every primitive root in every odd reference characteristic;
the denominators remain nonzero and the distinct root sets still
distinguish the polynomials.

It is now legitimate to rotate exponents and apply an odd Galois
multiplier in characteristic zero. Every three-set has a representative
containing zero. Testing all odd multipliers and all three choices of
translated root gives exactly eighteen representatives. Specialize each
normalized configuration at the primitive root $3^{2048}$ modulo
65537. This only introduces possible extra configurations, which the
exhaustive exclusion can safely retain. In particular, the default
Galois-reduced run is **not** presented as a complete census of arbitrary
configurations over $\mathbb F_{65537}$.

## Exhaustive results and independent checks

The [standalone checker](../../../scripts/probes/probe_pp26_small.py)
recomputes all neighbor sets, all retained nodes and all candidate pairs.
The script also expands all 24 comparison formulas for the four choices of
attachment. After cancellation each side has at most four
cubic factors, with matching support and evaluation multisets.
Every neighbor is independently checked in coefficient form by testing whether its cubic
difference, made monic, belongs to the dictionary of all 4960
vanishers. It writes a complete transcript of the final candidates when
`--certificate` is supplied.

| Reference field / normalization | Three-set representatives | Disjoint full triangles | Retained fourth-head occurrences | Final pairs | Largest final score |
|---|---:|---:|---:|---:|---:|
| 65537 / rotation and Galois | 18 | 78 | 277 | 194 | 55 |
| 786433 / rotation and Galois | 18 | 78 | 277 | 194 | 55 |
| 65537 / rotation only | 155 | 360 | 1,352 | 960 | 55 |

The table counts occurrences before quotienting the final pairs by isomorphism.
The score bound 55 is only for candidates surviving the specified
partial tests; it is **not** a universal bound on five arbitrary cubics.
Every score is strictly less than sixty, proving the required exclusion.
The rotation-only run independently removes any reliance on Galois
normalization for the reference-field exclusion. The second reference
prime provides a further exact regression; the characteristic-transfer
argument, rather than agreement of the two runs, supplies field uniformity.

The default transcript SHA-256 is
`7c92ca26b50c83883c09cc954a27d5caeed1cdc3a7ad9a1385b829baf292edb4`.
The digest is only a reproducibility marker; the checker recomputes the
entire census and does not trust a stored answer.

## Five words with eleven agreements

Use the root sets
$$
 A=(0,1,16),\quad B=(3,17,31),\quad
 C=(4,17,20),\quad D=(12,17,28),
$$
and the five polynomials
$$
 0,\quad F_A,\quad
 \frac{F_A(z^9)}{F_B(z^9)}F_B,\quad
 \frac{F_A(z^7)}{F_C(z^7)}F_C,\quad
 \frac{F_A(z^{15})}{F_D(z^{15})}F_D.
$$
All numerators and denominators of these scales are nonzero products of
distinct-root differences. The four root sets distinguish the nonzero
words, and distinguish them from zero, in every admissible characteristic.

The five supports below specify one received word. At each site take
the value of any word whose row contains it. The unions cover all 32 sites,
and the checker verifies that every overlap specifies equal values.

| Word | Certified agreement exponents |
|---|---|
| 0 | 0, 1, 3, 4, 12, 16, 17, 20, 28, 30, 31 |
| 1 | 0, 1, 7, 9, 15, 16, 23, 25, 26, 27, 29 |
| 2 | 3, 5, 9, 17, 19, 21, 22, 24, 25, 29, 31 |
| 3 | 4, 5, 7, 9, 11, 13, 14, 15, 17, 18, 20 |
| 4 | 2, 6, 8, 10, 12, 15, 17, 21, 23, 25, 28 |

After clearing the three denominators, the program checks all the
specified equalities in **$\mathbb Z[z]/(z^{16}+1)$**, using exact integer
negacyclic multiplication. These are identities and thus specialize in
every characteristic admitting the domain. Each support has eleven
sites. A separate evaluation of the divided formulas at the displayed
sponsor prime verifies that these are the **exact** hit sets there.

## Transport, proof status and reproduction

A substitution $X\mapsto cX$ and a permutation of coordinates transport
both results to every coset and ordering. For five distinct interleaved
words, a scalar linear combination of rows separates every pair outside
at most ten proper hyperplanes of coefficients. Since $|F|>10$, such a
combination exists and preserves all joint agreements. Apply the scalar
upper bound to these five images. Repeat the scalar lower construction in
every row for the reverse direction. Monotonicity of closed balls now
gives safety at all counts through twenty and failure at twenty-one.

Run the following checks from the repository root.

```sh
python3 -B scripts/probes/probe_pp26_small.py --certificate /tmp/pp26-certificate.json
python3 -B scripts/probes/probe_pp26_small.py --prime 786433
python3 -B scripts/probes/probe_pp26_small.py --rotation-only
```

All three runs passed. They use only integer arithmetic and the Python
standard library. The upper completeness argument, the norm transfer and
the scalar-to-interleaved step are written mathematics. The finite census,
integral support identities, primality certificate and actual-field
support evaluation are reproducible exact computations. There is no
Lean formalization of this new result and therefore no new Lean axiom
audit to report. No conjectural classification is used. Budgets at least
five at eleven agreements, characteristics outside the transfer bound,
and the production-length prize integers remain outside this result.
