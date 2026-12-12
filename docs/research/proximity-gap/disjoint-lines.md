# Exactly ten affine lines at four agreements on sixteen sites

Let the sites form a multiplicative coset of order sixteen in
characteristic zero or characteristic $p>2^{77}$. For scalar or
positively interleaved affine messages the maximum number of words
that can have at least four joint agreements with one centre is
$$
                          L(4)=10.
$$
The lower bound is a Lean theorem in all admissible characteristics.
The upper bound is a computer-assisted proof. We use the convention
that a marked set consists of four chosen agreements, even if the
word has more.

## Why two words suffice to start the search

For eleven listed words the marked sets of any two intersect in at
most one site. The [six crossings lemma](six-crossings.md) finds
two words called anchors and six further words each marked at
distinct sites on both anchors. The
[intersecting case](intersecting-lines.md) is impossible. It remains
to consider disjoint sets $A,B$ of four marks each.

Subtracting the first anchor from the received word leaves the second
anchor as a nonzero affine polynomial, up to scale. Its projective
parameter seems to require a search over the ambient field. But our
six crossing lines need twelve more marks among only eight exterior
sites. At any one of the resulting collisions we can solve for the
remaining parameter. The other collisions give useful checks on that
choice. In particular we never enumerate arbitrary field ordinates.

## The ten-line example

At $x_j=z^j$ for a primitive sixteenth root $z$, take the zero line
and nine lines $c_i(X-z^{a_i})$. Here are the exponents and the
marked incidences, including one extra incidence of line 3.

| Line | $a_i$ | Sites |
|---:|---:|---|
| 0 |  | 0, 4, 8, 12 |
| 1 | 0 | 0, 1, 2, 14 |
| 2 | 0 | 0, 3, 13, 15 |
| 3 | 0 | 0, 5, 7, 9, 11 |
| 4 | 4 | 1, 4, 5, 13 |
| 5 | 8 | 2, 8, 9, 13 |
| 6 | 8 | 3, 7, 8, 14 |
| 7 | 12 | 3, 10, 11, 12 |
| 8 | 4 | 4, 7, 10, 15 |
| 9 | 8 | 6, 8, 11, 15 |

Start with $c_1=1$. For a triple $(i,b,j)$ set
$c_i=c_b(x_j-x_{a_b})/(x_j-x_{a_i})$. The order
$$
 (4,1,1),(5,1,2),(6,1,14),(7,6,3),(8,6,7),
 (9,7,11),(2,4,13),(3,4,5)
$$
determines the slopes. At each site receive the value of the first
line in the table containing that site.

[TenSmoothLines.lean](../../../ArkLib/Research/ProximityGap/Frontier/TenSmoothLines.lean)
gives the resulting integral coefficients, reduces all 41 required
incidences using $z^8=-1$, and verifies inverse certificates for the
nonzero slopes and differences with the same prescribed zero. Each
certified product is four. A field with a primitive sixteenth root has
$2\ne0$. Different prescribed zeros distinguish the remaining pairs.
The formal proof reindexes an arbitrary smooth coset, repeats each
scalar symbol in every interleaving row and applies the list-size
definition directly.

## The disjoint case

### Field and orbit reductions

Use the [complete incidence transfer](three-line-agreements.md#preserving-the-complete-incidence-pattern)
as in the intersecting case. We may start with a scalar realization
over $K=\mathbb Q(z)$, $z$ a primitive sixteenth root. If two of the
eleven marked sets lay on the same line after this transfer, every
triple of their union would have been collinear before it, contrary
to the distinct messages. Write $x_i=z^i$. The maps
$i\mapsto ui+b\bmod16$ with $u$ odd preserve realizability by Galois
conjugation and scaling the variable. We may also exchange the
anchors. The [verifier](../../../scripts/probes/ten_lines/disjoint.cpp)
uses the lexicographically least ordered pair of bit masks under
these operations. It finds 3,723 orbits.

Reduce equations to the prime field of order
$P=2^{64}-2^{32}+1$ by sending $z$ to $7^{(P-1)/16}$. Its eighth
power is $-1$ modulo $P$. This calculation also proves primality. Each
prime divisor of $P$ is odd and the order of 7 modulo it is divisible
by $2^{32}$ since $(P-1)/2=2^{31}(2^{32}-1)$. Each such divisor thus
exceeds $\sqrt{P}$. The abscissae stay distinct. We will only reduce
the equality tests derived below. The original ordering of the marked
sets and the restriction on repeated pairs of sites are retained even
when reduction creates new incidences.

### Solving for the second line

Normalize the first anchor to zero. Write the second as $\alpha X+\beta$
with $(\alpha,\beta)\ne(0,0)$ up to scale. A crossing with endpoints
$i\in A,j\in B$ has value
$$
 R(i,j,v)(\alpha x_j+\beta),\qquad
 R(i,j,v)=\frac{x_v-x_i}{x_j-x_i}
$$
at an exterior site $v$. Two crossings marked at $v$ must have
distinct endpoints on each side, since a second shared mark is
forbidden. For endpoint pairs $(i,j),(k,l)$ put $r=R(i,j,v)$ and
$s=R(k,l,v)$. Equality forces
$$
 \alpha(r x_j-s x_l)+\beta(r-s)=0.
$$
The coefficients cannot both vanish, over either field, since
$r,s\ne0$ and $x_j\ne x_l$. Hence we may choose the integral
projective pair obtained by clearing site differences in
$(r-s,-r x_j+s x_l)$. It remains nonzero on reduction. Scale **all**
the ordinates with this same choice before reducing. Every known
value at the anchors and forced exterior sites is then defined over
the localized ring with only site differences inverted.

In the finite field take the normalized second line to be $X-\tau$
where $\tau=(r x_j-s x_l)/(r-s)$, or the constant one when $r=s$.
The program denotes infinity by $P$. This last normalization just
divides by a nonzero field element. For each fixed $\tau$ the
multiplicity in the computed list counts unordered pairs of edges
and sites giving that root. A site with $b$ crossing marks contributes
$\binom b2\ge b-1$ such collisions for $b\ge1$. Twelve marks at eight
sites require at least four collisions, so discard smaller multiplicities.

One exclusion uses an inequality and needs a separate check. If
$\tau=x_e$ at an anchor site, an edge with endpoint $e$ would coincide
with one of the anchors. This coincidence already holds over $K$.
In fact the cleared collision condition at that root is the vanishing
of
$$
 (x_v-x_i)(x_l-x_k)(x_j-x_e)
 -(x_v-x_k)(x_j-x_i)(x_l-x_e).
$$
Every complex conjugate has magnitude at most 16. Its integral norm,
if nonzero, has magnitude at most $16^8<P$. Vanishing after reduction
would make the norm divisible by $P$. Thus the exclusion is valid.
Disjointness of the marked sets by itself would not exclude an
unmarked intersection at an anchor site.

### Assigning the twelve exterior marks

For a surviving root, group the at most sixteen crossing edges at each
exterior site by their predicted value there. The largest group size
bounds the number of marks possible at that site. Discard if their
sum is below twelve.

The routine `process` visits the eight sites. For a multiply marked
site it chooses **every subset of size at least two** of a single
group, provided each edge has fewer than two marks and at most six
different edges are used in total. Otherwise defer the site. The
number of deferred sites plus the sum of maximum group sizes at
unprocessed sites must cover the outstanding marks. At the end,
`choose` adds the edges with no multiply marked site to reach six.
Then `singles` allocates the missing marks at distinct deferred sites.
The two marks of one edge are allocated in increasing order. All
six crossings now have exactly four marks including their endpoints.

The number of unassigned sites is checked to be at most three in this
enumeration. The algorithm does not assume every site has a mark.

### Completing three further sets

Ban every pair of sites used in any of the eight selected sets.
When all sites are assigned there is a preliminary test. An additional
marked crossing needs an unused endpoint pair that appears among the
predicted values at two exterior sites. Count all such edges, allowing
overestimates. Each remaining new set needs at least three exterior
sites. Count collinear exterior triples avoiding banned pairs. No
triple can serve two new sets. If these two counts add to less than
three, discard the assignment.

For a prospective four-set with at least two assigned sites, take
the two smallest assigned indices in it. They determine the line.
Try every pair of remaining sites avoiding banned pairs, testing the
values at further assigned sites and recording the predictions at
free sites. If three sites are free we also allow a set with only one
assigned site and impose no predictions for it. This can add extra
possibilities. Any simultaneous completion requires three candidate
four-sets sharing no pair of sites, with matching predictions wherever
two are specified. This last test uses only site-difference divisions
and equalities. Any such equality over $K$ on a forced value survives
reduction, even if a free ordinate in the original realization itself
had a bad denominator.

## Reproduction

Run from the repository root with assertions enabled.

```sh
g++ -std=c++17 -O3 -Wall -Wextra scripts/probes/ten_lines/disjoint.cpp -o /tmp/disjoint
/tmp/disjoint
g++ -std=c++17 -O3 -Wall -Wextra scripts/probes/ten_lines/intersect.cpp -o /tmp/intersect
/tmp/intersect
```

The disjoint computation visits 926,375 partial selections after the
multiply marked sites. Adding `-DDIRECT_REDUCTION` replaces the
specialized modular multiplication by ordinary 128-bit remainder.

| Free sites | Assignments | After preliminary test | At least three candidates | Compatible triples |
|---:|---:|---:|---:|---:|
| 0 | 69,052,764 | 104,410 | 4,293 | 0 |
| 1 | 1,219,458 | 1,219,458 | 57,517 | 0 |
| 2 | 3,892 | 3,892 | 3,892 | 0 |
| 3 | 3 | 3 | 3 | 0 |

The two cases exhaust the pair supplied by the six crossings lemma.
There can be no eleventh line.

## Complete list boundary at this length and rate

For a finite field in the stated characteristic range, put
$B=\lfloor |F|/2^{128}\rfloor$. The exact first failures at length
16 and dimension two are as follows, for every positive width.

| Budget | First failing errors |
|---|---:|
| 0 | 0 |
| 1 | 8 |
| 2 | 10 |
| 3–5 | 11 |
| 6–9 | 12 |
| 10–34 | 13 |
| 35–119 | 14 |
| At least 120 | 15 |

Indeed two distinct messages share at most one site, so they can
each have eight hits by splitting the sites, and cannot both have
nine. Three with seven hits would use at least $21-3>16$ sites.
Three with six hits exist by taking three of the lines $a+X/a$ for
distinct sixteenth roots $a$. Their pairwise intersections have three
distinct abscissae given by the pair products. Keep those agreements
and give each line four separate additional sites. Four lines with
six hits would need at least $24-6>16$ sites.
[ShortListExtension](../../../ArkLib/Research/ProximityGap/Frontier/ShortListExtension.lean)
proves $L(5)=6$. The present proof gives $L(4)=10$, and the
[three-agreement theorem](three-line-agreements.md) gives $L(3)=35$
and $L(2)=120$. Through one fixed site there are at least $|F|$
lines, already above budget. Repeating the scalar constructions
preserves their joint agreement counts.

[TenSmoothLines.resolution](../../../ArkLib/Research/ProximityGap/Frontier/TenSmoothLines.lean)
proves the 6–9 row in Lean without any lower bound on characteristic.
The upper exclusion at four agreements and the earlier three-site
census are external to Lean.
