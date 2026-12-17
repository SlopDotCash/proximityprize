# Intersecting anchors with six crossings on sixteen sites

Let the evaluation set be a coset of a subgroup of order sixteen
in a field of characteristic zero or characteristic $p>2^{77}$.
Consider eleven distinct affine linear messages, each with four
**marked** agreements with one received word. They may have additional
unmarked hits. The messages may have any positive interleaving width.

**Claim.** If two marked sets share a site, at most five of the other
nine sets meet both anchors at sites private to the respective anchors.

This is a computer-assisted exclusion. A distinct pair of messages
agrees at at most one site, so no pair of sites occurs in two marked
sets. The computation uses this condition on the marked sets throughout.

## 1. Normalization and transfer to a small field

Divide all abscissae by the coset representative and label the resulting
sites $x_i=\zeta^i$ for a primitive sixteenth root $\zeta$. This uses only
the order-sixteen subgroup, even when it is a proper subgroup of the
multiplicative group and $\zeta$ lies in an extension of the prime field.
Apply the [complete pattern transfer](three-line-agreements.md#preserving-the-complete-incidence-pattern)
to obtain scalar ordinates in characteristic zero. In particular the
marked sets lie on the corresponding distinct lines. To recall why,
projecting vector ordinates by a functional avoiding the nonzero triple
tests preserves every collinearity and noncollinearity. The vanishing
triple rows together with each possible additional row have the same
ranks over the original field and $\mathbb Q(\zeta)$ by the norm bound
in that proof. Avoiding the remaining proper hyperplanes in the kernel
gives the scalar pattern over $\mathbb Q(\zeta)$.

Rotate to put the common marked site at exponent zero. Write the two
anchor sets as $\{0\}\cup A$ and $\{0\}\cup B$ for disjoint triples of
nonzero exponents. Subtract the first line and scale the ordinates by
the inverse of the remaining nonzero slope. The lines now have equations
$y=0$ and $y=x-1$. Under the projective change
$$
               [x:y:1]\longmapsto [1:y:x-1]
$$
site zero becomes the horizontal point at infinity. For $i\ne0$ the
coordinates become
$$
                t_i=\frac1{x_i-1},\qquad v_i=\frac{y_i}{x_i-1}.
$$
The anchors are horizontal at $0,1$. A crossing joins one $a\in A$ to
one $b\in B$. Its two other marks must lie in the nine-site exterior
$C=\{1,\ldots,15\}\setminus(A\cup B)$, and at each such mark $i$ it
requires the value
$$
                    v_i=\frac{t_i-t_a}{t_b-t_a}.             \tag{1}
$$

The verifier reduces these expressions to $\mathbb F_{65537}$ at
$\zeta\mapsto 3^{65536/16}$. It checks primality by trial division
and that the eighth power is $-1$. This defines a homomorphism on
$\mathbb Z[\zeta]$ since the cyclotomic polynomial is $X^8+1$.
It extends to the ring obtained by inverting $x_i-1$ for $i\ne0$
and $t_b-t_a$ for distinct finite sites, because these elements
remain nonzero. Thus all required equalities between expressions
of the form (1) persist.

Only this direction of reduction is needed. The search proves that
the six crossings leave at most two exterior sites unassigned. Every
additional marked set then has at least two known sites. Their joining
line determines its values at all its free sites by the same allowed
divisions, or by copying the finite ordinate when the line is horizontal.
No arbitrary ordinate outside the localized ring needs to be reduced.
We keep the marked sets separately even if two joining lines acquire
the same slope and intercept on reduction. Extra equalities can add
candidates, and cannot invalidate a required equality. In particular
the small prime requires no rank-transfer assertion.

## 2. The six marked crossings

The odd multipliers of exponents act by Galois conjugation in
characteristic zero. Swapping the two anchors replaces $v$ by $1-v$.
Encode a set by the sum of $2^i$ over its exponents. Order each pair of
anchor masks increasingly and keep the lexicographically least pair under
the eight odd multipliers modulo sixteen. This gives 6,411 orbits.

At each $i\in C$, partition the nine private pairs in $A\times B$
by equality of their required ordinate (1). A class contains at most
three pairs because two distinct lines through a fixed anchor have
different values at every exterior site. Let $b_i$ be the largest class
size. Only one class can contribute marks at $i$. The census gives

| $\sum_{i\in C}(b_i-1)$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | larger |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Anchor orbits | 1117 | 2036 | 1865 | 929 | 389 | 65 | 10 | 0 |

Six crossings need twelve exterior marks among nine sites, so discard
orbits with sum below three. Choose any six distinct private pairs.
Each has demand two. Visit the sites carrying multiple marks in increasing
order, trying every subset of size at least two in a single class of
chosen pairs with positive remaining demands. Decrement those demands
and set the ordinate by (1). Subsets allow a crossing to pass through
a site without marking it.

At every stage with enough unused sites, also complete the remaining
demands using single marks only. Process the private pairs in fixed
order, choosing the two sites in increasing order if a pair needs two.
Each possible marking has a unique set of multiply marked sites and
a unique singleton completion in this order. A site unused by these
crossings is called free. The following counts include all choices of
anchors and six private pairs.

| Free sites | Multiple-mark selections admitting singletons | Completed markings | With at least three candidate sets |
|---:|---:|---:|---:|
| 0 | 22,241 | 6,876,720 | 758 |
| 1 | 1,379 | 174,600 | 6,111 |
| 2 | 32 | 336 | 336 |
| 3 or more | 0 | 0 | 0 |

## 3. Testing the remaining three sets

Forbid all pairs of sites already used in the eight marked sets.
For each candidate set enumerate its two least known sites $a<b$.
These must be an allowed pair. For finite $a$ the joining line has
value at any other finite site $i$ equal to
$$
                   v_a+(v_b-v_a)\frac{t_i-t_a}{t_b-t_a}.
$$
For $a=0$ use the constant $v_b$. Take the other two sites from the
known sites above $b$ with the correct values and the free sites of
any index. Check that every pair in the candidate is allowed. Record
the candidate mask and its prescribed values at any free sites it uses.

Two candidates are compatible when they share at most one mark and
prescribe equal values on every free site they both use. The verifier
checks each new candidate against all pairs of preceding candidates.
There is **no triple of pairwise compatible candidates**. Eleven
messages with six crossings would give such a triple, proving the claim.

## Reproduction

Compile the [verifier](../../../scripts/probes/ten_lines/intersect.cpp)
from the repository root with assertions enabled.

    c++ -std=c++17 -O3 scripts/probes/ten_lines/intersect.cpp -o /tmp/ten-lines-intersect
    /tmp/ten-lines-intersect

The assertions check the tables, the two-free-site bound and the absence
of a compatible triple. The complementary case of disjoint anchors and
the combinatorial reduction to these cases are separate arguments.
