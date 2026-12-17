# Quarter-rate MCA from independent four-leaf targets

At length $n=2^{30}$, rate $1/4$, tolerance $2^{-128}$, and every
positive interleaving width, the first MCA failure on every smooth coset is
at most **792,723,456 errors** whenever

$$
P_{\rm BLS}\le p <
67623097840142525592671222114236359089843952345637056157344942301963968577536.
$$

This is a **written construction with an exact integer verifier**. The cutoff
is approximately $1.1680089423\cdot2^{255}$. It strictly extends the
[split-branch cutoff](quarter-split-anchor.md), approximately
$1.15863\cdot2^{255}$, by

```
542762064822574799415642229578569557085311275203758396995914346347439849472
```

in field order. The gain is one physical agreement in the added interval.
The BLS ceiling was already 792,723,456. Above the new cutoff, this work
leaves the quarter-rate ceiling 792,723,457 unchanged. It also leaves the
eighth- and sixteenth-rate ceilings 926,941,185 and 1,000,341,505 unchanged.
Exact first failures remain open. The two smaller named benchmark primes
have separate, stronger results.

The extension contains the explicit 256-bit prime
$$
p_*=19131\cdot2^{241}+1
=67603102392550541218516128973425548252591188862254932575648896473858217869313.
$$
[QuarterBlockAnchorPrime.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBlockAnchorPrime.lean)
proves its primality by a complete Lucas certificate with base 10 and
factors $2,3,7,911$ of $p_*-1$. It also proves that
50501573366743570895094212487616697299313735170020736931222638109214104339997
has order $2^{30}$ modulo $p_*$, and checks both strict interval
inequalities. This gives a smooth production-size input in the newly covered interval.

## The new palette

Use the four reserved quotient points and the [padded divided difference](quarter-padded-anchor.md). Write $m=2^{22}$,
$Y=X^m$, and normalize the power image to $V=\mu_{256}$. The reserved
set is $A=\mu_4$. A mask $T\subset V\setminus A$ has size 66.

At each anchor, its reciprocal tree has 64 odd leaves. In **each four-leaf
block independently**, prescribe the path sums

$$
(l,l,r,r),\qquad l,r\in\{1,2,3,4\},\quad |l-r|\le1.
$$

There are ten ordered block choices, hence $10^{16}$ signatures. The
earlier construction chooses the adjacent pair of target values only once
per eight sibling pairs. The present family allows that choice to change
at every two sibling pairs, and includes targets one and two. It retains
the two local properties needed for the overlap argument. They are equal targets on
sibling leaves and adjacent targets within a four-leaf block.

For a signature $e$, let $U(e)$ count its 66-masks. Let $O(e)$ impose
the following necessary condition for a selected signature at the opposite
anchor. If a block has child occupancies $x,y$, then

$$
|l-r-2(x-y)|\le1.
$$

This uses only the adjacent-value condition in the opposite block. It does
not assume that different blocks use the same pair of values. For a
quarter-turn anchor, equality on sibling leaves at both anchors forces
opposite odd sites to have identical membership. Let $Q(e)$ count masks
subject to that necessary condition. These tests give upper bounds on the sizes of the intersections.

Choose the $s=3m/8=1,572,864$ signatures of largest
$4U-2O-4Q$, with any fixed tie-breaking rule. Use the same relative
palette at all four anchors. Signatures at one anchor are disjoint.
There are two opposite pairs and four adjacent pairs, so two-term
inclusion-exclusion gives the following union lower bound.

| Quantity | Exact integer |
|---|---:|
| $\sum U$ | 6360963584527842443141339068865989591020 |
| $\sum O$ | 2344299355263186141938056329065632044 |
| $\sum Q$ | 545875154981199429388397896496580652 |
| $4\sum U-2\sum O-4\sum Q$ | 25436982238780918602563926571219840777384 |

All leaf sums occur twice. Consequently the number of selected odd
exponents is even, and the locator constant $c=L_T(0)$ has at most 128
values. One product class contains at least

$$
M=198726423740475926582530676337655006074
$$

distinct masks. The [reciprocal-tree identity](quarter-padded-anchor.md#encoding-a-signature) fixes $L_T(a)^2$
at each anchor $a$ from $e,c$. Thus each signature needs at most two
slots in that anchor fibre. This is a field identity. No characteristic-zero
injectivity or exclusion of exceptional primes is used. If two values or
signatures coincide in the field, the allocation only becomes easier.

## The count is reproducible

A tree node of occupancy $x\in\{0,1,2\}$ has multiplicity
$\binom2x$ and adds $x$ to the selected size and to every descending
path. The program stores the resulting generating polynomials by inherited
path sum. On a four-leaf block the three internal occupancies determine
the four leaf occupancies. It applies the opposite cut there. For the
quarter-turn cut it replaces the two independent orientation choices on a
sibling leaf pair by one common choice.

Child swaps preserve all three counts. Seven initial unordered block
types become 28, 406 and 82,621 types on a half-tree. Their orbit weights
sum to $10^8$, accounting for every ordered half-signature. The top
inverse pair is reserved and has occupancy zero. Before the final join
each subtree contains at most 126 sites, so base $2^{128}$ packs all
coefficients without carries. The final join uses unpacked integer vectors.

For speed, a coefficientwise envelope bounds the raw score of a half-tree
with every possible partner. The cutoff $3\cdot10^{33}$ leaves 1,059
half-types. Every discarded complete signature has score less than
$12\cdot10^{33}$, below the last selected score
14335738464824451168461702753247168. Thus this pruning does not change
the selected maximum. An orbit may be used partially. Its weight is the
number of distinct signatures with exactly the same three counts.

An independent control enumerates all $2^{14}$ oriented masks in a
four-leaf block and checks every inherited-sum entry. Three separate
64-site examples over primes 257, 769 and 1153 construct the polynomials
and check their folded agreements. Interpolation on the support independently
rules out the direction polynomial. Each example has 14 distinct labels.
These small controls test the implementation. The proof for production
primes follows below.

## Actual labels and actual physical supports

Write $B=\lfloor p/2^{128}\rfloor$. Retain $K=B+19\le M$ members
of the product class. Their distinct degree-at-most-64 polynomials are

$$
f_T(Y)=(Y^{66}+c-L_T(Y))/Y.
$$

For $p\ge2^{254}$, the cutoff $p<(M-18)2^{128}$ gives

$$
64\binom K2\le32M(B+18)<19(p-256).
$$

The strict last inequality follows from its value at $B=2^{126}$
and the positive slope $19\cdot2^{128}-32M$. Since a difference
of two distinct $f_T$'s has at most 64 roots, some $z\notin V$
loses at most 18 labels. More than $B$ distinct $-f_T(z)$ remain.
This explicitly pays for coinciding labels in the given field.

Assign each of the at-most-two locator values of each selected signature
one physical site at its anchor. All assignments are made before choosing
the MCA scalar. There are at least $4(m-2s)=m$ unused reserved sites. Choose $m-1$ for the simple roots of a common polynomial $H(X)$.
At an assigned site above $a$, put
(u_x=$a^{66}+c-L_T(a)$/a) for its assigned value. At ordinary sites
put $u_x=(Y^{66}+c)/Y$. Set $u_x=0$ at all other sites. Use one received pair

$$
U(x)=H(x)u_x/(x^m-z),\qquad W(x)=H(x)/(x^m-z).
$$

For $-f_T(z)$, the degree-at-most-$64m-1$ polynomial

$$
H(X)\frac{f_T(X^m)-f_T(z)}{X^m-z}
$$

agrees on the $66m$ ordinary root sites, the $m-1$ common zeros,
and at least one assigned slot. These sets are disjoint. A degree-below-$64m$
representative $b$ of $W$ on this same support would make
$(X^m-z)b-H$, of degree at most $65m-1$, vanish at $67m$ sites.
Its identical vanishing contradicts $H\ne0$ and $\deg H=m-1<m$.
Thus these are MCA events on their actual supports. Scaling and reindexing
transport the construction to every smooth coset. Repeating the scalar
row and projecting a joint explanation gives every positive width.

## What this palette cannot certify by averaging

The same complete census, sorted by raw count alone, gives maximal raw
incidences 25443854338111369772565356275463958364080 with $4s$
total signatures across the four anchors. This is below
$128\cdot2^{128}$. Thus this palette cannot extend its **128-class
averaging certificate** to the full field interval, even if all overlaps
are ignored. This does not exclude a larger individual product class.

If every possible value is assigned two sites, the common zeros leave
room for at most $4(s/2)$ signatures. The maximal raw incidence sum is
13734881339330796343642924857907404913392, below
$128\lfloor P_{\rm BLS}/2^{128}\rfloor$. Hence that uniformly
duplicated assignment cannot certify two extra sites at BLS by the same
averaging method. The bound also permits unequal allocation among the
four anchors. Four copies of the same raw-score distribution have their
maximum at four copies of its upper quarter. It does not cover masks
collecting single sites at multiple anchors, assignments sharing coincident
values, a different palette, or derivative labels.

## Formal boundary and commands

[QuarterBlockAnchor.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBlockAnchor.lean)
checks the numerical product-class bound, the strict improvement of the
field interval, the two arithmetic limitations, and the collision budget.
Its `many` theorem invokes the existing `PoleCollisionBudget.count` consumer
and proves that a supplied family of at least $M$ polynomials has more
than $B$ evaluation labels somewhere, given the pairwise root bound.
All printed axioms are among `propext`, `Classical.choice`, `Quot.sound`.
The proof of the ceiling still relies on the external enumerator and
the written construction on the original domain.

```sh
python3 -B scripts/probes/probe_quarter_block_anchor.py --controls-only
python3 -B scripts/probes/probe_quarter_block_anchor.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterBlockAnchor.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterBlockAnchorPrime.lean
```

The probe uses only standard-library exact integers and caps virtual memory
at 12 GiB. The root and collision arguments have no exceptional-prime clause.
Exact first-failure assignment still needs safety at the preceding error count.
The complete census and controls took 12.03 seconds and 1,360,300 KiB peak
resident memory in this checkout before adding the negligible prime checks.
