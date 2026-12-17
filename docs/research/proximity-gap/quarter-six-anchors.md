# Six reserved fibers at quarter rate

On the second named field, the length-$2^{30}$ Reed–Solomon code
of dimension $2^{28}$ has a scalar center with at least
**2,147,487,650** different words within **771,741,023** errors.
This exceeds the budget by **4,002** words and lowers the
[first-failure ceiling](full-prize-review.md) by **361** errors.
Repeating the scalar row handles every positive interleaving width.
The same conclusion holds on any multiplicative coset by scaling
the variable. The first failing radius could be smaller.

## Why change the anchors?

With the [four original reserved fibers](quarter-locator-reweighting.md)
every over-budget subfamily needs every selected mode. Even unequal
allocations of the same modes cannot raise the minimum gain. Adding
one antipodal pair gives two extra fibers to allocate, at the cost
of excluding those two labels from all ordinary supports. Changing
the product class also changes the histogram of signed locator
values. The following finite selection pays both costs.

Let $h=2^{24}$ and let $u$ generate $\mu_{64}$ in the field of
prime order $p=2^{30}(2^{129}+13)+1$. The list budget is
$\lfloor p/2^{128}\rfloor=2^{31}$. Under $Y=X^h$ reserve the
six quotient labels in the ordered tuple
$$
               A=(0,16,32,48,1,33).
$$
Use 17-element subsets $T$ of the remaining 58 exponents with
$\sum_{j\in T} j=29\bmod64$. All locators
$L_T(Y)=\prod_{j\in T}(Y-u^j)$ have constant $c=-u^{29}$.

At anchor $a$ shift exponents by $-a$ into $[0,63]$. Both $0$
and $32$ are absent. A signed mode consists of the inverse-pair
tree signature $v$ and the sum $e$ of these shifted representatives
modulo $128$. As in the [signed locator construction](rotated-locator-union.md),
each mode determines $L_T(u^a)$. The verifier checks the singleton
factorization in this field. Coincidences of values of different
modes would not affect this lower bound.

## Selection and count

The [Python verifier](../../../scripts/probes/probe_quarter_six_anchors.py)
specifies the entire selection. A node $i$ represents the pair
$\{i,64-i\}$ and, for even $i$, has children $i/2,32-i/2$.
The root is $16$. Each signature digit sums occupancies along a path
to an odd leaf. For $d$ available orientations at a node, choosing
$r$ of them contributes $\binom dr z^r$, subtracts $r$ from every
target digit below the node and leaves independent child choices.
The two halves below the root have full interior nodes, with
restrictions only on the leaves. At the root $d=0$ for the first
four anchors and $d=2$ for the last two.

Generate candidate signatures with unsigned size-17 coefficient
at least 14,700,000 and digit-sum parity $29-17a\bmod2$.
In the recursion one child order suffices for identical capacity
patterns. Restore both orders on expansion. A coefficientwise
maximum over the other half gives a safe upper bound for pruning.
Each half has at most 30 possible labels. Even multiplying two
coefficientwise envelopes bounds each coefficient by the corresponding
one in $(1+z)^{60}$, so packing in base $2^{64}$ is exact.
Completeness of a search over candidate signatures is unnecessary
for the lower bound.

For each $v$, compute the sizes $w$ of both signed classes with
$e=29-17a\bmod64$. Sort the nonempty tuples $(w,v,e,a)$ in
descending lexicographic order using the actual exponent $a$.
Select the first 6,186 and then the 1,500 additional ranks specified
by the binary mask in the verifier. Its low bit selects zero-based
rank 6,186.

| Anchor | Unsigned candidates | Selected modes | Incidences |
|---:|---:|---:|---:|
| 0 | 1,080 | 1,537 | 430,759,057 |
| 16 | 1,080 | 1,537 | 430,790,985 |
| 32 | 1,080 | 1,537 | 430,821,263 |
| 48 | 1,080 | 1,537 | 430,819,238 |
| 1 | 510 | 718 | 212,603,016 |
| 33 | 510 | 820 | 237,874,653 |
| Total | 5,340 | 7,686 | 2,173,668,212 |

The [C++20 counter](../../../scripts/probes/probe_quarter_six_anchors.cpp)
reconstructs every selected mode independently. Enumerate the root
choice and the supports on each half-tree, joining by cardinality and
exponent sum modulo $128$. The decomposition of a support is unique.
For each other anchor add the two partial signatures and the root
contribution. There is no carry in four-bit digits, since a path has
five nodes of occupancy at most two. For a shift $\Delta$ from the
current anchor the new exponent is
$$
 e-17\Delta+64\#\{j\text{ in the current relative support}:j<\Delta\}
                  \pmod{128}.
$$
The quick rejection filter can only discard absent keys. All accepted
keys are tested on their full signatures and signs. The counter
checks the reconstructed size of every class against the signed
recurrence.

A support with $j$ selected anchors appears once at each count of
later hits from zero to $j-1$. Thus the zero bucket gives the
exact selected union, and consecutive differences give its
multiplicity distribution.

| Selected anchors | Supports |
|---:|---:|
| 1 | 2,121,480,609 |
| 2 | 25,847,493 |
| 3 | 146,723 |
| 4 | 11,880 |
| 5 | 742 |
| 6 | 203 |
| Total | 2,147,487,650 |

The pair bound alone misses the crossing. Subtracting the 26,369,407
pair intersections gives 2,147,298,805. A support occurring $j\ge3$
times needs a correction of $\binom{j-1}2$. Thus the last four rows
before the total restore $146723+3(11880)+6(742)+10(203)=188845$
words.

## One received word

Give each selected mode $g=\lfloor(5h+1)/7686\rfloor=10,914$
disjoint sites at its anchor, labeled with the corresponding
locator value $v$. This fits since $1537g\le h$. Choose $h-1$
unused reserved sites as the distinct roots of a monic polynomial
$H$. They fit since $7686g+h-1\le6h$. Use $v=0$ wherever no mode
is assigned. The center at $x$ with $y=x^h$ is
$$
                    H(x)(y^{17}+c-v)/y .
$$
For each selected support use the message
$$
             H(X)(Y^{17}+c-L_T(Y))/Y,\qquad Y=X^h .
$$
Cancellation of the leading and constant terms gives a polynomial
of degree at most $16h-1$. It agrees on $17h$ ordinary sites, the
$h-1$ common roots and at least $g$ assigned sites, all disjoint.
This gives at least 302,000,801 agreements. Distinct locators give
distinct polynomials and hence distinct evaluation words.

## Why the higher overlaps matter

An earlier six-anchor trial selected ranks 7,072 through 7,074
instead of 8,354 and 8,357. All five modes are on anchor 1, so the
other five palettes remain unchanged. The three removed modes
together had 701,194 supports exclusive to that anchor. The two
replacements have 477,630. The loss of 223,564 words is small enough
to retain the strict budget crossing while raising the gain from
10,912 to 10,914. The verifier checks the final selection directly.

Every mode in the final selection has at least 233,730 supports
that hit it alone. Discarding a mode would lose the crossing. In
fact no redistribution of these same modes can improve the gain.
The [unit certificate](mu64-unit-lattice-transfer.md) distinguishes
different signatures by raising the ratio to the 64th power. The
[four-anchor proof](quarter-locator-reweighting.md#optimality-for-a-fixed-selection)
applies with digit differences at most ten, within the certified
bound of 24. For equal signatures the two possible signs have
opposite nonzero values. Each over-budget subfamily must include
an exclusive support for every mode, so gain $g'$ requires
$7686g'\le5h+1$. Other selections or centers remain possible.

## Verification scope

Run the full check with Python 3.10 or later and a C++20 compiler.

```sh
python3 scripts/probes/probe_quarter_six_anchors.py
```

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSixAnchors.lean)
checks the last-hit counting lemma, capacities, budget arithmetic
and the implication from the supplied finite conditions to the
list bound. The full enumeration is executable evidence. The
polynomial transfer uses the [many-anchor locator theorem](../../../ArkLib/Research/ProximityGap/Frontier/TwoAnchorListWitness.lean).
