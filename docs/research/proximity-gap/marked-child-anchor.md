# More anchor slots by reserving one child

**Written proof with an exact integer probe.** At rate one half, length
`2^30`, over any finite field supporting the smooth code, the following
are upper bounds on the first MCA failure at tolerance `2^-128`. They
apply to every positive interleaving width. All rows concern the same
padded divided-difference construction. Moving one forbidden position
changes which signed patterns are profitable.

| Field size q | Patterns | Extra agreements | Failure at or before |
|---|---:|---:|---:|
| q < 2^256 | 264194 | 7 | 520093690 |
| q ≤ Q₈ | 262144 | 8 | 520093689 |
| q ≤ 2^255 | 50419 | 41 | 520093656 |
| q ≤ BLS12-381 scalar modulus | 39285 | 53 | 520093644 |

Here `Q₈ = 115329186453127370978067218414388072386099214289843153627003818597064151924735`,
about 99.60023% of `2^256`. The earlier top reservation gave 7, 39
and 51 agreements for the first, third and fourth field ranges.

## The change

Normalize the smooth coset by one of its elements. Write `m = 2^22`
and `Y = X^m`. The image is the subgroup of order 256 with generator
ζ, each power value having m preimages. Reserve +1 and −1 as anchors.
The remaining 254 sites form a complete tree whose nodes are reciprocal
pairs indexed by `{j,256-j}` for `1 ≤ j ≤ 127`. Its root is 64 and
the children of an even j are `j/2` and `128-j/2`.

The earlier construction forbids exponent 192, one of the two root
positions. Instead forbid **224**, the inverse position at the left
child 32. Both positions at the root are now available, while the
left child has one slot. No other node is changed.

For every selected set T of 130 sites impose total occupancy seven
on each root-to-leaf path. A pattern records at each fork the signed
difference of the left and right child occupancies. Its cost is the
sum of their absolute values. The 32 forks immediately above leaves
have difference zero. The path sums and the signed pattern therefore
determine the corresponding path sums after translating all exponents
by 128. Indeed, this translation fixes the root pair and exchanges
siblings at every level. The change along a path is the sum of the
signed differences with a minus on a left turn and a plus on a right
turn. In particular the occupancy at the root need not be recorded.

Let `L_T(Y) = ∏_{a∈T}(Y-a)`. Summing all path sums modulo two shows
that the number of occupied odd positions is even. Thus `c=L_T(0)`
has at most 128 possible values. With
`U_j=(1-ζ^j)(1-ζ^(-j))`, the factorization `U_(2j)=U_j U_(128-j)`
expands each internal norm into leaf norms. The identity
`(1-a)^2 = -a(1-a)(1-a^(-1))` then shows that `L_T(1)^2` is fixed
by c. Applying it to −T shows that `L_T(-1)^2` is fixed by c and
the signed pattern. Grouping by c and the sign at +1 costs at most
256 classes. Within any class each selected pattern uses at most two
distinct values at −1.

## Exact count

For a fixed signed pattern σ in a subtree let `C_σ(h)` be the size
generating polynomial for positions strictly below its top node,
with remaining path sum h. A leaf contributes `[h=0]`. At an
unmarked fork with left and right subpatterns A and B, sum

    choose(2,a) choose(2,b) Z^(a+b) C_A(h-a) C_B(h-b)

over occupancies a,b in 0 through 2 with prescribed difference a−b.
A negative argument contributes zero. At the top fork of the full tree,
the marked child is on the left. The score is the coefficient of
`Z^130` in the sum

    choose(2,c₀) choose(1,a) choose(2,b) Z^(c₀+a+b)
        C_A(7-c₀-a) C_B(7-c₀-b)

over root occupancy c₀ in 0 through 2, left occupancy a in 0 through
1 and right occupancy b in 0 through 2 with prescribed signed difference.
All terms correspond to disjoint masks.

The probe groups the unmarked subtrees up to child exchanges. For a
nonzero difference, orient the larger occupancy first, take ordered
child classes and double their multiplicity product. At zero difference
take unordered child classes and double only for distinct classes.
At the very top restore both orders at half multiplicity whenever the
two sides differ in occupancy or class. Equal sides are counted once
at full multiplicity. This last step matters because the top recurrence
is asymmetric. The verifier checks all multiplicity totals against
coefficients of `(1+2X+2X²)^31`, compares the recursion to enumeration
of all 8192 masks of a marked depth-two tree, and reproduces the three
earlier pattern counts using the top reservation.

Sort scores in descending order, including their multiplicities.
The following masses count distinct masks before the product and sign
pigeonholes. Only costs through five are needed for the lower bounds.

| Number retained | Mass |
|---:|---:|
| 264194 | 87112434815454863876611534877170997379932 |
| 262144 | 86764036582772168793392553041030091522908 |
| 50419 | 43556354438380575729474275752375748749180 |
| 39285 | 39448756288237218612320098099094909885788 |

## Why these numbers force MCA failure

For mass M, use the sufficient condition `M ≥ 256(B+256)` for
`B = floor(q / 2^128)`. Solving this inequality for the second row
gives `Q₈ = (floor(M/256)-255) 2^128 - 1`. In the winning class set
`f_T(Y)=(Y^130+c-L_T(Y))/Y`. These are distinct polynomials of degree
at most 128. Keep `2B+1` when `B<256` and `B+256` otherwise. For
this retained size K one has

    128 choose(K,2) < (q-256)(K-B).

For B=0 the left side vanishes. For 1 ≤ B < 256 use
`q ≥ B 2^128` and `128(2B+1) ≤ q-256`. For B ≥ 256 use
`B < 2^128`, hence `q-256 ≥ B²`, and `K ≤ 2B`.
Each pair collides at at most 128 evaluation points. Averaging over
z outside the power image gives more than B distinct labels −f_T(z).

Above the forbidden exponent 224 choose m−1 sites and let H be their
monic locator. On ordinary fibres set the target u to `(Y^130+c)/Y`,
and on +1 use the common value f_T(1). Above −1 assign
`g=floor(m/(2N))` sites to each possible f_T(−1), where N patterns
were retained. The two received words are `Hu/(Y-z)` and `H/(Y-z)`.
At scalar −f_T(z), the polynomial
`H(X)(f_T(Y)-f_T(z))/(Y-z)` has degree at most `128m-1`.
It agrees on 130 ordinary fibres, one full anchor, m−1 common roots
and g extra sites, all disjoint. A degree-below-128m representative b
of the second word there would force `b(X)(X^m-z)=H(X)` identically
by root counting. This contradicts the degree of H. Repeating the
scalar coordinates across any positive width preserves the witnesses.
The error count is therefore `520093697-g`.

## What prevents eight sites over the entire range

Under this reservation and uniform path sum, retaining eight sites
per possible sign allows at most 262144 patterns. The last selected
score is 170054529598379277469294768783507456. Exact enumeration for
costs six and seven gives maxima 94414952689190052197675644808517120
and 140911089334796730263035470895546368 respectively, both smaller.

For higher costs the probe bounds each coefficient by a dynamic
program. Given depth, height and cost, fix the top difference and
the split of remaining cost between children. Use each child's
coefficientwise upper bounds in the unmarked recurrence above,
then take the pointwise maximum over splits and differences.
Induction works since all coefficients are nonnegative. This allows
different optimizing subpatterns at different sizes and heights.
At the marked root use both signs of the difference with the marked
recurrence. The root occupancy must have the parity of the cost,
since every other node belongs to a sibling pair and the total size
is even. The last possible cost is 62. The largest upper bound
for costs 8 through 62 is below the last selected score as well.

Thus the eight-site mass in the table is optimal for selecting patterns
before the product and sign split in this specific family. Its size
falls short of the uniform sufficient condition by about 0.4%.
This leaves open a better product-specific selection, a tighter
palette, or a different family. It also leaves open every matching
safety bound.

Run `python3 scripts/probes/probe_half_marked_child.py --all-costs` for the full
check or omit the flag to reproduce just the lower bounds.
