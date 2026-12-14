# Two rate-sixteenth bounds from eight pairs of adjacent anchors

Every smooth domain of length \(n=2^{30}\), dimension \(k=2^{26}\)
and positive interleaving width admits the following lists.
Each row uses one received word. The tolerance is \(2^{-128}\).

| Prime | Errors | Distinct messages | Budget | Excess |
|---|---:|---:|---:|---:|
| First | 989,855,731 | 1,089,949,296 | 1,073,741,824 | 16,207,472 |
| Second | 989,855,740 | 2,209,948,679 | 2,147,483,648 | 62,465,031 |

The primes in the two rows, in order, are
\[
\begin{aligned}
p_1&=365375409332725729550921208179070755120141565953,\\
p_2&=730750818665451459101842416358141509841924915201.
\end{aligned}
\]
The first row improves the [equally spaced witness](odd-product-sixteenth-locators.md)
by three errors. The second improves the [previous second-prime ceiling](sixteenth-locator-union.md)
by one. The matching safety bounds remain open.
Within the larger finite dictionary the two gains are
[optimal even for mixed allocations](adjacent-anchor-limits.md).

This is a written construction with two exact support counts.
The [signed-label proof](../../../ArkLib/Research/ProximityGap/Frontier/AdjacentAnchorSigns.lean)
and [list proof](../../../ArkLib/Research/ProximityGap/Frontier/AdjacentAnchorList.lean)
in Lean derive the field identities, multiplicity correction and list
bound from an integer census. The [verifier](../../../scripts/probes/probe_adjacent_anchors.py)
and [C++ enumeration](../../../scripts/probes/probe_adjacent_anchors.cpp)
supply the support family, selected tags and incidence counts. The
kernel has not evaluated that census.

## A single received word

Scale the coset to the subgroup. Set \(h=2^{23}\), let \(\zeta\)
generate \(\mu_{128}\), and use the quotient \(Y=X^h\).
Each quotient site \(\zeta^a\) has \(h\) preimages. Reserve the 16 exponents
\[
  A=\{a:a=0\text{ or }1\bmod16\}
   \quad\text{in }\mathbb Z/128.
\]
This pairs adjacent reserved sites within each interval of length sixteen.
There are 112 ordinary exponents. Use nine-subsets \(T\) of those
exponents with sum \(3\bmod128\). Then
\[
 L_T(Y)=\prod_{t\in T}(Y-\zeta^t),\quad
 c=L_T(0)=-\zeta^3,\quad
 Q_T(Y)=(Y^9+c-L_T(Y))/Y.
\]
The leading and constant terms cancel, so \(\deg Q_T\le7\).

The count below provides a collection of labels at each anchor.
A label fixes the value \(v=L_T(\zeta^a)\) for every support in that
class. Give each selected label \(g\) different sites of its fibre,
taking \(g=14\) on the first row and \(g=5\) on the second.
All sites allocated within a fibre are disjoint. The maximum individual
and total allocations are
\[
 \begin{aligned}
 599186\cdot14&=8388604\le h,\\
 8\cdot599186+4\cdot531183+4\cdot517393&=8987792,\\
 8987792\cdot14+(h-1)&=16h-33,\\
 1602185\cdot5&=8010925\le h,\\
 8\cdot1602185+4\cdot1551688+4\cdot1535398&=25165824,\\
 25165824\cdot5+(h-1)&=16h-1.
 \end{aligned}
\]
There is room for a monic polynomial \(H\) of degree \(h-1\) with all
its roots at distinct unallocated reserved sites. For definiteness use
the first such sites in exponent order. At a site \(x\), put \(y=x^h\)
and use the value \(v\) of the assigned label, or \(v=0\) when unassigned.
Receive
\[
                  w(x)=H(x)(y^9+c-v)/y.
\]
Every covered \(T\) gives the message \(H(X)Q_T(X^h)\) of degree
at most \(8h-1=k-1\). It agrees on nine ordinary fibres, all \(h-1\)
roots of \(H\) and \(g\) assigned positions at any one serving anchor.
The three contributions are disjoint. This gives \(10h-1+g\) hits,
or **83,886,093** and **83,886,084** respectively.
Distinct \(T\) give distinct polynomials and hence distinct codewords.
Repeating rows preserves every agreement. For a coset \(b\mu_n\)
substitute \(X/b\) in the messages and transport the centre in the same
way. Only the order of the 128th root matters, so the same population
is available over any field with a smooth grid of this length.

## Signed labels

Use exponents in \([0,127]\). At an even anchor \(a\) set \(b=0\).
At an odd anchor set \(b=a\bmod32\), either 1 or 17.
Take the least \(u\equiv1\bmod16\) in this interval for which
\[
                         u(3-9a)=3-9b\bmod128 .
\]
Record the normalized set \(S=\{u(t-a)\bmod128:t\in T\}\).
Its exponents avoid 0 and 64. Form a binary tree with root 32,
whose even node \(i\) has children \(i/2,(128-i)/2\). Node \(i\)
represents the pair \(i,128-i\). Record the 32 sums of occupancies on
root-to-leaf paths, visiting the first child before the second. This
vector and the sum of the representatives modulo 256 are the signed
label. Each path uses at most six nodes, so four bits per path suffice.
The exponent sum is already fixed modulo 128.

To check that a label fixes a value, take \(\xi^2=\zeta\) in an
extension and put \(W_j=\xi^{64-j}(1-\zeta^j)\). Then
\[
 W_{128-j}=W_j,\qquad W_{2j}=W_j W_{64-j}.
\]
Consequently the product of the factors \(1-\zeta^j\) for \(j\in S\)
equals \(\xi^{\sum j-64|S|}\) times the product of the leaf factors
to the recorded powers. Apply the same calculation at
\(\zeta^{u^{-1}}\), with the odd inverse taken modulo 128.
Multiplication by \(\zeta^{9a}\) gives exactly \(L_T(\zeta^a)\).
No converse, and no assumption that different labels yield different
field values, is needed.

## Three anchor orbits

The eight odd multipliers \(v\equiv1\bmod16\) act by
\[
        \phi_v(t)=vt+(1-v)\,3/9\bmod128,
\]
where division uses the inverse of nine modulo 128. The maps preserve
the ordinary sites and the specified sum. On the anchors the orbits
have representatives 0, 1 and 17, with sizes 8, 4 and 4. Indeed
\(3-9a\) is odd on the first orbit and twice an odd number on the
other two. The displacement \((1-v)(3-9a)/9\) runs through the multiples
of 16 or 32 accordingly. Solving the congruence above maps \(a\) to
\(b\). The stabilizers are \(\{1\}\) at even anchors and \(\{1,65\}\)
at odd anchors. Thus two normalizations of
a transported support at corresponding anchors differ by at most
multiplication by 65.

This multiplication interchanges the two leaves at every bottom
fork and fixes the internal nodes. It also induces a permutation of
the signed labels. To see the sign assertion, equal labels give equal
products at every primitive root, including the root raised to 65.
Their transformed vectors agree and the two possible phases, differing
by 128 in the sum, give opposite nonzero products. Hence the transformed
sign is determined. Applying the operation twice gives the identity.

The verifier retains whole classes of the same population and
canonical vector at each representative. The canonical vector at 0
is the packed vector itself, with the first leaf in the low nibble.
At 1 and 17 it is the smaller of that integer and the one with each pair of
sibling digits interchanged. All selections are therefore invariant
under the stabilizers, including selections at a tied population.

## Reproducing the selection

The verifier counts the nine-subsets of the ordinary sites with each
vector before imposing the exponent sum. It retains vectors with
population at least 10,000 in the first calculation or at least
8,000 in the second, and leaf sum of the required parity.
The parity is necessary since each selected internal node contributes
an even number of leaves. Completeness of this pool is unnecessary for
a lower bound. The pools at 0 and 1 contain 785,376 and 720,157
vectors in the first calculation, 1,901,224 and 1,605,591 in the second.
At 17 use the same pool as at 1. Their excluded relative exponents
coincide and both need even parity. Their prescribed exponent sums
differ, so the signed populations are counted separately.
The available exponents omit all multiples of 16 in the normalized
chart. This leaves four independent subtrees rooted at 8, 56, 24 and 40.
At a node of capacity \(d\), selecting \(j\) of its exponents has
weight \(\binom dj z^j\) and adds \(j\) to every descendant leaf.
The Python calculation packs the cardinality coefficients in 56-bit
digits. Through degree nine each is at most \(\binom{128}9<2^{56}\).

The C++ enumeration splits each eight-leaf subtree below its root
into two four-leaf subtrees with at most 14 available sites each.
It enumerates local subsets by their exact masks and combines the
four subtrees by size and residue modulo 256. Thus each support is
visited once for its signed label at each anchor. Rank labels at each
representative by decreasing signed population, then increasing
canonical vector. Keep whole tied groups finishing by rank \(C\),
where \(C=1100000\) or \(2400000\) respectively. Give a group the
one-based rank of its last member, adding \(C+1\) at representative 1
and \(2(C+1)\) at representative 17.

To construct a certificate, count a support orbit once at its least
group number and then least normalized mask, weighting it by eight divided
by its stabilizer size. Attach that weight to the set of groups
serving it. A group costs its number of labels times its orbit size.
Repeatedly choose the feasible group maximizing newly covered weight
per unit cost, breaking ties by smaller group number. Stop when no
remaining group fits. The per-anchor label limit is
\(\lfloor h/g\rfloor\) and the total limit is
\(\lfloor(15h+1)/g\rfloor\). All ratios are compared as integers.
This optimization is only a way to find the selection.

## Independent overlap count

The replay ignores all graph weights, orbit representatives of supports
and optimization steps. It enumerates every selected label at each of
the three anchor representatives. For each support it evaluates membership
in the selection at all 16 anchors. If \(j\) anchors serve a support,
it appears \(j\) times among all incidences. By the orbit calculation,
multiplying the three representative histograms by 8, 4 and 4
and adding gives the histogram for all anchors.

| Anchor | Copies | First tags | First visits | Second tags | Second visits |
|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 599,186 | 83,992,013 | 1,602,185 | 175,938,129 |
| 1 | 4 | 531,183 | 74,276,311 | 1,551,688 | 162,630,442 |
| 17 | 4 | 517,393 | 72,744,817 | 1,535,398 | 161,325,401 |

Visits and tags are per copy. The totals are 1,260,020,616 and
2,703,328,404 incidences. Dividing each multiplicity bin by its own
\(j\) gives the following numbers of distinct supports.

| \(j\) | First | Second | \(j\) | First | Second |
|---:|---:|---:|---:|---:|---:|
| 1 | 956,844,620 | 1,843,302,220 | 9 | 47,784 | 252,992 |
| 2 | 108,412,212 | 285,859,004 | 10 | 26,968 | 136,720 |
| 3 | 16,726,436 | 54,211,820 | 11 | 10,972 | 68,084 |
| 4 | 5,453,443 | 16,343,394 | 12 | 6,396 | 39,034 |
| 5 | 1,528,720 | 5,498,228 | 13 | 2,368 | 17,344 |
| 6 | 571,794 | 2,496,512 | 14 | 1,792 | 9,468 |
| 7 | 201,052 | 1,129,572 | 15 | 408 | 2,672 |
| 8 | 113,963 | 580,435 | 16 | 368 | 1,180 |

The sums are 1,089,949,296 and 2,209,948,679. Both exceed the
respective budgets strictly. Each count applies whenever the field
contains the grid, even when the two counts have different relevance
to its budget.

## Commands

Use Python 3.12 with assertions enabled and a C++20 compiler supporting
unsigned 128-bit integers on a little-endian host. The quick control
certifies the selected prime, checks the signed factor identities and
evaluates 17 distinct words at all 4,096 sites of a smaller lift.
The full command creates its own temporary files and verifies the
selection and multiplicity histogram. A saved selection can also be
replayed with the optional flag below.

~~~sh
python3 -B scripts/probes/probe_adjacent_anchors.py --prime first --controls-only
python3 -B scripts/probes/probe_adjacent_anchors.py --prime first --workers 2
python3 -B scripts/probes/probe_adjacent_anchors.py --prime second --workers 2
~~~

To omit the greedy search, add the option shown below to the
corresponding command. Each selection uses one zero or one byte
per group number with unused positions set to zero. The first file
has 3,300,003 bytes and the second 7,200,003. The SHA-256 digests
appear below their options.

~~~text
--selection selection.bin
e10806c8aaf68cbd8108a1822a49b548bec00fc56f33100aae1cb5850e842d74
--selection selection-second.bin
2719110b6fbea22c700ec3852f9c9fdd5c375b8116d102520a68044017fd2ba1
~~~
