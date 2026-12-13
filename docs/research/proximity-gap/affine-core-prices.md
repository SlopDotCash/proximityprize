# Exactly 107 bad labels at eight agreements

At length 32 and dimension two, the exact maximum number of bad
scalars of one pair at eight or more agreements is **107** on every
smooth coset in a field of size greater than 1,289. This also holds
at every positive interleaving width. At seven agreements the
construction gives at least **136**. Together with the
[pair deletion table](affine-pair-deletion.md) this gives the first
failure at 24 errors for budgets 96 through 106 and at 25 errors for
budgets 107 through 135, at tolerance \(2^{-128}\).

This is a written proof with an exact integer calculation. The upper
bound works on every injective grid, in every characteristic. The
[verifier](../../../scripts/probes/probe_affine_core_prices.py) also
checks actual interpolants on a small field and both named primes.

## Aligning the extra family

Normalize to the subgroup with generator \(b\). For \(t=8,7\)
respectively take \(h=4,5\). Use the following exponents for a
set \(A\) of \(t-1\) sites.
\[
\begin{aligned}
t=8 &\quad 0,4,9,13,18,22,27\\
t=7 &\quad 0,5,10,16,21,26
\end{aligned}
\]
The blocks \(b^j A\), \(0\le j<h\), are disjoint. The unused
set \(E\) has exponents \(8,17,26,31\) in the first case and
\(15,31\) in the second. Receive the affine pair
\[
      (u(x),v(x))=(a_j b^{-j}x,a_j)
\]
on block \(j\) and the zero pair on \(E\).

Choose nonzero distinct \(a_j\) so all
\[
     \rho_{ij}=(a_i b^{-i}-a_j b^{-j})/(a_i-a_j),\qquad i<j
\]
are nonzero, in different multiplicative subgroup cosets and outside
the subgroup itself. To choose \(a_j\), each new ratio is a
nonconstant fractional linear function of \(a_j\). It must avoid zero
and the 32 multiples of one or of any old ratio. Comparing two new
ratios up to a subgroup factor costs at most two roots per factor.
The cleared equation is nonzero at the pole of the first ratio, since
the other denominator is then nonzero. At step \(j\le4\) the number
of forbidden choices is bounded by
\[
      1+2j+32j(1+\tbinom j2)+64\tbinom j2\le1289.
\]
In the last step when \(j=4\) a sufficient field-size condition for
this construction is therefore \(q>1289\).

For two blocks \(i,j\), each site \(x\) in either block gives a
new agreement for the opposite block at scalar \(-\rho_{ij}x\).
Each \(x\in E\) gives one for every block at scalar \(-b^{-j}x\).
The sets \(b^{-j}E\) are pairwise disjoint and avoid \(A\).
Finally the zero pair has all \(t-h\) unused hits and one hit per
block at every scalar \(-x\), \(x\in A\). The core of each family
determines the two affine functions on at least two sites. A fresh hit
with a different second row makes each witness nonjoint. These
disjoint label sets have total size
\[
    2(t-1)\binom h2 + h(t-h) + (t-1) = h(33-t)+t-1.
\]
This gives 107 and 136. For the first case \(j\le3\) costs at most
583 choices, so that case also holds for \(q>583\). Repetition across components preserves the examples.

## Removing lines of the received pair

Represent a site by \((x,u(x),v(x))\). Two sites determine an affine
pair by interpolation. Call the set of all sites on this pair a line.
Distinct lines meet in at most one site. For each bad label choose
one witness affine polynomial and take its full set of hits. Any such
set containing two sites of a line contains the whole line. Its
polynomial is the fold of that affine pair. It needs a fresh hit
outside the line, since otherwise there would be a joint explanation.
Fresh sites of distinct labels through the line are disjoint. These
properties also hold component by component for vector outputs.

Repeatedly choose a line with the largest remaining size. Remove all
remaining labels containing its remaining sites and delete those
sites. Every other label loses at most one site. Let the removed block
sizes, in order, be \(d_1,\ldots,d_i\), let \(N=n-\sum d_j\)
and \(s=t-i\). Each surviving witness has at least \(s\) hits.
Sizes of successive blocks cannot increase.

Here are the complete rules for computing the bound recorded below.
For a line with \(d\ge2\) sites still present, mark the previous
blocks it meets, with index set \(J\). It has one site in each. At
step \(j\) it was no larger than the chosen line, so
\[
              d+|J\cap\{j,\ldots,i\}|\le d_j.
\]
No surviving witness through this line can use a second site in a
marked block. Its population is bounded by
\[
 \left\lfloor\frac{n-d-\sum_{j\in J}d_j}
                         {\max(1,t-d-|J|)}\right\rfloor .
\]
When \(d<s\) also use the bound \(\lfloor(N-d)/(s-d)\rfloor\).
Maximize the smaller applicable bound over allowed markings, then
take a running maximum over sizes up to \(d\). Write \(r_d\) for
the resulting nondecreasing bound. For a possible largest remaining
size \(D\), the removal bound is \(r_D\) plus the recursive bound
after appending \(D\).

## Pricing the remaining pairs

Charge a label \(w_j=1/r_j\) on each pair it contains whose line
currently has \(j\) sites. The total cost is at most \(\binom N2\).
To lower-bound a single label, let \(x\ge s\) be its number of
remaining hits and \(d\) the largest line it contains. It pays
\(\binom d2 w_d\) on that line. Put \(q=\min(d,x-d+1)\).
Each other line uses at most \(q\) hits and at least \(j-1\) hits
off the chosen line if it has size \(j\). The pairs they use off
the line are disjoint. Thus, for \(P=\binom x2-\binom d2\), the
remaining cost is at least
\[
 \max\left\{P w_q,\quad
 P w_2-\binom{x-d}2\max_{3\le j\le q}
 \frac{\binom j2(w_2-w_j)}{\binom{j-1}2}\right\}.
\]
Use zero for an empty maximum and for the first term when \(P=0\).
Minimize the sum over \(s\le x\le N\) and \(2\le d\le\min(D,x)\).
Divide \(\binom N2\) by this minimum and round down. The verifier
multiplies all prices by the least common multiple of 1 through 32,
so savings in those units are integral and can be rounded down.

For each possible \(D\) take the smaller of this price bound and the
removal bound, then maximize over \(D\). Stop at zero for \(N<s\),
or at the original circuit bound \(\binom n3\) when \(s<2\).
For \(n=32,t=8\) the integer calculation gives the following bounds.

| Largest line | 2 | 3 | 4 | 5 | 6 | 7 | 8 or more |
|---|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | 88 | 88 | 108 | 109 | 101 | 108 | 102 |

## Excluding a population of 108

Suppose first that the maximum size is seven. Removing any such
line leaves at most 83 labels by the computation. Its family must
therefore have 25 labels, each using a distinct one of the 25
remaining sites. No line of size at least three can meet it. The
witness using one of the other sites of that line would use all its
sites. Thus no residual line of size at least two meets a deleted
seven-site block. Repeat the calculation excluding those markings.
The bound becomes **107**.

Now suppose all lines have at most five sites. Four disjoint
five-site lines could be removed first, costing at most 36 labels
and leaving at most 63 by the calculation. Thus there are at most
three pairwise disjoint five-site lines.

Charge seven units for a pair on a line of size two or three, and
five for a pair on a line of size four or five. A full eight-site
witness pays at least 164 units. It contains at most two lines of
size at least four, since three would require \(12-3=9\) sites.
At most one of the two has five sites. The price is therefore at
least \(7\binom82-2(\binom52+\binom42)=164\). Larger witnesses
also pay at least this much.

The populations through lines of sizes two through five are at
most \(5,5,7,9\). Thus each pair costs at most 35 in total, except
on five-site lines with eight or nine labels. Write \(a\) for the
number with nine and \(b\) for the number with eight. Such lines
add at most \(100a+50b\) to the total cost.

Make these \(a+b\) lines the vertices of a graph, with edges for
intersection. A nine-label line is isolated since all 27 exterior
sites are partitioned into triples and an intersecting line would
require four of them together. An eight-label line leaves at most
three sites unused. If another high line meets it, some outside site
of the other line is used, forcing a witness containing both lines.
Two witnesses cannot contain the same pair of intersecting lines,
by disjointness of the fresh hits. Nor can one such witness contain
a third high line. Three require at least twelve sites, leaving too
few for the other seven triples on the first line. Each neighbor
costs at least one extra site beyond a triple. Thus degrees are at
most three.

The graph has independence number at most three, hence \(a\le3\)
and \(a+b\le12\) by greedy selection. Deleting one endpoint per edge
shows the edge count \(l\) satisfies \(l\ge a+b-3\). Each edge has
a different witness costing at least 212. Indeed, on nine sites
the two lines exhaust the witness and every other line contains at
most two of these sites. The price is \(5\cdot20+7\cdot16=212\).
Ten or more hits already cost at least 225.

Consequently a population of 108 would force
\[
  352=108\cdot164-35\binom{32}2
      \le100a+50b-48l\le52a+2b+144\le324.
\]
This contradiction completes the upper bound. The same price
recurrence at length 16 with five agreements gives an upper bound
of 80, without an equality claim.

~~~sh
python3 -B scripts/probes/probe_affine_core_prices.py
~~~
