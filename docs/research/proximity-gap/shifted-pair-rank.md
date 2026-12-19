# A rank test for the number of bad scalars

A pair of received words that generates a small space under multiplication
by the evaluation coordinate can have very few bad scalars. For the first
prime at half rate and **268,435,457 errors**, an over-budget pair would
have to generate a space of codimension at most two at the shift depth
specified below. This is a necessary condition. It leaves the threshold
open. Using the additional four-head structure, the
[extraction argument](shifted-pair-extraction.md) narrows the condition
at that count to codimension exactly one.

**Evidence.** The argument is written [P]. An [exact Python probe](../../../scripts/probes/probe_shifted_pair_rank.py)
checks finite scalar examples [C]. The space comes from Frigo and shelat,
[Polygero, §3, equation (3.1) and Theorem 1](https://opencryptology.org/2026/2481.pdf).
They prove an MDS property after puncturing under a dimension bound and use
polynomial challenges. Here the challenge is the ordinary scalar $z$ of the
[prize](https://proximityprize.org/). The following application counts
the extra dimensions forced by an actual bad witness. It uses no protocol
soundness assumption.

## Statement

Fix $n$ distinct sites $x_i$ in a field, $1\le k<n$, error allowance $e$
and agreement requirement $A=n-e$. Write $C_j$ for the evaluations of
polynomials of degree below $j$. Let $u,v$ have any common positive finite
width. A scalar $z$ is bad if on some set of at least $A$ sites, $u+zv$
agrees with a tuple of $C_k$ words and $u,v$ do not both admit such tuples
on that set. All rows must use the same set.

Take $0\le s\le A-k-1$. Form a **scalar** space, using every row $w$ of
either $u$ or $v$ and coordinatewise products,
$$
U=C_{k+s}+\operatorname{span}\{x^a w:0\le a\le s\},\qquad
D=\dim U,\qquad d=D-(k+s).
$$

1. Every bad witness, extended to the full agreement set of its decoding
   tuple, has error weight $t$ satisfying
   $d\ge 1+\min(s+1,t)$.
2. If $D<n$ and $d\le s+1$, then the number of distinct bad scalars is at most
   $$
   \left\lfloor\frac{d}{\max(1,d-e)}\right\rfloor.
   $$

Consequently, for a budget $B\ge s+1$, more than $B$ bad scalars require
$D\ge\min(n,k+2s+2)$. One can use this condition to discard candidate
pairs before enumerating scalars or agreement sets. At $n=2^{30}$,
$k=2^{29}$ and the [first unresolved first-prime error count](full-prize-review.md)
$e=268{,}435{,}457$, take $s=A-k-1=268{,}435{,}454$. The budget is $n$.
Then $k+2s+2=n-2$. This calculation gives no exclusion of pairs of larger
rank and entails no computation of a production-size matrix.

## Proof

Extend the agreement set of a bad witness to the full set $S$ of matches
with its tuple $f$. Joint decoding on $S$ would restrict to the original
witness, so badness persists. Write $r=u+zv-f$, and let $T$ be the union
of the row supports of $r$, of size $t$.

The restriction of $U$ to $S$ has dimension at least $k+s+1$. Otherwise
it equals $C_{k+s}|_S$, since $|S|\ge k+s+1$. Every input row on $S$
would then be represented by some polynomial $P$ of degree below $k+s$.
If $\deg P\ge k$, the shift $a=k+s-\deg P$ lies in $[1,s]$.
The polynomial $X^aP$ has degree $k+s$ and cannot coincide on $S$ with
a polynomial of smaller degree. Thus every row would have degree below
$k$, contradicting badness.

All shifts through $s$ of the rows of $r$ belong to $U$ and vanish on $S$,
since the shifts of each row of $f$ belong to $C_{k+s}$. On any subset of
$T$ of size $\min(s+1,t)$ these shifted rows span the entire coordinate
space. Indeed, for each selected site choose a row nonzero there and
multiply by a polynomial of degree at most $s$ isolating that site among
the selected sites, normalized by the row value. This proves the first
inequality by rank-nullity.

Now suppose $D<n$ and $d\le s+1$. The first inequality forces $t\le d-1\le s$
for every bad witness. The same isolation on all of $T$ then places the
individual coordinate vectors at $T$ in $U$. Let $E$ be the set of all
sites whose coordinate vectors lie in $U$. Its size is at most $d$.
Indeed, restriction to the complement of $E$ has dimension $D-|E|<n-|E|$
and contains a code of dimension $\min(k+s,n-|E|)$. In particular
$k+s\le D-|E|$.

If there are no bad labels, the bound holds. If there is only one, then
$d\ge1$ and the displayed bound is at least one. Otherwise take witnesses
for two distinct labels. Their tuples give two linear equations that solve
for tuples $f_0,f_1$ from $C_k$ representing $u,v$ off $E$. The union $J$
of the supports of $u-f_0,v-f_1$ is contained in $E$. Every generator of
$U$ lies in the sum of $C_{k+s}$ and the space supported on $J$, so
$d\le|J|\le|E|\le d$. In particular $J=E$.

For any bad witness, $|S\setminus E|\ge A-d\ge k$. Therefore its
tuple must be $f_0+zf_1$ by interpolation. It agrees off $E$. It must
also agree on at least one site of $E$ for badness, and on at least
$d-e$ such sites to reach $A$. At each $i\in E$ the equation
$(u-f_0)_i+z(v-f_1)_i=0$ holds for at most one scalar because the two
vectors are not both zero. Charging these disjoint sites gives the bound.

## Why the rank assumption stops at $s+1$

For any $n\ge k+2s+3$, take a set $J$ of $s+3$ sites and put
$v=1_J$, $u=-x1_J$. Their shifts through $s$ span the powers
$1,x,\ldots,x^{s+1}$ restricted to $J$ and extended by zero.
This space has dimension $s+2$ by Vandermonde and meets $C_{k+s}$
trivially, since its elements vanish at $n-s-3\ge k+s$ sites.
Thus $d=s+2$ and $D<n$.

At $e=s+2$, each of the $s+3$ distinct labels $z=x_i$ for $i\in J$
has a zero decoder on the complement of $J$ together with $i$.
On that set $v$ is zero at at least $k$ sites and one at $i$, so
the witness is nonjoint. The proposed extension of the bound would
allow only $s+2$ labels. This disproves that extension even for smooth
grids. It does not establish the maximum in the next rank class.

## Reproduction

Run `python3 scripts/probes/probe_shifted_pair_rank.py`. On the full grids
$(p,n,k)=(3,3,1),(5,5,1),(5,5,2)$, subtraction of codewords normalizes
the first $k$ coordinates to zero. Independent nonzero scalings of the
two words merely relabel the scalars and preserve the ranks. The resulting
**25,698** pair classes exhaust these scalar cases. One calculation tries
every scalar and every codeword and checks joint decoding directly. The
other interpolates on every $k$-set and compares the resulting label and
error-weight sets. The rank test uses separate row reduction. There were
**6,460** applicable pair, shift and radius combinations for the second
bound, with **2,234** positive equalities.

On $\mu_{16}$, $k=4$, $s=3$, interpolation over all $k$-sets gives the
same counts over $17,97,257,1009,65537,2013265921$, both benchmark primes
and the BLS scalar prime. Entries omitted after the indicated prefix are
zero.

| $u$ | $v$ | $d$ | $e$ | Bad scalars | Bound |
|---|---|---:|---:|---:|---:|
| Zero | $x^4$ | 1 | 0 | 1 | 1 |
| $(0,1,2,3)$ | Four ones | 4 | 3 | 4 | 4 |
| $(0,0,1,1)$ | Four ones | 4 | 2 | 2 | 2 |
| $-x$ on six sites | Six ones | 5 | 5 | 6 | Outside the rank hypothesis |

The last row instantiates the obstruction above with $s=3$.
The prime sweep checks these fixed examples only.
