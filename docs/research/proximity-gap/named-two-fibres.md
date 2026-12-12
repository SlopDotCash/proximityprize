# Sharing the common roots between two fibres

At length $n=2^{30}$ and dimension $k=2^{29}$, every multiplicative
coset of order $n$ over either [named field](full-prize-review.md)
admits a single received word with the following closed list at every
positive interleaving width.

| Field | Budget | Distinct messages at least | Errors at most |
|---|---:|---:|---:|
| First | 1,073,741,824 | 1,073,859,986 | **494,925,579** |
| Second | 2,147,483,648 | 2,148,851,898 | **494,927,053** |

These upper bounds on first failure improve the
[first](named-cubic-opposite.md) and [second](named-pole-transport.md)
half-rate constructions by one site each. Moving some common zeros
to the opposite fibre frees enough sites at the pole to serve sixteen
additional classes of messages.

## Two disjoint collections

Normalize to the subgroup and put $h=n/128$. Use a primitive 128th
root $\zeta$. As in the [full-phase count](named-pole-transport.md),
take 68-element supports $T$ of exponents outside $0,64$, with
three selections on each oriented negative-doubling path and fixed
expansion phase $S$ modulo 128. Write $L_T(Y)=\prod_{i\in T}(Y-\zeta^i)$.
The common remainder modulo $D(Y)=Y(Y^3-1)$ follows from
$$
L_T(Y)\equiv(-Y)^{124}\zeta^S(Y^{64}+1)^3\pmod{Y^3-1},
\qquad L_T(0)=\zeta^{2S}.
$$

Use the inverse-pair tree rooted at first exponent 32. Its first
components have children $-i/2$ and $-i/2+64$ modulo 128 at even
$i$, and the second components are the negatives of the first.
Write $a_i,b_i$ for the selection bits of $i,-i$,
$x_i=a_i+b_i$ and $d_i=a_i-b_i$. The cost $C$ is the sum of
$|x_l-x_r|$ over all sibling pairs $l,r$.

For the opposite fibre, select the $K$ most populous signed
difference labels at $C\le4$, using the full-phase histogram at
$S/2$ modulo 64. Each label fixes $L_T(-1)$ by the
[signed opposite identity](named-cubic-opposite.md). For the pole
fibre use only $C>4$. The two collections are therefore disjoint.

At the pole $L_T(1)$ is fixed and nonzero. With
$c_i=(1+\zeta^i)/(1-\zeta^i)$ we have $c_{-i}=-c_i$ and
$$
\frac{L'_T(1)}{L_T(1)}=\frac{68+\sum_i d_i c_i}{2}.
$$
Thus a fixed vector $d$ suffices for a common derivative.
The first components immediately above the leaves form
$A=\{2,10,\ldots,122\}$. For each $j\in A$ put
$q=j-S\pmod{128}$. For both phases below, $q\in A$ and $q\ne j$.
Set $d_j=1$, $d_q=-1$, and on their respective children prescribe
the negative of the parent's difference. Set all other differences
to zero. The sixteen patterns are distinct. For siblings $l,r$
under $i$ we have $\zeta^r=-\zeta^l$ and $\zeta^{2l}=\zeta^{-i}$,
so $c_l+c_r=-2c_i$. The statistic is therefore $3(c_j-c_q)$.
Even if two derivative values coincided, their supports would
still be disjoint.

Common selections cancel in the expansion phase, since opposite
exponents have opposite expansion weights. Leaves contribute zero
and a parent of leaves contributes its own exponent. This fixes
the phase at $j-q=S$. To count each pattern, tabulate the two
oriented path sums, size, root occupancy and $\min(C,5)$ in each
subtree. At a leaf record every allowed pair of bits with zero cost.
At an internal node combine child entries with matching path sums
in each orientation and add the local bits to those sums and the
size. Add the child costs and the absolute difference of their
occupancies, capping again at five. Multiply child counts and sum
over choices. The decomposition into a root and two subtrees is
unique. Keep path sums $(3,3)$ and size 68 at the root.

| $S$ | $K$ | Opposite supports | Per pattern, all costs | Per pattern, $C>4$ | Extra sites $g$ |
|---:|---:|---:|---:|---:|---:|
| 8 | 3,640 | 1,069,928,658 | 248,937 | 245,708 | 2,294 |
| 64 | 10,214 | 2,144,218,842 | 299,786 | 289,566 | 820 |

## One received word

For either row choose a representative locator $R$. Choose a monic
$H(X)$ with simple roots at $h-16g$ sites over $X^h=1$ and $16g-1$
sites over $X^h=-1$. Define
$$
Q_T=(R-L_T)/D,\qquad P_T(X)=H(X)Q_T(X^h).
$$
Monicity and the common remainder give $\deg Q_T\le63$ and hence
$\deg P_T\le64h-1$. Distinct supports give distinct polynomials.

Away from these two fibres receive $H(x)R(x^h)/D(x^h)$, defined
since the only cube root in $\mu_{128}$ is 1. Receive zero at
the roots of $H$. On the free sites give each class $g$ disjoint
positions in its own fibre and receive $H(x)Q_T(x^h)$ for any
member of that class. This is well-defined at $-1$ by the common
locator value, and at $1$ by
$Q_T(1)=(R'(1)-L'_T(1))/3$. There are $16g$ free pole sites and
$h-16g+1\ge Kg$ free opposite sites. Fill any unused sites arbitrarily.

Each message agrees on the $68h$ sites of its support, the $h-1$
common roots and its $g$ assigned positions. These sets are disjoint.
Rescaling the input handles every coset and repeating the scalar
row handles every positive width.

Run the [integer verifier](../../../scripts/probes/named_two_fibres.py)
with assertions enabled.

    python3 -B scripts/probes/named_two_fibres.py

The proof is written with exact finite counts. No optimality or
matching list safety bound is claimed.
