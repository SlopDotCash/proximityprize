# When a cubic ratio can be lifted

Let $p>2^{254}$ be prime with $256\mid p-1$. Let $A,B$ be two
sets of the same size at most three on $\mu_{256}$. For two distinct
labels $x,y$ outside both sets, put $L_A(Z)=\prod_{a\in A}(Z-a)$.

**Theorem.** If $L_A(x)L_B(y)=L_A(y)L_B(x)$ in the field, the
same equation holds on the corresponding complex roots. It thus
survives odd powering, rotation and reduction at every split prime.

This replaces the BLS lattice input for pairs and triples in the
[physical descent argument](list-physical-descent.md). It does not
prove the higher-degree version of the [BLS transfer](list-fibre-directions.md#1-moving-a-pencil-between-fields).
It uses an exact finite certificate.

## 1. Why the determinants are small

A ratio of locator evaluations is a projective point. A new
coincidence after reduction means that a determinant with two such
points as rows must have large norm. Bounding a determinant by the
product of its row lengths is useful for an unusual reason here.
It allows us to examine each triple on its own, before pairing any
of them. Most rows cannot participate in any new coincidence.

Rotate $x$ to 1 and choose a generator so that $y$ has exponent
$d=1,2,4,\ldots,128$. This only uses the factorization of the old
exponent difference as $d$ times an odd number. Lift the chosen
generator to $\zeta=\exp(2\pi i/256)$ and identify sets with their
exponents. Put
$$
 P_T=\prod_{i\in T}(1-\zeta^i),\qquad
 Q_T=\prod_{i\in T}(1-\zeta^{i-d}),\qquad
 \Delta=P_A Q_B-P_B Q_A.
$$
The common factors of $y$ in the locator equation cancel. Both terms
in $\Delta$ have the same number of chords and the same sum of
chord exponents modulo 256. Therefore complex conjugation multiplies
the determinant by a root of unity. If it vanishes on reduction and
is nonzero over the complex numbers, its absolute norm is divisible
by $p^2$, since it vanishes at the two distinct conjugate primes.

### A direct check for pairs

For $A,B$ of size two, write $s_T,t_T$ for their sum and product
on the original circle. Dividing the original cross difference by
$x-y$ gives
$$
 (s_A-s_B)xy+(t_B-t_A)(x+y)+s_Bt_A-s_At_B.
$$
It still vanishes at the two conjugate primes since $x-y$ is a unit
there. All 128 complex conjugates have modulus at most 12 by expansion.
But $12^{128}<2^{508}<p^2$. This proves transfer for pairs without
a numerical enumeration. Singletons follow by cancellation or by
padding with a common site.

The same reasoning applied to the equation
$L_A(x)/L_A(y)=1$ or $x/y$ is also available by comparison with
a known pair of that ratio when one exists. In particular the
large product and antipodal buckets in the
[pair classification](list-reciprocal-matching.md#3-read-1-backwards)
are given by explicit formulas over all these fields. The partitions
of the remaining pairs by equality of ratios are identical to those
over BLS. Hence their double-bucket counts are unchanged.

## 2. A height for each triple

Use the valuation at the unique prime over 2, normalized to take
value one at $1-\zeta$. Then
$\nu(2)=128$ and $\nu(1-\zeta^i)=w(i)=2^{v_2(i)}$ for
$i\ne0\bmod256$, by the [chord norm identity](list-uniform-anchor.md#1-the-norm-forces-separation).
For a triple $T$ put
$$
 e_T=\min\left(\sum_{i\in T} w(i),\sum_{i\in T} w(i-d)\right),
 \quad
 H_T=2^{-e_T}\prod_{u=1,3,\ldots,127}
   \left(|\sigma_u(P_T)|^2+|\sigma_u(Q_T)|^2\right)
$$
where $\sigma_u(\zeta)=\zeta^u$. Necessarily
$\nu(\Delta)\ge e_A+e_B$. By the two-row determinant bound, a new
coincidence would imply
$$
 2^{508}<p^2\le |N\Delta|/2^{e_A+e_B}\le H_A H_B. \tag{1}
$$

At $d=128$ the denominator of each individual ratio
$(1-\zeta^i)/(1+\zeta^i)$ has valuation $w(i)\le64$. The ratio
differs from one by a number of valuation at least $128-w(i)\ge64$.
Consequently $\nu(\Delta)\ge e_A+e_B+64$, so (1) requires
$H_AH_B>2^{572}$ in this case.

## 3. Integer verification

Run the [verifier](../../../scripts/probes/probe_list_ratio_height.py)
with its [height sieve](../../../scripts/probes/probe_list_ratio_height.cpp)
from the repository root.

~~~sh
python3 -B scripts/probes/probe_list_ratio_height.py
~~~

The verifier supplies upper bounds for $2^{18}|1-\zeta^i|^2$ rounded
up, using the half-angle recursion of the
[uniform anchor replay](../../../scripts/probes/probe_list_uniform_anchor.py).
The squared diameter is exactly four. At each complex place the two
triple products of these bounds have sum at most $2^{61}$ and hence
fit in unsigned 64-bit arithmetic. To upper bound the base-two log
of a positive integer $x$, set $b=\lfloor\log_2 x\rfloor$ and
$m=\lfloor 1024x/2^b\rfloor$. Use
$$
 b+\lceil 1024\log_2((m+1)/1024)\rceil/1024.
$$
Each table entry is checked by taking the 1024th power with integers.
Subtract 54 per place for the scaling, and subtract $e_T$ once from
the sum. This gives an upper bound $h_T$ on $\log_2 H_T$.

At each spacing the sieve visits all $\binom{254}3$ triples. It
checks $h_T<286$ at the antipode, finishing that case. Elsewhere it
checks $h_T<274$, so one may discard every triple with $h_T<234$.
The remaining unordered pairs of different triples with
$h_A+h_B\ge508$ are checked directly.

| $d$ | Retained triples | Pairs checked | Maximum bit length of $\lvert N\Delta\rvert/2^{e_A+e_B}$ |
|---:|---:|---:|---:|
| 1 | 2368 | 37276 | 461 |
| 2 | 2096 | 26199 | 463 |
| 4 | 1798 | 2532 | 456 |
| 8 | 806 | 0 | — |
| 16 | 170 | 0 | — |
| 32, 64 | 0 | 0 | — |

For the norm calculation let $I$ be the multiset union of $A$ and
$d-B$. Then $P_I-\zeta^{3d} Q_I$ equals
$-\zeta^{3d-\sum B}\Delta$. This follows by reversing the three
chords coming from $B$. Exchanging $A,B$ replaces $I$ by $d-I$.
Thus either representative works for caching. To compute an
absolute norm, start with the coefficient array modulo $Z^{128}+1$.
Replace $f(Z)$ by $f(Z)f(-Z)$ in the variable $Z^2$, reducing the
modulus degree by half each time. The two roots above each squared
root have just been multiplied together. After seven steps the
absolute value of the remaining integer is the required norm.
Every computed value is too small for (1).

The proof of the determinant bound and the use of valuations are
written arguments. The integer enumeration is not formalized in Lean.
