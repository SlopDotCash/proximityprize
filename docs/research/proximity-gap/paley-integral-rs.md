# Paley discrepancy as concentration of integer Reed–Solomon words

The [translate list problem](paley-labeled-row-decoding.md) keeps the signs but is about a binary code. Here there is a direct reduction to an ordinary Reed–Solomon code over the prime field. Its metric matters. One has to control the distribution of the **integer values** of short lifts, including the locations of parity changes. Agreement counts alone lose that information.

## A formulation with no character sums

For an odd prime $p$ put $d=(p-1)/2$ and $I=\mathbb F_p\cup\{\infty\}$. Let $\Lambda_p$ be the integer vectors on $I$ for which there exists a polynomial $F\in\mathbb F_p[X]$ of degree at most $d$ with
$$
         f_t\bmod p=F(t)\quad(t\in\mathbb F_p),\qquad
         f_\infty\bmod p=[X^d]F .
$$
For $f\in\Lambda_p$ write
$$
      n=\frac1p\sum_{i\in I}f_i^2,\qquad
      D(f)=\{i\in I:f_i\not\equiv n\bmod 2\}.
$$
Then $n$ is an integer and $|D(f)|\le n$. The [prime-field discrepancy conjecture](paley-discrepancy-strategy.md) is equivalent to the following assertion.

For each $\epsilon>0$ there exists $\eta>0$ such that for all sufficiently large primes and all $f\in\Lambda_p$ with $p^\epsilon\le n\le p+1$ and $|D(f)|=n$,
$$
                       \sum_{i\in D(f)} f_i^2\le n^3p^{-\eta}.        \tag{1}
$$

The criterion is unchanged if the restriction $|D(f)|=n$ is dropped. In that stronger formulation $D(f)$ on the left can even be replaced by any set of at most $n$ coordinates. These formulations can use different saving exponents. **Estimate (1) remains open.** The formal lattice theorem below identifies the code and the norm exactly.

## An orthogonal integer basis

Use the symmetric matrix
$$
 C_{t,u}=\chi(t+u),\qquad C_{\infty,u}=C_{u,\infty}=1
          \quad(t,u\in\mathbb F_p),\qquad C_{\infty,\infty}=0 .
$$
Reflection of the finite columns changes sums into differences. Each column has exactly one zero, at the reflection $\iota(u)=-u$ with $\iota(\infty)=\infty$. This is the Paley conference construction up to signed permutations. For context [Etzion, Vardy and Yaakobi, Theorem 4 and Conjecture 5](https://arxiv.org/pdf/1210.5725#page=6) study codes from general conference matrices. The identification here uses the actual Paley entries.

The two-point identity gives $C^2=p\,{\rm Id}$ over the integers. Indeed two distinct finite columns have finite inner product $-1$, by summing the character of $(t+u)/(t+v)$ over the complement of its pole. The last entry contributes one. Every finite column sums to zero on finite sites and every column has squared norm $p$.

Reduction modulo $p$ puts each finite column in the extended Reed–Solomon code via $F(X)=(X+u)^d$ by Euler's criterion. The last column corresponds to $1$. For every two degree-at-most-$d$ polynomials the extended evaluations have zero inner product in the field, since
$$
        \sum_{t\in\mathbb F_p}F(t)G(t)=-[X^{p-1}] (FG)
                                     =-([X^d]F)([X^d]G).
$$
Indeed all monomials of degree less than $p-1$ sum to zero, including the constant. Thus for any $f\in\Lambda_p$ the vector $c=Cf/p$ is integral, and $Cc=f$. Consequently
$$
        \boxed{\quad \Lambda_p=C\mathbb Z^{p+1},\qquad
          f=Cc\ \Longrightarrow\ n=\sum_i c_i^2.\quad}              \tag{2}
$$
In particular the expansion is unique. This proves that the reduced column span is the full extended code. That code has dimension $d+1$ by interpolation and minimum distance $d+2$ by counting zeros including infinity. A degree-$d$ polynomial with $d$ distinct field roots attains the distance. This concerns the Paley family only.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyIntegralRS.lean) treats $I$ as `Option (ZMod p)`, with `none` at infinity. The main statements are `twice`, `energy` and `lift_iff`. The theorems `parity` and `defect_bound` check the support test below.

## Reading support from the lift

All entries other than the one zero per row are odd. Therefore
$$
             f_t\equiv n-c_{\iota(t)}\pmod 2 .
$$
Each odd coefficient costs at least one unit in $\sum c_i^2$ and each nonzero even coefficient costs at least four. Hence $|D(f)|\le n$ with equality exactly when $c$ has entries in $\{-1,0,1\}$. In that case $D(f)=\iota(\operatorname{supp} c)$. The maximizing parity condition allows a single vector to specify both the signed input and the sites on which its output is tested.

For $n<p/2$, all $2^n\binom{p+1}n$ vectors from such choices of $c$ have different reductions, since every output lies between $-n$ and $n$ and the expansion is unique. They all lie on the sphere of squared radius $pn$. Counting words in the ball around zero therefore cannot give a small list at this radius. The question concerns which coordinates carry their energy.

## Why (1) suffices

Take arbitrary subsets $A,B\subseteq\mathbb F_p$ of the same size $m\ge p^\epsilon$ and $X=A\cup B$. For signs $s_u$ on $X$ put $c_{-u}=s_u$ and all other coefficients zero. Then $D(Cc)=X$ and $m\le n=|X|\le2m$. On $A$ set $s_u=1$ and on $X\setminus A$ choose independent uniform signs. At each $t\in B$ the expectation of $f_t$ is exactly $\sum_{u\in A}\chi(t-u)$. Jensen's inequality and (1) give
$$
 \left|\sum_{t\in B,u\in A}\chi(t-u)\right|^2
          \le m\,\mathbb E\sum_{t\in X} f_t^2
          \le 8m^4 p^{-\eta}.
$$
Averaging over uniform $m$-subsets of the larger side handles unequal sizes with the same relative bound. The constant is absorbed by reducing the exponent.

## Why discrepancy gives the stronger formulation

Take any lift of squared norm $pn$, with $p^\epsilon\le n\le p+1$, and any $B$ of size at most $n$. Use (2). Integrality gives $\sum_i|c_i|\le n$ and $|f_i|\le n$. Choose output signs so that the signed sum on $B$ is $\sum_{t\in B}|f_t|$. At most $n+n\sqrt n$ of the absolute sum comes from the row and column at infinity, since $|c_\infty|\le\sqrt n$.

For finite entries, split the output by sign. Split the coefficients into their two signs and positive integral levels $j\ge1$, counting $|c_i|\ge j$ once at level $j$. Let $K=\lceil p^{\epsilon/2}\rceil$. The union of all input levels of size below $K$ contains at most $2K$ sites by nesting separately in each sign. Their total coefficient mass is at most $\sqrt{2Kn}$ by Cauchy–Schwarz. The two small output classes cost at most $2Kn$. All remaining pairs of levels have the conjectured power saving, say $p^{-\delta}$, by discrepancy at exponent $\epsilon/2$. Summing them costs at most $n^2p^{-\delta}$. Hence
$$
  \sum_{t\in B}|f_t|\le n+n\sqrt n+n\sqrt{2Kn}+2Kn+n^2p^{-\delta}.
$$
This saves a fixed power over $n^2$. Multiplying by $\max_t|f_t|\le n$ proves the stronger assertion.

## Small Lee weights

For centered lifts the absolute sum is the Lee weight. The [low-weight classification](paley-lee.md) uses (2), parity, the minimum distance and elliptic traces to describe all weights below $3(p-1)/2$ for $p\ge13$ and all words up to $2p-O(\sqrt p)$ with an appropriate absolute constant. A [separate rounding argument](paley-integral-concentration.md) works with any fixed absolute sum budget $Kp$ and arbitrary lifts. The [periodic staircase estimate](paley-periodic-staircase.md) eliminates the remaining square-root branch for fixed $K$ and gives a [longer classification](paley-lee-gaps.md) up to $35p/16-D\sqrt p$ for large primes and an absolute $D$.

## Checks and limitation

The [finite verifier](../../../scripts/probes/probe_paley_integral_rs.py) checks eight Gram matrices, all 2,535 extended codewords at primes 3, 5 and 7, and the norm and parity assertions on 40,528 short coefficient vectors. The discrepancy equivalence is a written argument. The half-rate code here evaluates on the entire projective line and the test depends on integer lifts. The prize's Hamming list bounds for the designated puncturings do not imply (1).

~~~sh
python3.12 -B scripts/probes/probe_paley_integral_rs.py
~~~
