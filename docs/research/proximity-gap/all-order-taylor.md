# Exact Taylor ranks at arbitrary derivative order

Jacobi–Trudi determinants give a uniform family of integer pivots for
the [order-four compression argument](taylor-compression.md). The
construction below works at every positive order, including a separate
cap on the last derivative. It computes the local rank when all powers
of the site variable are available. For a finite coefficient cutoff
this is an upper bound, with possible further savings across sites as
in [simultaneous rank](simultaneous-rank.md).

## 1. The weighted evaluation theorem

Fix integers $s\ge1$, $t,c\ge0$ and $0\le M\le W$. Define the band
$$
 P=\left\{x\in\mathbb N^s\ \middle|\
 t\ge x_1\ge\cdots\ge x_s,\quad x_s\le c,\quad
 M\le\sum_j x_j\le W\right\}.
$$
For each coordinate in order $s,s-1,\ldots,1$, hold the others fixed
and replace every fiber of size $n$ by $0,\ldots,n-1$. Call the final
set $E$. For $e\in\mathbb N^s$ write
$$
 D_i=\sum_{j=i}^s e_j,\qquad
 A_i=\sum_{j=i}^s(j-i)e_j,\qquad q(e)=\sum_{j=1}^s je_j.
$$

**Theorem.** The integer matrix with rows $x\in P$, columns $e\in E$
and entries $\prod_j\binom{x_j}{e_j}$ has determinant $\pm1$.
Over any field the matrix on the same rows with **all** nonnegative
columns of weight $q(e)<y$ has rank
$$
                 \#\{e\in E\mid q(e)<y\}.                  \tag{1}
$$
This holds for every integer $y$. In characteristic zero or characteristic
greater than $W$ it also gives the rank for ordinary polynomial
evaluation of weight below $y$, with variable weights $1,\ldots,s$.
Indeed each coordinate lies in $[0,W]$. Binomial indices above $W$
give zero columns, and reduction modulo $\prod_{i=0}^W(X_j-i)$ lowers
the weight of higher powers. On the remaining indices the change to
falling factorials is triangular with invertible factorials.

## 2. Computing the compressed set

At $s=1$ the band is an interval, so $e_1$ is accepted exactly when
$M+e_1\le\min(t,c,W)$. Assume $s\ge2$. Put $w=W-M$, $C=c-e_s$.
Reject if $C<0$ or $e_s>w$. For integers $z\ge0$ let
$$
 f_j(z)=(s-j)z+\min(z,C),\qquad
 f_j^{-1}(h)=\min\{z\ge0\mid f_j(z)\ge h\},
$$
using infinity for an empty set. For $j<s$ the inverse is
$$
 \max\left(0,\left\lceil\frac{h}{s-j+1}\right\rceil,
               \left\lceil\frac{h-C}{s-j}\right\rceil\right).
$$
At $j=s$ it is $\max(0,h)$ if $h\le C$, and infinity otherwise.

Set $a_s=0$. In descending order from $s-1$ through $1$ compute
$$
 a_i=\max\left(a_{i+1},
       f_{i+1}^{-1}\left(D_i+\sum_{j>i}a_j-w\right)\right).
$$
Reject any infinite value. Finally replace $a_1$ by
$\max(a_1,f_1^{-1}(M-A_1))$. Then
$$
 \boxed{e\in E\ \Longleftrightarrow\
          D_1+a_1\le t,\qquad q(e)+\sum_j a_j\le W.}       \tag{2}
$$
Write $t_{\min}(e,M)=D_1+a_1$ when the second inequality and all
preliminary tests hold, and infinity otherwise. For $s=1$ use the
interval rule above.

### Proof by successive fibers

Before the final replacement of $a_1$, set
$B_i=\sum_{j=i}^s(D_j+a_j)$. Fix the coordinates before $i$, of sum
$S$, and let $b$ bound $x_i$ from above. This is the previous coordinate
or $t$ at the first step. We claim the suffix after compression accepts
$e_i,\ldots,e_s$ exactly when
$$
 b\ge D_i+a_i,\qquad S\le W-B_i,\qquad
 S+A_i+f_i(b-D_i)\ge M.                                    \tag{3}
$$
At $i=s$ these conditions and the preliminary tests say precisely that
$[\max(0,M-S),\min(b,c,W-S)]$ has at least $e_s+1$ entries.

Apply (3) at $i+1$ with preceding sum $S+x_i$ and bound $x_i$.
The admissible $x_i$ form an interval with upper endpoint
$\min(b,W-S-B_{i+1})$. Both lower requirements are increasing tests
in $x_i$. For at least $e_i+1$ entries they must hold at each of
$b-e_i$ and $W-S-B_{i+1}-e_i$. Writing $z=x_i-D_{i+1}$, the two tests are
$$
 z\ge a_{i+1},\qquad S+A_i+f_i(z)\ge M,
$$
since $A_i=D_{i+1}+A_{i+1}$. At the second candidate
$z=W-S-B_{i+1}-D_i$, the latter test becomes
$$
 f_{i+1}(z)\ge D_i+\sum_{j>i}a_j-w
$$
by $f_i(z)=z+f_{i+1}(z)$ and $B_{i+1}=A_i+\sum_{j>i}a_j$.
Thus this candidate requires exactly $z\ge a_i$, or $S\le W-B_i$.
At the first candidate $z=b-D_i$, we may strengthen $z\ge a_{i+1}$
to $z\ge a_i$ since the smaller of the two candidates also satisfies
both tests and $f_{i+1}$ is nondecreasing. More explicitly, if the
first candidate is smaller then $S+A_i+z$ is at most its value at
the second, giving the same lower bound on $f_{i+1}(z)$.
This proves (3).

At $i=1$ and $S=0$ both candidate values of $z$ must also be at least
$f_1^{-1}(M-A_1)$. Incorporating this in $a_1$ gives (2), using
$\sum_i D_i=q(e)$.

## 3. Integer pivot factors

Represent a point $x$ by $X^x$. Its expansion at $X_j=1$ has precisely
the binomial coefficients in the theorem. Order expansion exponents
increasingly by $(q(e),e_s,\ldots,e_1)$. The order is additive, so
first exponents add and first coefficients multiply under products.

Put $z_0=1$, $z_j=X_1\cdots X_j$ for $1\le j\le s$, and $z_j=0$ for
$j<0$. For any partition $\lambda=(h,i_1,\ldots,i_N)$ with
$h\ge i_1\ge\cdots\ge i_N\ge1$ and $h+N\le s$, use the determinant
$$
          F_\lambda=\det(z_{\lambda_a-a+b})_{a,b=1}^{N+1}. \tag{4}
$$
The case $N=0$ gives $z_h$. In each nonzero determinant term the
exponents form a weakly decreasing tuple with first coordinate at most
$N+1$ and sum $h+\sum_j i_j$. This follows by summing the indices of
the $z$ factors. Only row one can use index $s$, and only if $h+N=s$.
The last coordinate is therefore at most $\mathbf1_{h+N=s}$.

The first expansion monomial is $\prod_j(X_{i_j}-1)$ with coefficient
one. To prove it, subtract column $b-1$ from column $b$ in descending
order $b=N+1,\ldots,2$. A changed entry of positive index $r$ becomes
$z_{r-1}(X_r-1)$, an index-zero entry is one and negative entries vanish.
A surviving permutation term has least weight equal to the sum of its
indices outside column one. The sum of all indices is fixed and the
first-column indices strictly decrease down the rows. Hence least
weight requires using row one in column one. Among the remaining
permutations, the first moved row gets a strictly larger index than
its diagonal index. Earlier rows are unchanged and all subsequent
diagonal indices are at most that row's diagonal index. Thus the
reverse-coordinate tie order puts this term after the diagonal.
The diagonal yields the claimed unit coefficient.

## 4. Building a pivot for every compressed point

Fix an accepted $e$ with $s\ge2$. Take $a_1$ determinants, initially
with first parts and limits
$$
 h_b=\#\{i\mid a_i\ge b\},\qquad r_b=s-\mathbf1_{b>C},
                    \qquad 1\le b\le a_1.
$$
We have $1\le h_b\le s-1$ since $a_s=0$. Each determinant accepts up
to $r_b-h_b$ additional parts of sizes at most $h_b$. Assign $e_i$
copies of each $i$ in descending order of size to any such available
places, leaving a copy free if no place is available.

For $i<s$ the total capacity eligible for size $i$ is
$$
 \sum_{b\le a_i}(r_b-h_b)
 =f_{i+1}(a_i)-\sum_{j>i}a_j\ge D_i-w .
$$
Indeed $\sum_{b\le a_i}h_b=i a_i+\sum_{j>i}a_j$. For $i=s$ capacity
is zero and $e_s\le w$. Since the sets of eligible places expand as
$i$ decreases, at each step either no new copy is free or all eligible
places are occupied by sizes at least $i$. In the second case the total
free count is $D_i$ minus that capacity. Thus the final free count
$u$ is at most $w$.

Use (4) for each determinant with its assigned parts in descending
order. For every free copy of size $i$ use $z_i-z_{i-1}$, whose first
expansion monomial is $X_i-1$. The product has first exponent $e$
and coefficient one. Put $Q=q(e)+\sum_i a_i$. The support sums lie in
$[Q-u,Q]$. To reach the lower band endpoint increase the first parts
by a total of $g=(M-Q+u)_+$, using spare capacity. There is enough since
$$
 \sum_b r_b-\sum_b h_b-(D_1-u)
 = f_1(a_1)-\sum_i a_i-D_1+u\ge M-Q+u
$$
by $A_1=q(e)-D_1$. The increase preserves the assigned parts and
first expansion exponent. The new maximum is $\max(Q,M+u)\le W$.
The first coordinate costs at most $a_1+D_1\le t$ and the last at
most $C+e_s=c$ since only the first $C$ determinants may reach index
$s$. This constructs a polynomial supported on $P$.
At $s=1$ use $X_1^M(X_1-1)^{e_1}$ directly.

Compression preserves cardinality. The integer combination matrix
of these polynomials times the square binomial matrix on $E$ is unit
triangular, so both determinants are units. The combinations are
therefore a row basis over every field. On restricting to weight
below $y$, rows with first weight at least $y$ vanish and the other
rows remain independent on their first columns. This proves (1).

## 5. From a single band to the full local rank

Consider the enlarged local substitution at the translated origin
$$
 Y_0=TU_0,\qquad Y_i=U_{i-1}+TU_i\quad(1\le i\le s)
$$
modulo $T^m$, with all coefficient powers of $T$ allowed. Cap total
jet degree by $v$, derivative weight by $W$ and last degree by $c$.
All caps and $m$ are nonnegative integers. Write $Z$ for the number
of jet monomials and $P_1$ for their total-degree sum. Let
$\tau(z)=z_+(z_++1)/2$. The exact rank is
$$
\boxed{\displaystyle
 R=mZ-P_1+
 \sum_{\substack{e_s\le c,\ q(e)\le W\\D_1\le v}}
 \left[
 \tau(v-m-q(e))+
 \sum_{M=1}^W
 \left(v+1-\max(t_{\min}(e,M),m+q(e)+1-M)\right)_+
 \right].}                                                 \tag{5}
$$
Infeasible minima contribute zero. The formula uses integral binomials
and holds in every characteristic.

Here are details of the two projections in the
[Taylor band argument](telescoping-quotient.md#initial-rank-in-the-auxiliary-space).
Group by total degree $t$ and $y$ equal to derivative weight minus
coefficient exponent. Outputs $T^jU^\beta$ satisfy $|\beta|=t$ and
$\mathrm{wt}(\beta)-j=y-t$, so groups are disjoint. Use rescaled
inputs $H_i=T^iY_i$ with common shift $T^{-y}$ and the basis
$V_i=\sum_{j=0}^i(-1)^jH_j$. The triangular changes preserve the capped
homogeneous space and $V_i$ substitutes to $(-1)^iT^{i+1}U_i$.
Let $A,B$ project onto coefficients of weight below $y,M=m+y-t$
in the $H,V$ bases respectively. The allowed inputs form $\ker A$,
since the original coefficient exponent is nonnegative. Precisely
the $B$ coordinates survive truncation on this kernel. The rank is
$$
 \operatorname{rank}(B|_{\ker A})
 =\operatorname{rank}B-\operatorname{rank}A+
   \operatorname{rank}(A|_{\ker B}).
$$

Dehomogenize at $H_0=1$ and set $X_i=V_i/V_{i-1}$ near $H_1=\cdots=H_s=0$.
Then $X_i-1=(-1)^iH_i/V_{i-1}$. This is an invertible formal coordinate
change preserving the filtration by minimum weight, since its diagonal
terms are signed $H_i$ and the corrections have higher weight.
Thus low coefficients can be computed in $X_i-1$ without changing
their rank. A $V$ monomial becomes $X^x$ with $x_i$ the tail sums of
its exponents. The monomials in $\ker B$ give exactly the band $P$,
using lower bound zero when $M\le0$ and the empty band when $M>W$.
Equation (1) computes the correction.

Sum over all integer $y$. At fixed $t$ each jet monomial contributes
$m-t$ to the signed projection difference by shifting the cutoff.
Only finitely many differences and corrections are nonzero. For
$M\le0$ the full band has compressed set
$\{e\mid D_1\le t,\ q(e)\le W,\ e_s\le c\}$ by (2) with $M=0$.
For each such $e$ the admissible indices satisfy $q(e)<y\le t-m$.
Summing their count over $t\le v$ gives $\tau(v-m-q(e))$ because
$q(e)\ge D_1$. For $1\le M\le W$ the conditions are
$t\ge t_{\min}(e,M)$ and $t\ge m+q(e)+1-M$. Counting $t$ gives
the remaining sum of (5).

## 6. Reproduction

Run the [reference verifier](../../../scripts/probes/fourth_order_lists/all_order_rank.py)
from the repository root with Python assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/all_order_rank.py

The verifier checks the determinant expansions through order seven,
compares (2) with successive fiber compression for all $0\le W\le12$,
$0\le M,t\le W$ and $0\le c\le\lfloor W/s\rfloor$ at each order
one through seven, and checks the constructed factors for every
accepted exponent at orders two through seven. Larger $t,c$ add no
points at these weights. It also compares full pivot sets on five
larger bands and tests (5) against direct elimination of the substituted
source in characteristics $2,3,65537$. These finite controls accompany
the general written proof. They do not determine a list threshold.
