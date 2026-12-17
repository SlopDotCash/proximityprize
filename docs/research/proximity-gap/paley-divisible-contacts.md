# Divisible moments on a level set of Paley columns

A large average on a rectangle persists on many columns with **exactly the same integer column sum**. This gives freedom to change the column weights. One can impose many congruences, including nonlinear conditions over the field of labels, while keeping almost all of the available mass. This leads to a more restricted test for the conjecture. An obstruction shows why the number of rows in the test matters.

## The selection lemma

Let $V$ be finite and let $P_i$ be polynomials over a finite field of size $q$, in variables labelled by $V$, with $P_i(0)=0$. Set $D=\sum_i\deg P_i$ using total degree. There exists $S\subseteq V$ with
$$
      |V\setminus S|\le(q-1)D,\qquad P_i(1_S)=0\quad\text{for every }i.       \tag{1}
$$
This is the Boolean case of [restricted-variable Chevalley, Theorem 1.4](https://arxiv.org/pdf/1404.7793#page=2) applied on the unused coordinates of a maximal solution. Here is a direct proof. Choose a solution $S$ of maximum size. The indicator polynomial
$$
                     F=\prod_i(1-P_i^{q-1})
$$
has degree at most $(q-1)D$. On the cube obtained by setting the coordinates in $S$ to one, its value is one at the empty extension and zero everywhere else. Its alternating sum over the extensions is therefore one. If the number of free coordinates were larger than the degree, every monomial would omit a free coordinate. Pairing its two values at that coordinate gives alternating sum zero, a contradiction.

For a cap $M<q$ in a prime field, replace each variable $z_b$ by a sum of $M$ variables. The degree does not increase. Counting the retained copies of each label gives integers
$$
       0\le w_b\le M,\qquad
       \sum_{b\in V}(M-w_b)\le(q-1)D,\qquad P_i(w)=0.                 \tag{2}
$$
In particular $q$ can equal the Paley prime $p$ even when $|V|$ is much smaller than $p$. For linear statistics the loss bound can be sharp. Put $q-1$ copies of each of $D$ standard basis vectors on distinct labels. The only Boolean selection summing to zero omits all of them.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDivisibleContacts.lean) proves (1), the specialization to linear statistics, the vanishing of all pairwise dot products for a specified feature list after restriction, and (2) for linear statistics. The polynomial substitution in (2) and the applications below are written arguments.

## A restricted test at polynomial sizes

Fix any integer $k\ge2$. For arbitrarily small fixed $\beta>0$ with $(k+5)\beta<1$, set
$$
 m=2\lfloor p^\beta/2\rfloor,\quad
 N=\lceil p^{(k+5)\beta}\rceil,\quad
 M=\lceil p^{1-\beta}\rceil,\quad J=\lfloor p^\beta\rfloor .
$$
Consider disjoint $A,V\subset\mathbb F_p$ of sizes $m,N$. Require that for one **integer** $c$,
$$
                    \sum_{a\in A}\chi(b-a)=c\qquad(b\in V).            \tag{3}
$$
Also require a certificate of integer weights $0\le w_b\le M$, of total mass at least $(1-p^{-2\beta})NM$, satisfying
$$
  \sum_{b\in V} w_b b^j\prod_{a\in T}\chi(b-a)=0
       \quad\text{in }\mathbb F_p
       \qquad (0\le j\le J,\ T\subseteq A,\ |T|\le k).                \tag{4}
$$
These are equations in the original labels. For $j=0$ they include divisibility by $p$ of the total mass, each signed row sum and every row inner product. Every pattern count on up to $k$ rows is divisible by $p$ as well, by expanding the products of the sign indicators $(1\pm\chi)/2$.

**Claim.** Unrestricted prime-field discrepancy is equivalent to a bound $|c|\le m p^{-\eta}$ for some $\eta=\eta(\beta)>0$ on just these tests for all large primes, for arbitrarily small such $\beta$. In fact (4) can be augmented by *any* system of polynomial equations of zero constant term and total degree sum at most $p^{(k+1)\beta}$, chosen after $A,V$ are fixed.

To see the certificate exists, use (2) with $q=p$. The total degree sum including the extra equations is $O_k(p^{(k+1)\beta})$. The relative loss is $O_k(p^{-3\beta})$. In particular the certificate leaves the column mean unchanged since (3) holds pointwise. The forward implication of the claim follows by applying discrepancy directly to $A,V$.

Conversely suppose original sets $X,Y$ have size at least $p^\epsilon$. Choose an allowed $\beta$ with $(k+7)\beta<\epsilon$. Orient the total sum by a single sign so its mean is $\delta\ge0$. Averaging over $m$-subsets gives $A\subset X$ with oriented mean on $A\times Y$ at least $\delta$. Removing columns in $A$ costs at most $m$ in the sum of normalized column means. Each remaining column has one of at most $m+1$ possible sums. Discard all classes of size below $N$, losing at most $(m+1)N$ more. In each remaining class take any $N$ labels. The certificate exists, so the proposed bound applies to the whole class. Consequently
$$
           \delta\le p^{-\eta}+\frac{m+(m+1)N}{|Y|}.
$$
Both terms save a power. This also bounds all signed rectangles after splitting each side by sign. Bounded real weights follow by averaging signs with the specified expectations.

## A limitation at logarithmic size

The temptation is to use the congruences and nonnegative weights alone to rule out simultaneous high bias on many rows. Even all sign products and a growing number of moments can coexist with almost maximal bias when $m$ is logarithmic.

Let $m=\lfloor(\log_2 p)/4\rfloor$, take any $m$ distinct source labels, and prescribe the $m$ sign patterns with exactly one negative entry. For each pattern the number of columns outside $A$ is
$$
                        p/2^m+O(m\sqrt p).
$$
Indeed expand the product of its $m$ sign indicators. The constant contributes $p/2^m$. Each nonempty product involves distinct linear factors and so its full sum is bounded by $(m-1)\sqrt p$ by the [Weil character sum estimate](https://people.cs.uchicago.edu/~laci/HANDOUTS/weil.pdf). Excluding $A$ costs at most $m$.

For large $p$ index $L=\lfloor p/2^{m+1}\rfloor$ distinct labels in every pattern by the same indices $i=1,\ldots,L$. Call them $b_{ri}$ with negative row $r$. Use (2) on the **indices**, with cap $\lceil\sqrt p\rceil$, imposing
$$
        \sum_i w_i=0,\qquad \sum_i w_i b_{ri}^j=0
        \quad(1\le r\le m,\ 1\le j\le\lfloor p^{1/8}\rfloor)
        \quad\text{in }\mathbb F_p .
$$
The loss fraction is $O(p^{-1/8}\log p)$. Give $b_{ri}$ weight $w_i$ for every $r$. Each pattern has the same positive integer mass, and within each pattern all the indicated moments vanish. Thus (4) holds even for **every** $T\subseteq A$ through this order. Every column sum is $m-2$ and every row has weighted mean $1-2/m$. This construction uses genuine prime-field labels. Its row count is below every fixed positive power, leaving the stated polynomial-size test open.

A small check takes $p=151$, rows $0,\ldots,5$ and the six pairs of columns
$$
 (23,41),\ (42,47),\ (43,128),\ (44,99),\ (39,45),\ (20,40).
$$
In order the pairs have their sole negative sign in rows $0$ through $5$. Give the first column in each pair weight $75$ and the second $76$. The total mass is $6p$, the row sums are $4p$, and the distinct row dot products are $2p$. All 64 sign products sum to zero modulo $p$ at order $j=0$. The relative bias is $2/3$.

The [probe](../../../scripts/probes/probe_paley_divisible_contacts.py) checks the example, all constant-free multilinear quadratics over the binary field on five variables, all pairs of ternary linear equations on five variables, and optimal bounded masses for three simultaneous label moments on small prime fields.
