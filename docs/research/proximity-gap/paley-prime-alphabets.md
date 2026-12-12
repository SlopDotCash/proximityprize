# Weighted projections for quadratic residue codes in odd characteristic

The [binary and quaternary estimates](paley-local-degree.md) use projection counts modulo two. For a prime alphabet we can instead lift nonzero symbols to positive integers and average over the choice of scalar. In a quadratic extension, choosing the two anchors **independently** allows us to test every one-dimensional subspace of the alphabet, including the one missed by a fixed pair of anchors.

Let $\ell$ be an odd prime and $p>4(\ell-1)^2$ a prime. Let $q=\ell$ when $\ell$ is a square modulo $p$, and $q=\ell^2$ otherwise. Let $s$ be the minimum distance of either length-$p$, dimension-$(p+1)/2$ quadratic residue code over $\mathbb F_q$. That is, we prescribe Fourier zeros at the nonzero squares or at the nonsquares. Put $W=s+1$. Then
$$
 \begin{array}{ll}
 W^2\ge 2p+2 & (q=\ell),\\
 \ell W^2+2W\ge 2(\ell+1)(p+1)&(q=\ell^2).
 \end{array}                                                           \tag{1}
$$
In particular the leading constants for fixed $\ell$ are at least $\sqrt2$ and $\sqrt{2+2/\ell}$ respectively. These are written estimates for prime lengths. They use no distance estimate for the binary codes. The lower bound on $p$ ensures that our lifts do not fill a vertical fiber. If $(\ell-1)s\ge p$, then $s>2\sqrt p$, already sufficient for both inequalities. In the sequel suppose $(\ell-1)s<p$.

## Weighted direction lemma

Use a multiset of points in $\mathbb F_p^2$, with total multiplicity $n$, occupying $a<p$ first coordinates, with positive multiplicity strictly less than $p$ on each occupied vertical fiber. Suppose every count on every line $u+tv=b$ for nonsquare $t$ is congruent to the same integer $c\in[1,\ell-1]$ modulo $\ell$. Then
$$
                        n+\ell a\ge cp+\ell(p+1)/2 .                     \tag{2}
$$

Indeed $m=(n-cp)/\ell$ is a nonnegative integer. In the [full projection proof](paley-local-degree.md#a-bound-on-the-number-of-full-projections) take the product defining $F$ with multiplicities. At a good direction it is $(1-X^{p-1})^c Q_t^\ell$ where $Q_t(0)=1$ and $\deg Q_t\le m$. Take the power $1\le j<p$ with $\ell j\equiv1\bmod p$, so modulo $X^{p-1}$ the result is $Q_t$. Exactly the same coefficient argument would give a polynomial $R$ with $\deg R\le m$ if $(p-1)/2\ge a+m$. Translate to make zero occupied. At the other fibers, of sizes $b_u$, the same differentiation gives $\ell\operatorname{ord}_{1/u}R\equiv b_u\bmod p$. Summing yields $\ell m\ge n-b_0>n-cp=\ell m$, a contradiction. Thus $(p-1)/2<a+m$, equivalent to (2).

## Normalizing an extended word

Let $\chi$ be the quadratic character of $\mathbb F_p$ with values in $\mathbb F_q$ and put $\varepsilon=\chi(-1)$. Write
$$
          (Lf)(t)=\sum_u\chi(t-u) f(u),\qquad \sigma(f)=\sum_u f(u).
$$
Over a splitting field, the nonzero Fourier frequencies of $L$ have multipliers $\lambda$ and $-\lambda$ on the two classes, by substitution in the character sum. They satisfy $\lambda^2=\varepsilon p$ by $L^2=\varepsilon(p\,\mathrm{Id}-\mathbf1\mathbf1^{\mathsf T})$, the ordinary two-point identity. The $\ell$th power map on the Fourier root replaces the frequency by $\ell$ times itself, so $\lambda^\ell=\chi(\ell)\lambda$. In particular the eigenvalues belong to $\mathbb F_q$ and in the nonsquare case $\lambda\notin\mathbb F_\ell$. The code corresponding to the eigenvalue $\lambda$ on its allowed frequencies is
$$
          Lf=\lambda(f-\sigma(f)\mathbf1/p).
$$
The other code has the same distance by a nonsquare dilation. The Fourier description gives dimension $(p+1)/2$ since each frequency class is stable under multiplication by $q$.

Extend a word by $f_\infty=\sigma(f)/\lambda$. For any $a\in\mathbb F_p$ define a new finite word $v$ by
$$
   v(-1/(u-a))=\chi(u-a)f(u)\ (u\ne a),\qquad v(0)=\sigma(f)/\lambda.
$$
Then $Lv=\lambda v-f(a)\mathbf1$. In fact at $g(t)=-1/(t-a)$ the finite terms other than $0$ give $\chi(t-a)(Lf)(t)-f(a)$ by taking the difference of two reciprocals. The term from $0$ restores the omitted constant since $\varepsilon/\lambda=\lambda/p$. At $0$ the sum is $\sigma(f)-f(a)$. Summing this identity for $Lv$ gives $\sigma(v)=pf(a)/\lambda$, proving code membership and $v_\infty=\varepsilon f(a)$. This is a permutation with sign changes on the extension.

A minimum word must have nonzero sum, since otherwise moving an occupied position to infinity would give a word of size $s-1$ with nonzero sum. Thus its extended weight is $W$. Any occupied position can be sent to infinity and the resulting word normalized to have sum one. The extended symbols before this normalization are unchanged up to signs and permutation.

## Convolution and averaging

Take **any two** normalized finite words $f,g$ of weight $s$ in the same code. For every nonsquare $t$, dilation by $t$ interchanges the nonzero frequency classes. Thus $f*g_t$ for $g_t(u)=g(u/t)$ has all nonzero Fourier coefficients zero and sum one. Consequently for each $b$,
$$
                       \sum_{u+tv=b} p f(u)g(v)=1
                       \quad\text{in }\mathbb F_q.
$$
Choose an $\mathbb F_\ell$-linear functional $\psi:\mathbb F_q\to\mathbb F_\ell$ with $\psi(1)=1$. For every $c=1,\ldots,\ell-1$ give $(u,v)$ the least nonnegative multiplicity representing $c\,\psi(p f(u)g(v))$. The vertical sums are bounded by $(\ell-1)s<p$. The first-coordinate count is at most $s$. Apply (2), then average over $c$. Every nonzero projected product contributes on average $\ell/2$, and $c$ itself averages to $\ell/2$. The number $M$ of nonzero projected products therefore satisfies
$$
                              M+2s\ge 2p+1.                             \tag{3}
$$
For $q=\ell$ this gives the first inequality of (1) since $M=s^2$.

## Counting the missed color

For $q=\ell^2$ write $G=\mathbb F_q^\times/\mathbb F_\ell^\times$, a group of order $\ell+1$. Call the coset of a nonzero symbol its color. Write $L_0$ for the color of $1/\lambda$, so $L_0^2=1$ and $L_0\ne1$. Normalize one minimum word to sum one, and let $n_x$ count its extended symbols of color $x$. At least two colors occur, since if all were $L_0$ the finite sum would belong to the one-dimensional space of this color and could not equal one.

For $z\in G$ let $D_z=\sum_x n_x n_{z/x}$ count ordered products of extended symbols of color $z$. Choose two occupied anchor colors $x,y$ with $xy\ne z$. Move such anchors to infinity separately on two copies of this word. The two normalizations multiply the color of every product by $L_0^2/(xy)=1/(xy)$. The factor $p$ in (3) has trivial color. Choose $\psi$ with kernel the line of color $z/(xy)$ and $\psi(1)=1$, possible precisely because $xy\ne z$. Removing the anchor row and column deletes $n_{z/x}+n_{z/y}$ of the $D_z$ products, with no overlap since the two anchors do not form such a product. Thus (3) reads
$$
                   W^2-D_z+n_{z/x}+n_{z/y}\ge2p+2.
$$
Choose $x$ of maximum count and use $y=x$ for every $z$ except $z=x^2$. There take any other occupied $y$. The sum of the two correction terms over all $z$ is $2W-n_x+n_{x^2/y}\le2W$. Finally $\sum_z D_z=W^2$. Summing proves the second assertion of (1).

## Small code checks

The [verifier](../../../scripts/probes/probe_paley_prime_alphabets.py) forms the projector from the character matrix, reduces a generator to systematic form and checks cyclicity before using rotations to limit the search. A word of weight $t$ has a cyclic shift with at most $\lfloor kt/p\rfloor$ nonzeros in the first $k$ positions, by averaging. The code is linear, so one may set the first nonzero entry to one. On the smaller instances the verifier also enumerates all such representatives without using the rotation cutoff.

| Field | Lengths in the stated range | Minimum distances |
|---|---|---|
| $\mathbb F_3$ | 23, 37 | 8, 10 |
| $\mathbb F_9$ | 17, 19 | 7, 9 |

Lengths 5, 7, 11 and 13 are additional checks below the sufficient size condition.

~~~sh
python3.12 -B scripts/probes/probe_paley_prime_alphabets.py
~~~
