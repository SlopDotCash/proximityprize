# Every partner after a typical rational map

Fix an odd prime $p$ and a nonempty prescribed set $A\subseteq\mathbb F_p$ of size $m$. Can one give a single certificate that controls every partner $B$ **chosen after** mapping $A$ by a rational function? The [one-parameter trace argument](paley-rational-families.md) fixes both input sets. Here the family of maps has more parameters. We can keep the entire output line available to the second player, including arbitrary row and column signings.

Let $\mathcal Q_h$ be the projective space of nonzero binary forms of degree $h\ge1$ over $\mathbb F_p$, modulo nonzero scalar. Evaluate at $(x,1)$ and abbreviate this by $Q(x)$. Choose one representative of each class. A pencil $W$ is a projective line in $\mathcal Q_h$. Its matrix has $m$ rows and $p+1$ columns, with entries
$$
                  M_W(x,Q)=\chi(Q(x)),\quad x\in A,\ Q\in W .
$$
Changing representatives changes only column signs. Define
$$
    K(Q,R)=\frac1m\sum_{x\in A}\chi(Q(x)R(x)),\qquad
    V_r(W)=\sum_{\substack{Q,R\in W\\Q\ne R}}|K(Q,R)|^{2r}.
$$

**Moment theorem.** For fixed $h,r\ge1$, averaging uniformly over pencils gives
$$
                  \mathbb E_W V_r(W)\ll_{h,r}p^2m^{-r}+p^{2-h}.        \tag{1}
$$
For every pencil simultaneously for all nonempty sets of its columns $B$ of size $b$,
$$
         \frac{\|M_W|_B\|_{2\to2}^2}{mb}
              \le \frac1b+\left(\frac{V_r(W)}{b^2}\right)^{1/(2r)}.  \tag{2}
$$
Indeed the normalized Gram matrix has diagonal at most one. The operator norm of its off-diagonal part is at most its Frobenius norm, which by Hölder is at most $b^{1-1/r}V_r(W)^{1/(2r)}$.

If $m\ge p^\epsilon$ choose $r\epsilon\ge h$. For **$h\ge2$** we have $V_r(W)\le p^\epsilon$ except on a fraction $O_{h,r}(p^{2-h-\epsilon})$. For these good pencils and **every** $b\ge p^\epsilon$ the normalized operator norm is at most $\sqrt2 p^{-\epsilon/(4r)}$. By Cauchy–Schwarz this bounds relative discrepancy with any real weights of magnitude at most one. For $h\ge3$, even the maximum correlation between two distinct columns is at most $p^{-(h-2)/(4r)}$ except on a fraction $O_{h,r}(p^{-(h-2)/2})$, by (1) and Markov.

## Interpretation for rational maps

Take a basis $P,D$ of the two-dimensional vector space underlying $W$ and let $f=P/D$. At a nonpole,
$$
        \chi(f(x)-y)=\chi(D(x))\chi(P(x)-yD(x)).
$$
Thus the original Paley kernel with first argument $f(x)$ changes only by row signs and compression. Each finite value has at most $h$ preimages since $P-yD$ is nonzero. To pass to the distinct finite image of $A$, keep one row per value. The change in normalization costs at most $\sqrt{hm/(m-h)}$ for $m>h$. Every choice of basis is allowed after $W$ is given.

The fraction of pencils with a nonconstant common factor is $O_h(1/p)$. To see this, count ordered independent forms. A prescribed degree-$j$ divisor costs $p^{-j}$ per form up to a constant and there are $O(p^j)$ candidates modulo scalars. Thus the conclusions also hold, with a constant change, when restricting to coprime pencils. At degree two this includes a particularly simple parametrization. A coprime pencil contains a unique class of degree at most one after dehomogenizing. If constant, the pencil is $\langle 1,X^2-tX\rangle$. Otherwise long division gives $\langle X-d,X(X-d)+c\rangle$ with $c\ne0$. Thus for a typical $(c,d)$ the set
$$
               \{x+c/(x-d): x\in A,\ x\ne d\}
$$
works against **every** partner of polynomial size. The $p$ purely polynomial pencils alone are too sparse for this conclusion from (1).

A [separate estimate for prescribed denominators](paley-prescribed-pencils.md) covers these polynomial pencils as well. It uses the geometric irreducibility of the first cohomology of a family of moving double covers.

## Proof of the moment theorem

For an ordered $2r$-tuple $\mathbf a$ from $A$, put
$$
    \Sigma_h(\mathbf a)=\sum_{Q\in\mathcal Q_h}\prod_i\chi(Q(a_i)),
    \qquad
    S_j=1+\sum_{u\in\mathbb F_{p^j}}\prod_i\chi_{p^j}(a_i-u).
$$
Even tuple length makes the summand independent of scalar. With $\Sigma_0=1$ the key identity in rational formal series is
$$
               \sum_{h\ge0}\Sigma_h Z^h
                  =\exp\left(\sum_{j\ge1}S_j Z^j/j\right).            \tag{3}
$$
For instance $2\Sigma_2=S_1^2+S_2$. This is the usual Euler product calculation for quadratic characters over function fields, with the factor at infinity included. Compare [Rudnick, Section 2](https://www.math.tau.ac.il/~rudnick/papers/acta2010.pdf#page=6).

Indeed the representative of a form can be chosen monic in the finite chart. Factor it into monic irreducibles and add the missing degree at infinity. For a degree-$e$ irreducible with root $u$ the weight is $w=\prod_i\chi_{p^e}(a_i-u)$, by the norm formula for the quadratic character. Infinity has degree one and weight one. Each factor contributes $(1-wZ^e)^{-1}$. In the logarithm, multiplying the degree-$j$ coefficient by $j$ gives the sum of $e w^{j/e}$ over factors with $e\mid j$. Their $e$ conjugate roots occur in $\mathbb F_{p^j}$, and the extension character restricts to the $j/e$ power of the smaller character. This gives exactly $S_j$ including the contribution one at infinity.

If some multiplicity in $\mathbf a$ is odd, the [complete tuple estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) (`tuple_charSum_abs_le`) gives $|S_j|\ll_r p^{j/2}$ over each extension. The reversal of the factors has no effect as there are $2r$ of them. Comparing coefficients in (3), or using $h\Sigma_h=\sum_{j=1}^h S_j\Sigma_{h-j}$ inductively, gives $|\Sigma_h|\ll_{h,r}p^{h/2}$. Otherwise use $|\mathcal Q_h|=1+p+\cdots+p^h$. The all-even tuples number at most $(2r-1)!!m^r$, by pairing equal positions.

Every two distinct classes span a unique pencil, so
$$
 \sum_W V_r(W)
 \ \le\ \sum_{Q,R\in\mathcal Q_h} K(Q,R)^{2r}
 =m^{-2r}\sum_{\mathbf a\in A^{2r}}\Sigma_h(\mathbf a)^2
 \ \ll_{h,r}\ p^{2h}m^{-r}+p^h.
$$
The equality follows by expanding the even power and separating the two sums over forms. There are $|\mathcal Q_h|(|\mathcal Q_h|-1)/(p(p+1))$ pencils, of order $p^{2h-2}$. This proves (1).

## Why neither quantifier can be strengthened by this average

Both orders of magnitude in (1) are necessary when $h\ge2$ and $2h\le m\le p/2$. Write $N_j=1+p+\cdots+p^j$. For two independent uniform classes $Q,R$,
$$
                 \mathbb E K(Q,R)^2=\frac1m(p^h/N_h)^2 .
$$
Indeed, distinct sites give independent evaluation functionals on the vector space of forms, so the character cross terms sum to zero. Passing to projective classes is valid because the product of two character values is scale invariant and vanishes on the zero form. A fixed evaluation is nonzero on $p^h$ classes. Discarding $Q=R$ costs at most $1/N_h$, leaving an average $\gg1/m$ for distinct pairs. Jensen and the $p(p+1)$ ordered pairs in each pencil give the first term.

For the second, take $Q=G L^2,R=G M^2$ for a common degree-$(h-2)$ form and distinct linear classes $L,M$. The gcd recovers $G$, so there are $N_{h-2}p(p+1)$ such ordered pairs, with $|K|\ge1-h/m$. This gives the second term. In degree two exactly $\binom{p+1}{2}$ coprime pencils contain two distinct squares of linear forms. Indeed the squares form a nonsingular conic, with at most two on any line. Of the $p^2$ coprime pencils a fraction $(p+1)/(2p)$ therefore have some pair with absolute correlation at least $1-2/m$.

There is another obstruction even at the level of large rectangles. Fix a target $A$ of size $m$ and pick distinct uniform $u,v$. Take
$$
 d=(u+v)/2,\qquad c=(u-v)^2/16,\qquad f(x)=x+c/(x-d),\qquad
 E=\{x\ne d:f(x)\in A\}.
$$
The domain $E$ now depends on the pencil. Every $a$ has $1+\chi((a-u)(a-v))$ preimages by the quadratic formula. For any partner coordinate $y$ the difference
$$
 \Delta(y)=\frac1m\sum_{x\in E}\chi(f(x)-y)-\frac1m\sum_{a\in A}\chi(a-y)
          =\frac1m\sum_{a\in A}\chi((a-u)(a-v)(a-y))
$$
satisfies
$$
                 \mathbb E_{u\ne v}\sum_y|\Delta(y)|^{2r}
                              \ll_r p m^{-r}+p^{-1/2}.
$$
Indeed complete the rightmost expression defining $\Delta$ to all $u,v$ before summing its even power. The unnormalized sum over $u,v,y$ is exactly
$\sum_{\mathbf a\in A^{2r}}(\sum_z\prod_i\chi(a_i-z))^3$.
Use $p^3$ for the all-even tuples and $O_r(p^{3/2})$ in absolute value for the others, then divide by $p(p-1)m^{2r}$.

Thus if $m\ge p^\epsilon$ and $r\epsilon\ge3/2$, outside a fraction $O_r(p^{-1/4})$ of the ordered choices, $\max_y|\Delta(y)|\le p^{-1/(8r)}$. This preserves **the original responses** to small additive error simultaneously at every partner, with the stated normalization by $m$. Since $|E|\le2m$, a sufficiently large original bias would still be visible after pulling back. Consequently a result about most maps for each fixed input cannot simply be used on map-dependent preimages.

## Failure of amplification by padding

Can we use the same bound on the pencil of linear forms $W_1$ by representing it many times in higher degree? For each class $H$ of degree $h-1$, take $W=H W_1$. Away from roots of $H$ this is precisely the same matrix up to row and column signs. Different $H$ give different pencils by taking the common divisor. For $h\ge2$, each $x\in A$ excludes just $|\mathcal Q_{h-2}|$ choices of $H$ if we require $H(x)\ne0$. Thus for $m\le p/2$,
$$
 \frac12p^{h-1} V_r(W_1)
 \le (|\mathcal Q_{h-1}|-m|\mathcal Q_{h-2}|)V_r(W_1)
 \le \sum_W V_r(W).
$$
Here $|\mathcal Q_{h-1}|=1+p|\mathcal Q_{h-2}|$. After making $r$ large, (1) still gives only $O_{h,r}(p)$ for $V_r(W_1)$, exactly the [original moment remainder](paley-cross-ratio-moments.md). The argument allows the entire family of linear copies to be exceptional. To see the required precision, for partners of size $p^\epsilon$ the sufficient estimate in (2) is $V_r(W_1)\ll p^{2\epsilon-\eta}$ for some $\eta>0$.

The [four-trace estimate](paley-four-traces.md) improves the linear coefficient directly on the original pencil.

This is a written proof. Lean supplies the complete character estimate. The [integer verifier](../../../scripts/probes/probe_paley_pencil_moments.py) checks the coefficient recurrence, moment expansion, incidence count and common-factor obstruction in small examples.
