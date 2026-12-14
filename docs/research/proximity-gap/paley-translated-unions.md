# Paley discrepancy of unions of multiplicative translates

In the [geometric sumset theorem](paley-geometric-sumsets.md)
the parents are fixed before sampling a generator. For longer
progressions one can allow **all parents after seeing the
generator**, at the cost of an explicit term from matching
centers. This term also describes exactly where an estimate
uniform in the generator would need new input.

Write $b(X,Y)$ for the average of $\chi(x-y)$ on $X\times Y$
and $\Delta(X,Y)$ for its largest absolute weighted average
with complex vertex weights of modulus at most one.

## A deterministic decomposition

Fix $0<\epsilon<1/8$. There are $\kappa,\delta>0$ depending
only on $\epsilon$ such that the following holds in odd prime
fields. Suppose $X,Y\subset\mathbb F_p^\times$ have sizes at
least $p^{3/8+\epsilon}$ and
$$
           |XX|\le p^\kappa |X|,\qquad |YY|\le p^\kappa |Y|.
$$
For all nonempty $A,B\subseteq\mathbb F_p$, put
$\rho=|A\cap B|/(|A||B|)$. Then
$$
 \begin{aligned}
       b(A+X,B+Y)&=\rho b(X,Y)+O_\epsilon(p^{-\delta}),\\
 \Delta(A+X,B+Y)&=\rho\Delta(X,Y)+O_\epsilon(p^{-\delta}).
 \end{aligned}                                                       \tag{1}
$$
The sums use ordinary sets, with no representation weights.
For disjoint $A,B$ or when either has size at least $p^\eta$
for any fixed $\eta>0$, this gives a power saving. No generator
is excluded. The two multiplicative sets may be different and
can in particular be progressions with unrelated bases.

A [stronger estimate](paley-translated-energy.md) gives (1)
already at minimum size $p^{15/41+\epsilon}$. We keep the
shorter proof for the range above.

**Proof.** Take $\kappa<\epsilon/8$ small enough for the
[two-center estimate](paley-shifted-energy.md) with size
exponent $3/8$ and product exponent $1+1/8$. Its hypotheses
hold since $|X||Y|\max(|X|,|Y|)\ge p^{9/8}$. It gives a power
saving for all the distinct-center blocks
$(a+X)\times(b+Y)$ with $a\ne b$.

If either $|X|$ or $|Y|$ exceeds $p^{1/2+\epsilon/2}$, the
[large-side bound](paley-geometric-sumsets.md#large-sides-and-longer-lengths)
already saves a power on both sides of (1). Assume otherwise.
Write $N=|X|$. For every $d\ne0$,
$$
                  |X\cap(X+d)|\ll p^{4\kappa/3}N^{2/3}.             \tag{2}
$$
Indeed on $XX\times XX$ use the $N^2$ lines
$x/u-y/v=d$ for $u,v\in X$. They are distinct because the
constant is fixed and nonzero. Each solution $s-t=d$ in $X$
gives one incidence $(us,vt)$ per line. The product of the
number of points and lines is at most $p^{2\kappa}N^4<p^3$,
so [Lewko, Theorem 1, equation (3)](https://arxiv.org/pdf/2609.27023#page=2)
gives (2) upon division by $N^2$. The same holds for $Y$.

For any $P$ with $1\le |P|\le p^{1/8}$ the fraction of labelled
inputs $(a,x)\in P\times X$ discarded in keeping one copy of
each element of $P+X$ is bounded by
$$
       O(|P|p^{4\kappa/3}N^{-1/3})
                 =O(p^{-\epsilon/3+4\kappa/3})                     \tag{3}
$$
by summing (2) over distinct pairs of centers. If $|A|>p^{1/8}$,
apply (3) to a subset of $\lfloor p^{1/8}\rfloor$ centers.
This gives $|A+X|\gg p^{1/2+\epsilon}$, and $\rho\le1/|A|$.
Use the large-side bound again. The other side is symmetric.

It remains to treat $|A|,|B|\le p^{1/8}$. On the labelled
rectangle the equal-center blocks are a matching of copies of
$X\times Y$. Their total signed contribution is precisely
$\rho b(X,Y)$, and the optimum of their weighted sum in
absolute value is $\rho\Delta(X,Y)$ by using the same optimal
weights in all copies. Every other block saves a power
uniformly. Deleting a fraction $u$ of rows and $v$ of columns
changes each normalized statistic by at most $2(u+v)$.
For fixed weights this follows by separating the discarded
terms. For the optimum restrict weights in one direction and
extend them in the other. Now use (3) on both sides. This
proves (1).

## Counting exceptional generators near the square-root length

Let $S=S_g(H)=\{g,\ldots,g^H\}$ for a generator of the
squares. Set $N=\min(H,(p-1)/2)$. Take fixed
$0<\sigma<1/2-15/41$ and $0<\tau\le1$. For some $\eta>0$ depending
only on them there is a set of at most
$$
                              p^{(2+\tau)\sigma}                      \tag{4}
$$
generators outside which $\Delta(A+S,B+S)\ll p^{-\eta}$
simultaneously for every $N\ge p^{1/2-\sigma}$ and **all**
nonempty $A,B$. This is an absolute count. To see the
quantifier gain, for every fixed $D>0$ and
$H\ge\sqrt p/(\log p)^D$ there are only $p^{o(1)}$ generators
where some parents and some such length have discrepancy
greater than $1/\log p$. Indeed take any fixed small $\sigma$
in (4), then let the allowed exponent of the count tend to zero.

Using (1) with the [improved size range](paley-translated-energy.md)
it suffices to count generators with
$\Delta(S,S)>\delta=p^{-a^2}$, where $a=\sigma\tau/8$.
The complete Paley spectral bound gives $N<p^{1/2+a^2}$
for any such witness. This bound follows by multiplying the
complete matrix by its transpose, which gives $pI-J$.

Let $L=\lceil p^a\rceil$, $r=\lceil 1/a\rceil$ and
$$
  R(u,v)=L^{-1}
     \|(\chi(u^i-vu^j))_{0\le i,j<L}\|_{\rm op}.
$$
The [two-parameter torus moment](paley-torus-uniform-arcs.md#the-two-parameter-moment)
for the split torus implies
$$
             \sum_{u,v\ne0} R(u,v)^{2r}\ll_r pL .                    \tag{5}
$$
Indeed a power of the operator norm is bounded by the corresponding
trace and $L^{1-r}\le L/p$. The two parameters in this input are
field elements. We use prime strides to count many different
parameter pairs produced by a *single* bad generator.

For each such generator choose one witnessing length $N$
and bounded weights giving absolute sum greater than $\delta N^2$.
Put $K=\lfloor p^{1/2-\sigma}/(4L)\rfloor$. For each prime
$q\in[K,2K]$, use all length-$L$ windows of stride $q$ with
starts $h$ from $1-(L-1)q$ to $N$. Extend the weights by zero.
Each index occurs $L$ times. Thus the signed sum of the window
pairs, in absolute value, exceeds $L^2\delta N^2$.
A pair starting at $h,h'$ has absolute sum bounded by
$L^2 R(g^q,g^{h'-h})$ by factoring out $g^h$ and applying
Cauchy–Schwarz to the weights.

There are at most $2N$ starts. The pairs with $q\mid h'-h$
number $O(N^2/q)=o(\delta N^2)$ and $R\le1$.
Group the other pairs by $d=h'-h$ with at most $2N$ pairs
per difference and apply the power mean inequality to obtain
$$
             \sum_{\substack{|d|\le 2N\\q\nmid d}}
                       R(g^q,g^d)^{2r}\gg_r N\delta^{2r}.             \tag{6}
$$

The map $(g,q,d)\mapsto(g^q,g^d)$ is injective here. A
collision with $(g',q',d')$ implies
$q d'-q'd\equiv0\bmod (p-1)/2$ by raising the equalities
to the respective powers. Its magnitude is
$O(Kp^{1/2+a^2})=o(p)$, so the rational slopes $d/q$
and $d'/q'$ agree. These are reduced fractions with positive
denominators. Thus both integers agree, and Bézout recovers
$g$.

By the prime number theorem there are $\gg K/\log p$ available
strides. Summing (6) over them and the chosen generators,
then using (5), bounds the exceptional count by
$$
      \ll_r \frac{pL\log p}{Kp^{1/2-\sigma}\delta^{2r}}
        =p^{2\sigma+2a+2ra^2+o(1)}
        \le p^{(2+\tau)\sigma}.
$$
The last inequality uses $2a+2ra^2\le4a+2a^2<\tau\sigma$.

## The remaining one-dimensional sum

Put $f(d)=\chi(1-g^d)$ for signed integers $d$. Then
$\chi(g^i-g^j)=f(j-i)$, since $g$ is a square. Write
$$
     B_g(N)=\sup_{\theta\in\mathbb R}\frac1N
         \left|\sum_{|d|<N}(1-|d|/N) f(d)e^{2\pi i d\theta}\right| .
$$
One has $B_g(N)\le\Delta(S,S)\le4B_g(2N)+B_g(N)$.
The first inequality uses linear-phase weights, and the
second follows from
$2(1-|d|/(2N))_+-(1-|d|/N)_+=1$ for $|d|<N$.
Indeed, apply Fourier inversion to the resulting finitely
supported kernel on the integers. The integral of the product
of the absolute transforms of the two length-$N$ weight
vectors is at most $N$ by Parseval and Cauchy–Schwarz.

These are written estimates, using the cited external incidence
theorem and the repository's written surface moment. The
argument still permits a bad prescribed generator. Taking
$A=B=\{0\}$ shows why a uniform estimate on all the enlarged
sets would already need cancellation for that generator.
A result for all such progressions would itself cover only
a restricted family of Paley rectangles.
