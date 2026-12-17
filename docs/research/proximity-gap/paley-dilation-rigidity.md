# Dilation constraints on a sharp signed Paley rectangle

The asymptotic argument below is written. Lean proves
[closure and disjointness of the finite translates](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDilationClosure.lean).
The order-36 exclusion uses a [finite enumeration](../../../scripts/probes/probe_paley_dilation.py).

Let $p$ tend to infinity through odd primes and write $P(x,y)=\chi(x-y)$,
with $\chi(0)=0$. Take a subgroup $H\le\mathbb F_p^\times$ of size $h$,
a set $Y\subseteq\mathbb F_p$ of size $b$, and arbitrary signs $f,g$ on
the respective sides. Suppose $h,b\asymp\sqrt p$ and
$$
 hb=(1/2+o(1))p,\qquad
 \frac1{hb}\sum_{x\in H,y\in Y}f(x)g(y)P(x,y)=1-o(1).
$$
Then for all sufficiently large primes in this sequence there is a subgroup
$D\le H$ of index $k\in\{1,2,4\}$ such that $Y$ differs by $o(b)$ points
from a union of $s\le32$ cosets of $D$, each in a different coset of $H$.
In particular, for some integer $1\le t\le32$ depending on the prime,
$$
 b/h=t/4+o(1),\qquad h/\sqrt p=\sqrt{2/t}+o(1).
$$
The row signs differ at $o(h)$ locations from a function transforming by
one sign character of $D$ on every coset. For $k=4$ this character is
trivial. For $k=2$ it takes value $-1$ on a generator of $D$.

The conclusion applies after any common projective change of coordinates
taking the first side to within $o(\sqrt p)$ sites of a subgroup.
Delete poles, use the standard row and column sign factors in the
transformed difference, and fill in missing labels arbitrarily.
It restricts possible subgroup witnesses for second-order equality in
[the sharp tail](paley-sharp-tail.md). The upper bounds below require
only mean deficit $o(1)$, weaker than the rate needed for that equality.
The result does not establish a power saving for two arbitrary sets.

## A power bound away from large dilation overlaps

For any nonempty $X,Y\subseteq\mathbb F_p$ of sizes $m,b$, let
$H\le\mathbb F_p^\times$ have size $h$ and assume $HX=X$.
The two sides may overlap. Put
$$
 C(y,z)=m^{-1}\sum_{x\in X}P(x,y)P(x,z),\qquad
 \Lambda=\sum_{d\in H}|Y\cap dY|^2.
$$
For $r\ge2$ fixed, the complete moment satisfies
$$
 \sum_{y,z\in\mathbb F_p} C(y,z)^{2r}
 \le (2r-1)!!\,p^2/m^r+((2r-2)\sqrt p+1)^2=:M_r(m).             \tag{1}
$$
Indeed, expand the power. Each ordered $2r$-tuple in $X$ contributes
the square of the complete character sum of the monic product of the
corresponding linear factors, divided by $m^{2r}$. At most
$(2r-1)!!\,m^r$ tuples have all multiplicities even, by pairing.
For all others choose a root of odd multiplicity $j$ and send it to
infinity by $y=x_*+1/u$. Removing the denominator $u^{2r}$ leaves
a polynomial of degree $2r-j\le2r-1$. It has some other root of odd
multiplicity, so [Weil's bound, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5)
gives $(2r-2)\sqrt p$ for its complete sum. Omitting $u=0$ costs one.
This handles repeated roots as well as squarefree tuples.

For the supremum $\Delta$ of absolute normalized sums over arbitrary
complex row and column weights of modulus at most one,
$$
                  \Delta^{4r}\le \frac{M_r(m)\Lambda}{h b^4}.       \tag{2}
$$
Cauchy on rows gives $\Delta^2\le b^{-2}\sum_{Y^2}|C(y,z)|$.
Raise to $r$ and use Jensen. Since $C(dy,dz)=C(y,z)$, average the
result over $d\in H$. The multiplicity of $(y,z)$ becomes
$\nu(y,z)=\sum_{d\in H}1_{dY}(y)1_{dY}(z)$ before dividing by $h$.
By expansion $\sum\nu^2=h\Lambda$. Cauchy and (1) give (2).
In particular for $m\ge p^\beta$, fixed $\beta>0$, choose
$r\ge\max(2,1/\beta)$. If $\Lambda\le h b^4 p^{-1-\eta}$ then
$\Delta\ll_r p^{-\eta/(4r)}$. For $m=h\asymp\sqrt p$,
$b\asymp\sqrt p$ one may take $r=2$. Here a cap $K$ on the
occupancy of each nonzero $H$-coset gives $\Lambda\le b^2 K$ after
removing zero, so $K\le p^{1/2-\eta}$ suffices. The general energy
criterion can be applied without an occupancy cap.

## Closing the return set

Return to $X=H$. We use the [prime-field area bound](paley-sharp-tail.md)
in the form that a signed mean $1-o(1)$ on two sides comparable to
$\sqrt p$ forces area at most $(1/2+o(1))p$.
All near-perfect columns for the same row signs therefore number at
most $(1+o(1))b$. Otherwise take a fixed fraction more than $b$ and
orient those columns. This argument is uniform for any prescribed
vanishing tolerance.

Delete $0$ and the $o(b)$ columns whose mean deficit exceeds the square
root of the global deficit. Write $Y_0$ for the remainder, with zero
deficit allowed. The profile $x\mapsto P(x,y)$ of every $y\in Y_0$
agrees with $f$ up to one sign except on $o(h)$ coordinates, uniformly.
Put
$$
 D=(Y_0/Y_0)\cap H,\qquad Z=DY_0.
$$
For $d\in D$ choose $y,dy\in Y_0$. The identity
$P(dx,dy)=\chi(d)P(x,y)$ shows that $f(dx)=\eta(d)f(x)$ off
$o(h)$ coordinates for a sign $\eta(d)$. Consequently every column
of $Z$ also agrees with $f$ up to sign off $o(h)$ coordinates.
Thus $|Z|=(1+o(1))b$. Any two sets $dY_0,eY_0$ for $d,e\in D$ now
intersect, since each has size greater than $|Z|/2$.
Hence $d/e\in D$, so $D$ is a subgroup.

Each occupied $H$-coset contains exactly one $D$-coset of $Z$ by the
definition of $D$. The $k=[H:D]$ translates $uZ$ indexed by $H/D$
are disjoint. Indeed $uda=veb$ for $a,b\in Y_0$, $u,v\in H$ and
$d,e\in D$ implies $ud/(ve)=b/a\in D$ and then $u/v\in D$.
All columns within one block are near the same row sign profile up
to sign. Thus $|C(y,z)|=1-o(1)$ uniformly on each block square.

## Bounding the number of blocks

At $m=h\asymp\sqrt p$ the sixth moment (1) has first term
$15p^2/h^3=O(\sqrt p)$ and second term $(4\sqrt p+1)^2$.
The disjoint block squares give
$$
 (1-o(1))k|Z|^2\le (16+o(1))p.
$$
As $|Z|=s h/k$ and $h|Z|\sim p/2$, this implies $s\le32$ eventually.

The fourth moment gives the sharper bound on $k$
$$
 (1-o(1))k b^2\le 3p^2/h^2+(2\sqrt p+1)^2 .
$$
In either direction the single-variable signed fourth moment of a
response normalized on a side of size $m$ is at most
$3p/m^2+2\sqrt p+1$. This follows from the tuple argument of (1)
without squaring the complete sums, retaining the signs on the
coefficients. By Jensen the near-perfect rectangle therefore satisfies
$h,b\le(2+o(1))\sqrt p$. Hence $b\ge(1/4-o(1))\sqrt p$, and the
last pair bound gives $k\le 12+64+o(1)$, so $k\le76$ eventually.

## The possible sign patterns

The signs $\eta$ form a character of $D$, since composing two
approximations disagrees with the third on only $o(h)$ coordinates
uniformly, whereas different global signs disagree everywhere.
On each coset use the majority of $\eta(d) f(xd)$ over $d\in D$
for a chosen representative $x$, and extend by $\eta$.
This changes $o(h)$ values. Indeed on each coset the minority fraction
is at most the probability that two independent corrected signs
differ, and the weighted average of those probabilities is the error
for a uniform dilation in $D$.

The $k$ translates of this corrected profile are pairwise orthogonal.
To see this, orient any two profiles to maximize agreement. On their
agreeing rows both blocks together give a signed mean $1-o(1)$.
At least half the rows agree, and the determinant bound applied to
these rows and the $2|Z|$ columns forces the agreeing fraction to be
at most $1/2+o(1)$. This fraction is a multiple of $1/k$, since
the two profiles transform by the same $D$-character. As $k\le76$,
agreement is exactly half for all sufficiently large primes.

For a generator $g$ of $H$, write the corrected signs as a word
$v_0,\ldots,v_{k-1}$ extended by $v_{i+k}=\tau v_i$ with
$\tau=\eta(g^k)$. Its $k$ shifts give an orthogonal sign matrix.
For $k>2$ we have $4\mid k$. Indeed normalize the first row to all
ones. Balance of the next two rows and their orthogonality force
each of their four joint signs to occur $k/4$ times.
The product of the $k$ consecutive sign ratios equals
$\tau=(-1)^{k/2}$ for $k\ge2$, by the first-lag orthogonality.
Thus $k=2$ has $\tau=-1$ and $k>2$ has $\tau=1$.
In the cyclic case summing all lag correlations gives
$(\sum_i v_i)^2=k$. The only remaining sizes above four are
$16,36,64$.

For $k=16,64$ put $m=k/2$ and work in
$R=\mathbb Z[X]/(X^m+1)$. For $V=\sum_{j<k}v_jX^j$ the cyclic
correlations give $V(X)V(X^{-1})=k$ in $R$. The element $\pi=X-1$
is prime since $R/(\pi)=\mathbb F_2$, and $R$ is a domain by
Eisenstein on $(1+T)^m+1$. We have $\pi^m=-2(1+\pi Q)$ for some
$Q\in R$, as the interior binomial coefficients are even. Hence
$2$ has $\pi$-order exactly $m$ by cancellation. Inversion preserves
this order since $X^{-1}-1=-X^{-1}\pi$. Thus $V$ has order at least
$2m$ and lies in $4R$. But its coefficients on the integral basis
$1,\ldots,X^{m-1}$ are $v_j-v_{j+m}\in\{0,2,-2\}$, forcing $V=0$.

For $k=36$ reduce the cyclic correlation identity modulo $X^{18}-1$
and divide the word by two. The coefficients
$u_j=(v_j+v_{j+18})/2$ lie in $\{0,1,-1\}$. Their squared norm is
nine and all nonzero cyclic correlations vanish. After global negation
their sum is three, so exactly three of the nine occupied sites are
negative. The finite check below exhausts these possibilities.
For each support of size nine every overlap with its own shifts must
be even. For each remaining choice of three negative sites, exactly
half of each overlap must have opposite signs. None passes.

This leaves $k=1,2,4$. Since $b/h=s/k+o(1)$ and $b/h\le8+o(1)$,
$t=4s/k$ is an integer between 1 and 32 for all large primes.
Thus for any fixed separation from these finitely many normalized
subgroup sizes, the signed mean at area $(1/2+o(1))p$ is bounded
away from one by a fixed positive amount.

## Finite checks

Run `python3 -B scripts/probes/probe_paley_dilation.py`. The order-36 exclusion tests all 48,620
supports and 45,360 choices of signs after the parity filter.
It also checks 19,831 instances of the small-union hypothesis,
including 504 proper nontrivial return subgroups, 352 complete
pair moments, 4,604 signed fourth moments and all signed shift
words through length twelve. Only the order-36 exclusion is needed
as a finite computation in the proof.
