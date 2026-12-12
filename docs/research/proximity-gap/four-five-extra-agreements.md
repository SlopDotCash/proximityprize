# Four and five extra agreements

On a multiplicative coset of size $n\mid p-1$, $4\mid n$, for each of
the four rates and arbitrary positive widths, write $L(t)$ for the
maximum list with at least $t$ hits. For $d=4,5$,
$$
       L(k+d)\ll \binom nk\left(\frac{\log n}{n^{d+1}}
                                    +\frac{n^{2-d}}{p^2}\right).       \tag{1}
$$
This fills in the two missing levels between the
[six-error estimate](six-error-descent.md) at $d=3$ and the
[many-agreement estimate](many-extra-agreements.md) at $d\ge6$.
Together these give (1) with constants depending on $d$ for every
fixed $d\ge3$. At $p\ge n^{3/2}$ the gain over interpolation packing
is order $n/\log n$. This remains an asymptotic bound far from settling
the sponsor threshold.

It suffices to count messages with exactly $k+d$ hits, since a
$(k+d+1)$-hit message consumes $\binom{k+d+1}k\gg n^{d+1}$ of the
$k$-sets determining a unique message. Normalize the grid to $G=\mu_n$
and pack the rows as before. For an exact hit set $H$ choose
$A\subset H$ uniformly of size $k+3$, and use all actual errors to
test robustness as in the many-agreement estimate. Messages for which
at least half of the choices have consecutive robust tests contribute
$$
   \ll \binom n{k+9}\frac{n^2\log n+n^5/p^2}{n^6\binom{k+d}{k+3}},
$$
which has the size in (1).

For the others, each nonrobust choice yields
$$
 R=f+\frac{c U_A L_A}{X^a W},\qquad
 1\le a\le3,\quad w=\deg W\le3-a,\quad \deg U_A\le a-1
$$
as in Section 7 of the six-error proof, with monic $U_A,W$ coprime
and both nonzero at zero, and $L_A$ the monic locator. The same $R$
works across all these choices and messages. Indeed each agrees
with the centre on all but $\epsilon n+6$ sites (at most two omitted
hits), and the cross-product degree is at most $k+8$. Denote its
agreement set by $S_0$, counting poles as disagreements. For each
such message, $|H\setminus S_0|\le 2+d-3$. Thus a uniform choice
of $A$ omits a site of this difference with probability $O(1/n)$.
There is a nonrobust choice omitting only sites in $S_0$. Each omitted
site is a root of $U_A$, as $R=f$ there and $L_A$ does not vanish
there. Cancelling these factors into the locator yields
$$
 R=f+\frac{c U L_H}{X^a W},\qquad b=\deg U\le a+2-d.
$$
In particular $a\ge d-2$.

Fix $a,w,b$ and $J=H\setminus S_0$. As in Section 8 of the six-error
argument, $L_J=\gcd(W,L_H)$, and $W'=W/L_J$ is determined by the
reduced denominator $X^aW'$ of $R$. Write $L=L_{H\setminus J}$.
The identity
$$
 X^aW' R=X^aW'f+cUL
$$
fixes $c$ by monicity, the next $l=d+b-a-w$ leading coefficients
of $UL$, the bottom $a$ coefficients and the residue modulo $W$.
For a cancelled linear factor the residue follows from $f=y$ on $J$.
For $b=0$ this prescribes the product of the chosen sites,
their first $l$ power sums, their first $a-1$ reciprocal power
sums, and for $w=1$ a shifted product. These are constraints on
a uniform $(k+d-|J|)$-subset of $S_0$, avoiding any root of $W$
(remove it from the pool if needed). For $b=1$, after fixing
the product, $U(0)$ and hence the monic linear $U$ are known by
the constant coefficient, giving the same remaining constraints.
In that case we drop the probability cost of fixing the product,
as we must sum over its possible values.

Put $T=\min(p,n^{3/2})$. Apply the
[independent switches](six-error-graph-concentration.md#independent-switches)
of the six-error proof. Two first-type families with parameters
$z_1\ne z_2$ force the ordinary sum and reciprocal sum with
probability $O(T^{-2})$, since the directions $(1,1/z_i)$ are
independent. Second-type families preserve both those sums.
Each forces a specified sum of squares or reciprocal squares with
probability $O(1/T)$, and two with distinct $z_i^2$ force both
by independence of the directions $(1,1/z_i^2)$. Alternatively,
one second-type family forces a shifted product with the same
single-family bound by avoiding $z_i^2$ equal to minus the fourth
power of the shift. In each use all blocks preserve product,
and all but an exponentially small fraction of subsets have
linearly many active switches in every family.

The entire list of cases and bounds is
$$
\begin{array}{c|ccc|cc|c}
 d&a&w&b&l&a-1&\text{fraction at most, up to constants}\\\hline
 4&2&1&0&1&1&1/(nT^3)\\
 4&2&0&0&2&1&1/(nT^3)\\
 4&3&0&0&1&2&1/(nT^3)\\
 4&3&0&1&2&2&1/T^4\\
 5&3&0&0&2&2&1/(nT^4)
\end{array}
$$
The factor $1/n$ when $b=0$ is the concentration of the product
on the original fixed-size sample. When $b=1$ the active bits can
be exposed after the product has been read off from the common
block contributions, and the bounds hold uniformly for all
remaining targets. Each entry is $O(n^{2-d}/p^2)$ if $p\le n^{3/2}$
and $O(n^{-d-1})$ otherwise. Summing the subset counts over $J$
costs at most $\binom n{k+d}$ by the partition according to
intersection with $G\setminus S_0$. This proves (1).
