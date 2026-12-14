# The one-order loss couples two coefficients

At $A=722000000$ agreements take the [active irreducible factors](active-products.md)
on an injective grid of size $n=2^{30}$ over a prime field of size
at least $P_{\rm BLS}$, in any positive interleaving width. Use
the packed field, $D=2^{29}-1$ and the [leading coefficient exclusions](leading-misses.md).
Write $H$ for the primitive factor, $\Delta$ for its discounted degree,
$d$ for total jet degree and $q$ for last degree. Suppose its weight
is $w=4q+1$ and **no** term of weight $w$ has positive-slot length
$q+1$. The [shortest-term test](adjacent-layers.md) handles the
complement for $q=2,3$.

The local estimate for $C=[Y_4^q]H$ loses one unit relative to
weight $4q$. We show exactly what a site losing that unit forces
in another coefficient. Recovering the unit at every site would
suffice to delete these factors. In fact it suffices to recover it at
most sites, with a quantitative threshold depending on degree.

## The identity

For positive-slot exponent vector $e$ let $H_e\in F[X,Y_0]$ be the
coefficient. The length restriction makes $C=H_{(0,0,0,q)}$ bivariate.
Define
$$
 B=H_{(1,2,0,q-1)}+2H_{(2,0,1,q-1)}+2H_{(0,3,1,q-2)},
$$
omitting the last term for $q=1$. These exponents have weight $w$
and length $q+2$. The heights in weights $(1,D)$ of $C,B$ are at
most $\Delta-qD+4q$ and $\Delta-(q+2)D+w$, respectively.

At a site put $T=X-a$, $Z=Y_0-y_a$. Write $\nu_i$ for the minimum
of $iu+j$ on translated terms $T^uZ^j$ and $P_{[s]}$ for the
homogeneous part of $P$ at weight $s$ for $(2,1)$, zero if $s<0$.
Use $+\infty$ for the order of zero. With $g$ the forward order,
$$
 \begin{aligned}
 g&\le\min(\nu_1(C)+q,\ \nu_2(C)+1),\\
 g&\le\min(\nu_1(B)+q+2,\ \nu_2(B)+1).
 \end{aligned}
$$
The ordinary bounds come from the coefficient of $U_4^q$ and the
three top-weight coefficients in the forward substitution. For the
latter, lowering a positive slot would lower the weight. The second
bounds are respectively [the Euler estimate](leading-misses.md#a-weight-layer-of-the-last-coefficient)
and [top-weight contact](top-jet-contact.md#statement) with $h=q+1$.

For $q=1,2,3$ the following identity holds in every fibre.
$$
                5T C_{[g-1]}+ Z^2 B_{[g-1]}=0.                  \tag{1}
$$
Call the site defective if $\nu_2(C)=g-1$. Equivalently
$\nu_2(B)=g-1$. At such a site the two initial forms are nonzero
and divisible by $Z^2$ and $T$, respectively.

To prove (1) compare $T^{b+1} Z^j$ where $2b+j=g-1$. The potential
inputs are $[T^b Z^j]C$ and $[T^{b+1}Z^{j-2}]B$, with negative
indices contributing zero. The ordinary bounds give $b\le q-1$
for the first input and $b\le q$ for the second. Only
$-1\le b\le q$ need be checked. Both are in the same
[translated block](leading-misses.md#a-weight-layer-of-the-last-coefficient)
of total degree $t=j+q$ and weight minus parameter exponent
$z=4q-b$. In coordinates $h_0=Z$, $h_i=(-1)^iT^iY_i$ for $i>0$
and $V_i=\sum_{k=0}^i h_k$, remove $T^{-z}$. The allowed
$V$-weights are from $g+z-t=w-q+b$ to $w$, and the $h$-weights
are at least $z$. At weight $w$ the $h$-rows of length less than
$q+2$ vanish.

Put $h_0=V_0=1$ since total degree is fixed. Enlarge the space by
allowing all $V$-monomials in this weight interval without a degree
cap. For each $h$-exponent let its row be its coefficients in these
columns. Row reduction shows that five times the $C$ row minus the
combination of rows defining $B$ lies in the span of the forced
zero rows. In increasing order of $b$ the column counts and ranks
of the forced rows are as follows.

| $q$ | Columns | Ranks |
|---:|---|---|
| 1 | 14, 11, 6 | 14, 9, 6 |
| 2 | 53, 44, 33, 18 | 53, 41, 30, 18 |
| 3 | 141, 123, 100, 73, 39 | 141, 119, 95, 69, 39 |

The [verifier](../../../scripts/probes/fourth_order_lists/adjacent_defect.py)
expands the columns by multiplication and checks all 12 identities.
Every rational pivot has absolute numerator and denominator below
$2^{200}$ so each reduction holds in the stated characteristics.
The signs from the $h_i$ are positive at weight $4q$ and negative
at weight $4q+1$, giving the plus in (1). In the interior blocks
$0\le b<q$ the $C$ row alone increases the rank of the relaxed
system. The calculation does not force that row to vanish.

## How many defective sites are necessary?

For $q=2,3$ let $S$ be the set of defective sites. We can delete a factor
by a proper section of caps $(107584,58496)$ whenever $|S|$ is at
most the threshold in any applicable row.

| $q$ | $d$ at least | Threshold | First excess | Successive upper endpoints |
|---:|---:|---:|---:|---|
| 2 | 11 | 72500000 | 101309944 | 109480470, 123616639, 148074213, $\gamma$ |
| 2 | 24 | 200000000 | 124845736 | 128908505, 137450185, 155408450, $\gamma$ |
| 2 | 42 | 425000000 | 169398923 | 171997399, 179340114, $\gamma$ |
| 3 | 15 | 102500000 | 146030114 | 150158672, 157029119, 168462416, $\gamma$ |
| 3 | 28 | 212500000 | 166858038 | 168432771, 171410932, 177043275, $\gamma$ |
| 3 | 34 | 272500000 | 179042829 | 180124698, 182308245, $\gamma$ |

Indeed $C(X,f)\ne0$ by the last-partial exclusion. In the
[squarefree layer estimate](squarefree-layers-half.md#layer-estimate-for-arbitrary-length)
use $r=q$, replacing $\nu_2(C)$ by $\nu_2(C)+1_S$. The truncation
still holds because an omitted positive layer already saturates the
minimum. The only extra term in (1) of that estimate is
$\beta 1_S$ with $\beta=\min(p_a/4,1-p_a)\le1/5$. Thus, for
every distribution of the marked trajectories of variance $V\le0.0062$,
$$
 \mathbb E E_f\le5q+qn(0.037+8V)+|S|/5 .
$$
Take the indicated degree lower bound $d_0$ in each row. The larger
of Q and W of [active products](active-products.md), rounded up,
gives the first excess. The upper bound is $\gamma=185129093$.
Fix one marking per word and assign by absolute excess $E_f$.
In an interval $[x,y]$, starting at the first excess or one above
the previous upper endpoint, put
$$
 V_x=\min\left(0.0062,\ \frac{(x-5q-\text{threshold}/5)/(qn)-0.037}{8}\right).
$$
This is positive and every distribution in the interval has variance
at least $V_x$. Use the [bounded-interval proof](squarefree-layers-half.md#interpolation-by-excess-interval)
with the same support and scale, shifts $(d_0,w,q,3d_0)$ and loss
$y$ times the sum of shifted counts. Here $y$ is absolute excess.
The minimum floor of the resulting surplus divided by the unshifted
monomial count in the six rows is respectively $21,155,53,10,11,64$.
At most four sections suffice, giving the claimed caps. A surviving
factor therefore requires **more** than the indicated number of
defective sites, and in particular $B\ne0$ by (1).
This condition alone does not exclude all such factors.

    python3 -B scripts/probes/fourth_order_lists/adjacent_defect.py
