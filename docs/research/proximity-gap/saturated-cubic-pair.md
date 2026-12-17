# Fifteen cubic labels through a fixed pair

Three full six-site heads can simultaneously carry five sections each.
The fifteen supports share two fixed sites, attaining the
[local upper bound](cubic-pair-closure.md#pair-closure). Every head on the grid has
at most six hits, so this is a weak family in the sense of the
[shortening argument](cubic-anchor-shortening.md). The example tests
[the common-pair constraint](locator-annihilator.md) on an attained
incidence pattern. The unrestricted [29-label construction](sixteen-cubic-double-extra.md)
is a separate example with more labels overall.

## The pair of words

Take a primitive sixteenth root $w$, put $x_i=w^i$, $h=w^4$, and
$W(X)=(X-1)(X-w)$. Thus $h^2=-1$. Use dimension four, threshold
eight and width one. Multiply **both** columns in this table by $W(x)$
to obtain the received symbols $u,v$. The first two symbols of each
word are zero. Dividing by $W$ away from the common anchor $C=\{0,1\}$
gives the displayed affine problem at dimension two.

| Sites | First column | Second column |
|---|---:|---:|
| 2 to 5 | $0$ | $0$ |
| 6 to 9 | $x$ | $1$ |
| 10 to 13 | $(1-h)x$ | $1+h$ |
| 14 and 15 | $3y$ | $y=(x+3h)/(3(1+h))$ |

For each of the first three rows use its two formulas on the whole grid
as the decoding head, restoring the common multiplier $W$. A finite
label $z$ selects the first polynomial plus $z$ times the second.
For $j=2,3,4,5$ the three sites indexed by $j,j+4,j+8$ have coordinates
$q,hq,-q$ with $q=x_j$. Direct substitution gives these fresh hits.

| Head | Four labels | Fresh sites for each | Fifth label | Its fresh sites |
|---|---:|---|---:|---|
| First | $-hq$ | $j+4,j+8$ | $-3$ | 14,15 |
| Second | $-q$ | $j,j+8$ | $3h$ | 14,15 |
| Third | $hq$ | $j,j+4$ | $3$ | 14,15 |

For example, $6y=(1-h)x+3(1+h)$ gives the last entry. The twelve
root labels are $x_6,\ldots,x_{15},x_0,x_1$. The three others are
distinct and outside the subgroup when the characteristic is neither
two nor three and $3^{16}\ne1$. This holds in the fields below.
Each support contains its own six-site core and the indicated pair.

## Exact check and transfer

Over $\mathbb F_{65537}$ take $w=3^{4096}=64$. Form the matrix
with rows $(1,x,x^2,x^3,u,v)$. The [integer replay](../../../scripts/probes/probe_saturated_cubic_pair.py)
checks **all 11,440 seven-subsets** for rank at least five. Thus no joint
cubic fits seven sites. Of **12,870 eight-subsets**, exactly the fifteen
displayed supports have rank below six. Each then has rank five. The
first four columns are independent, so the null relation picks exactly
one projective label. This also checks infinity and excludes a ninth
hit, since a ninth hit would give more than one eight-set for that label.

The same conclusions hold in characteristic zero and in characteristic
$p>2^{152}$ with a primitive sixteenth root. For a proof, do the
construction over the cyclotomic integers and clear both last columns
by the common scalar $3(1+h)$. This scalar is nonzero in all the fields
under consideration. Every minor used to witness a lower rank bound at
64 is therefore a nonzero cyclotomic integer. At every complex embedding
the first four columns are bounded entrywise by one and the last two
by 48. Indeed $|W|\le4$, $|1\pm h|=\sqrt2$ and $|x+3h|\le4$.
The column norm bound for a minor of order at most six is at most
$6^3\cdot48^2<2^{19}$. Its absolute norm over the eight embeddings is
strictly less than $2^{152}$. Vanishing modulo a prime above $p$ would
force that nonzero integer norm to be divisible by $p$. Thus the same
lower rank bounds hold for every choice of primitive root. The displayed
relations give the matching upper bounds. A nonzero rescaling of the
grid preserves the example by substitution. Extra zero coordinates
give every positive interleaving width.

## Checking the locator obstruction

Run with assertions enabled.

```sh
python3 -B scripts/probes/probe_saturated_cubic_pair.py
```

For the original grid and the shortening at $C$, dual locator checks
and direct interpolation give the same fifteen finite roots, each
with one marked support. The [pencil](locator-pencil.md) has
$(r,m,b)=(3,9,4)$, kernel degrees $(0,1,1,1,1)$ and no rank drops.
The price falls from 165 to 119. After shortening at $0,1,2$ there
are seven roots, $(r,m,b)=(2,7,4)$, kernel degrees $(1,1,2)$ and
a price of 22. These numerical pencil calculations are for 65537.
The exact label count uses the common received words and the rank
test. The pencil estimate alone leaves room for additional labels.
