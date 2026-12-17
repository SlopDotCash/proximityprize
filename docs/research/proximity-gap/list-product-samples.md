# Sampling where a product rule fails

A group law can be hard to see in a sparse list. The
[triangle reconstruction](list-sum-triangles.md) forces an abelian
law with enough local witnesses to be the ordinary product. But even
when the product is given, only a fraction of the eligible 33-sets
need occur. A received word could use a different Laurent formula
on every small region where we observe an exchange of roots.

Here is a way to count all those regions together. **Sample where the
product rule fails.** Two different Laurent formulas with the same
ratio of extreme coefficients can agree on 33 sites only when the
sites have the prescribed product. So the other 33-sets can each
be used just once. The problem is that we want to count exactly
the selectors on the excluded side of that distinction.

The bridge between the two sides is an overlapping random sample.
We start from an exchange, keeping its four endpoints in view.
Among the 31 remaining sites of the selector and the other sites
of its local formula, sample 29. We can force this sample to avoid
the exceptional product at very little cost. It still contains
enough of the unknown selector to make its product hard to predict.
A character sum measures this last assertion. Its average is over
the entire grid of 29-sets, even though the local formulas are
chosen adversarially. This is where uniqueness of the sample
pays off.

## The result

Work over any prime at least the BLS scalar prime with $256\mid p-1$.
Let $S$ be any $n=254$ or $255$ labels in $\mu_{256}$ and $w$ any
scalar word on $S$. Fix $c\in\mu_{256}$. For each of $M$ distinct
polynomials $f$ of degree at most 31 choose a 33-set $T$ of
agreements with $w$, with $\prod T=c$. Set
$B=154095187621958656428822154526901524485$.

A reference is a function
$$
 V(Y)=g(Y)+\lambda(Y^{32}-c/Y),
 \qquad \deg g\le31,\quad \lambda\ne0.
$$
Its support is $S_V=\{x\in S:w(x)=V(x)\}$. A reference covers a
selector when $T\subseteq S_V$.

| $n$ | Selectors not covered by a reference of size at least 92 | Largest support forced if $M\ge B$ | Total if predictions at one missing label use at most $2^{22}$ values |
|---:|---:|---:|---:|
| 254 | $<0.87B$ | $\ge227$ | $<0.8701B$ |
| 255 | $<0.987B$ | $\ge213$ | $<0.9871B$ |

These are separate bounds. The first two have **no prediction
restriction**. No completeness or minimum density within the product
class is required. In the last column the prediction set and missing
label may be chosen arbitrarily. Smaller sets of data labels can
be padded up to 254 for the first palette estimate.

The [earlier exchange argument](list-exchange-cycles.md) gives a
different restriction at BLS, where short chord relations admit
a lattice certificate. The argument here uses no arithmetic of
the prime until applying the [uniform anchor bound](list-uniform-anchor.md)
in the last column. It leaves open the palette problem for selectors
of varying products and the unrestricted physical problem.

## 1. What one exchange buys

Discard selectors covered by a reference of size at least 92 and
let $M_0$ be the remaining count. Distinct selectors cannot share
32 labels by interpolation. For each 31-set $I$ let $m_I$ count
remaining selectors containing it. The number $D$ of ordered
exchanges between distinct remaining selectors satisfies
$$
 (528M_0)^2=\left(\sum_I m_I\right)^2
 \le \binom n{31}(528M_0+D). \tag{1}
$$
Indeed $D=\sum_I m_I(m_I-1)$ and each selector has 528 choices
of a deleted pair.

Fix the ordered pair of disjoint pairs $A,E$ exchanged, of
common product $s$. There are at most
$$
 P=252\left(\binom{127}2+\binom{128}2\right)
$$
choices. On the full grid the 256 pair matchings have sizes 127
or 128 equally often, according to the number of square roots
of the product. Count ordered choices of two pairs in a matching.
Deleting one site loses a fraction $4/256$ by rotational symmetry.

Suppose $I\cup A$ and $I\cup E$ have messages $f,f'$. Write
$L_H(Y)=\prod_{x\in H}(Y-x)$. The difference $f'-f$ is a nonzero
multiple of $L_I$. Since $L_A-L_E$ is a nonzero multiple of $Y$,
there is a unique nonzero $\lambda$ with
$$
 V=f+\lambda L_I L_A/Y=f'+\lambda L_I L_E/Y .
$$
This is a reference by $\prod(I\cup A)=c$. It agrees with $w$
throughout $I\cup A\cup E$ and has support size $35\le m\le91$
by the discard rule. For an upper bound fix $A,E$ and sum over
all such references whose supports contain them. For each, count
**all** 31-sets $I$ of product $c/s$ in
$W=S_V\setminus(A\cup E)$, of size $m-4$.

Two distinct references share at most 33 sites of support. If they
share 33, the product there is $c$, by taking the difference and
multiplying by $Y$. Thus among all 29-subsets of $S\setminus(A\cup E)$,
the ones with
$$
 \prod J\ne c/s^2 \tag{2}
$$
occur in at most one $W$ each. Call these samples admissible.
This is important even if the received word has extra agreements
outside each marked selector.

## 2. A sample that can overlap the core

Identify $\mu_{256}$ abstractly with the cyclic group of order 256.
All characters in this proof take complex values. For a 29-set $J$
and $0\le k\le29$, put
$$
 F_k(J)=\sum_{\chi\ne1}
 \left|\binom{29}k^{-1}
       \sum_{H\subseteq J,\ |H|=k}\chi(\prod H)\right|.
$$
Taking complements gives $F_k=F_{29-k}$. We will charge the number
of eligible $I$ in $W$ to its admissible $J$, in units of
$1/(256\cdot465)$.

For $m\ge42$ take
$$
 r=\max(15,64-m),\qquad d=\max(r,31-r),\qquad
 G_m=\binom{m-33}2\frac{d+1}d.
$$
Choose a uniform 31-set $I$ in $W$ and a uniform 29-set $J$ subject
to $|I\cap J|=r$. The choice of $r$ ensures there are enough sites
outside $I$. For fixed $I$ the probability of violating (2) is at
most $1/(d+1)$. Indeed fix $J\setminus I$. Among the $r$-subsets
of $I$ having one prescribed product, every $(r-1)$-subset has
at most one completion. This gives probability at most $1/(32-r)$.
Taking complements in $I$ gives $1/(r+1)$ as well. These estimates
hold even when $\prod I$ has already been prescribed.

In reverse order $J$ is uniform in $W$, and conditional on it the
two parts of $I$ inside and outside $J$ are independent uniform sets
of the prescribed sizes. For any fixed outside part, orthogonality
of the 256 characters bounds the probability of $\prod I=c/s$
by $(1+F_r(J))/256$. Orthogonality here is just the sum of a
geometric progression. Comparing the two orders and using
$$
 \binom{m-4}{31}/\binom{m-4}{29}=\binom{m-33}2/465
$$
shows that each admissible $J$ need only pay
$$
 G_m(1+F_{29-r}(J)). \tag{3}
$$

For $35\le m\le41$, a fraction at least $29/30$ of the 29-sets
is admissible by applying the completion bound to their nonempty
complements. When $m=35$ there is just one possible core.
For $m\ge36$ the probability of any prescribed product on a
31-set is at most $1/32$, again by complements. Since
$\binom{41-33}2\le32$, throughout this range an admissible $J$
can pay the common amount
$$
 H=256\cdot30/29.
$$

## 3. An exact second moment independent of the word

For uniform $J$ in $S\setminus(A\cup E)$, let $E_k$ denote the
following upper bound on $\mathbb E F_k^2$. By Cauchy we can sum
the second moments of the individual character averages with a
factor 255. Enlarge the sum over $J$ to the entire grid, at cost
$\binom{256}{29}/\binom{n-4}{29}$.

For a character of order $q$ put
$$
 C_{a,b}(q)=[u^a v^b]\prod_{x\in\mu_{256}}
                  (1+u\chi(x)+v\overline{\chi(x)}).
$$
Two uniform independent $k$-sets within a uniform 29-set differ by
$i$ replacements with probability
$\binom ki\binom{29-k}i/\binom{29}k$. Conditional on that event
the two differences are uniform disjoint $i$-sets of the whole
grid, by symmetry. Intersection factors cancel. Thus we may take
$$
 E_k=\frac{255\binom{256}{29}}{\binom{n-4}{29}}
 \sum_{q=2,4,\ldots,256}\frac q2
 \sum_{i=0}^k
 \frac{\binom ki\binom{29-k}i\,C_{i,i}(q)}
      {\binom{29}k\binom{256}i\binom{256-i}i},
$$
where the orders run over powers of two and each has $q/2$
characters. The recurrence used in the replay starts at $C_{0,0}=1$.
For positive total degree,
$$
 (a+b)C_{a,b}=
 256\!\!\sum_{\substack{i\le a,\ j\le b,\ i+j>0\\q\mid i-j}}
 (-1)^{i+j+1}\binom{i+j}i C_{a-i,b-j}.
$$
Apply $u\partial_u+v\partial_v$ to the product and expand its
logarithmic derivative at zero. Character orthogonality gives
exactly the divisibility condition in the sum.

For $42\le m\le48$, $G_m<H$. The excess in (3) above $H$ is at
most $G_m^2F_{m-35}^2/(4(H-G_m))$ by completing the square.
The mean cost beyond $H$ in this range is therefore bounded by
$$
 \sum_{m=42}^{48}\frac{G_m^2 E_{m-35}}{4(H-G_m)}. \tag{4}
$$
No independence between $m$ and $J$ is used. For each $m$ we
enlarge the sum of nonnegative terms to the whole sample space.

## 4. Larger supports and the cost of their samples

For $m\ge49$ the character sum in (3) is always $F_{14}$.
Give each sample the value $b(J)=\max(H,G_m)$ if admissible and
assigned to such a reference, and $H$ otherwise. We can cover all
the charges using (4) plus
$$
 \mathbb E b + \sqrt{E_{14}\mathbb E b^2}. \tag{5}
$$
Only supports of size at least 56 can increase $b$ above $H$.

Here it would be incorrect to bound the number of supports of
size **at least** $l$ and multiply by the number of samples in one
of size $l$. Larger supports contain more samples. Instead we
weight each support by its actual size.

Take an interval $l\le m\le h$ in the table below. Condition on
a fixed $j$-set contained in $W$, leaving $v=n-4-j$ sites. Write
$t_i=m_i-4-j$ for the remaining support sizes, $a=l-4-j$ and
$u=29-j$. Two of these remaining supports meet in at most $u$.
Give each weight $w_i=1/(t_i-u)$, put $L=\sum_i w_i$ and
$Z=\sum_i w_i t_i$. Cauchy on the weighted site incidences gives
$$
 Z^2\le v\left(uL^2+\sum_i w_i^2(t_i-u)\right)=v(uL^2+L).
$$
Using $(Z-aL)^2\ge0$ and dividing by $vL$ for nonempty families
proves
$$
 \sum_i \frac{2at_i-a^2-vu}{v(t_i-u)}\le1 .
$$
All terms are positive since $a^2>vu$. Average over all conditioning
$j$-sets. With $t=m-4-j$ put
$$
 q_{l,j}(m)=\frac{2at-a^2-vu}{v(t-u)}
 \frac{\binom{m-4}j\binom{n-4}{29}}{\binom{n-4}j\binom{m-4}{29}}.
$$
The average over all 29-sets of the sum of these charges for
containing supports in the interval is at most one. Indeed each
support contains $\binom{m-4}j$ conditioning sets and
$\binom{m-4}{29}$ samples. Restricting to admissible samples can
only reduce the charge.

| Support sizes | 56 | 57–59 | 60–64 | 65–70 | 71–79 | 80–91 |
|---|---:|---:|---:|---:|---:|---:|
| $j$ | 27 | 26 | 25 | 23 | 20 | 13 |

Consequently for $e=1,2$,
$$
 \mathbb E b^e\le H^e+
 \sum_{[l,h]}\max_{l\le m\le h}
       \frac{G_m^e-H^e}{q_{l,j}(m)}.
$$
This step accounts simultaneously for all sizes in each interval.

## 5. Assembling the bounds

The [exact replay](../../../scripts/probes/probe_list_product_samples.py)
gives the following upper bounds. It compares squares for the
radical. The last column multiplies the sum of the preceding three
charges by $P\binom{n-4}{29}/(256\cdot465 B)$.

| $n$ | $\mathbb E b$ | $\sqrt{E_{14}\mathbb E b^2}$ | (4) | $D/B$ |
|---:|---:|---:|---:|---:|
| 254 | 276 | 7.5 | 0.23 | 4560 |
| 255 | 276.3 | 7.1 | 0.20 | 5155 |

Writing $x=M_0/B$ in (1) gives
$$
 (528x)^2\le \frac{\binom n{31}}B(528x+D/B).
$$
The binomial ratio is below 41.504 or 47.248 respectively.
The resulting inequalities give $x<0.87$ and $x<0.987$.

For completeness we must count the discarded messages. The
number of references with at least 92 agreements is at most
$$
 R=\left\lfloor\frac{n(92-33)}{92^2-33n}\right\rfloor,
$$
by trimming to size 92 and applying the incidence inequality of
Section 4 with $v=n$, $a=92$, $u=33$. This gives 182 or 307.
At most one support exceeds $h_0=\lfloor(n+33)/2\rfloor$ by the
intersection bound. Set aside a largest one if there is one. All
the others together cover at most
$$
 L=(R-1)\binom{h_0}{32}/33
$$
selectors, by the disjointness of their 32-subsets across distinct
messages. Multiple covers only improve this estimate.

To prove the inverse conclusion suppose that even the largest
support has at most $k$ labels, for $k=226$ or $212$ respectively.
Pad it to $k$ using other grid labels. The number of 33-subsets of
product $c$ in that set is at most
$$
 \frac1{256}\left[\binom{k}{33}+
 \sum_{q=2,4,\ldots,256}\frac q2
 \sum_{i=0}^{\lfloor33/q\rfloor}
 \binom{256/q}i\binom{256-k+32-iq}{33-iq}\right].
$$
Indeed for a character of order $q>1$ the full generating
polynomial $\prod_x(1+\chi(x)z)$ is $(1-z^q)^{256/q}$.
Dividing by the factors at missing sites multiplies by a series
bounded coefficientwise in absolute value by $(1-z)^{-(256-k)}$.
Now apply character orthogonality. Adding $L$ to the displayed
bound leaves strictly less than $0.13B$ or $0.013B$ respectively.
This proves the two forced support sizes.

With a prediction palette, every covered selector for the largest
reference satisfies $Y(V-f)=\lambda L_T$. Hence each prediction
fixes a nonzero locator value at the missing label. Rotating that
label to one and applying the [uniform anchor theorem](list-uniform-anchor.md)
bounds their count by $2^{22}U_{33}$. Even after adding $L$ this
is less than $B/10000$ in either case. This proves the last column
of the result table.

## Verification and scope

Run the rational certificate with

~~~sh
python3 -B scripts/probes/probe_list_product_samples.py
~~~

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListProductSamples.lean)
checks the weighted incidence and tangent inequalities, conditional
loss, small-support excess and numerical implications of (1).
The character identities, exchange construction, packing and full
assembly are written proofs.

The common product is doing two jobs. It fixes the target for the
31-set and makes (2) select samples that determine a unique reference.
If we release the product, the same 33 values can be interpolated by
a different Laurent formula for every choice of the ratio of its
extreme coefficients except possibly one. The cost of that ambiguity
is the next question.
