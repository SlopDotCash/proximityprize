# Local overlap degrees and a Frobenius obstruction on thirty-two sites

Let $F$ contain a primitive thirty-second root, and let the evaluation
set be any nonzero coset of its order-32 subgroup. Use Reed–Solomon
message dimension **two**, rate **$1/16$**, and any positive finite
interleaving width, with joint column agreement. Write $A(t)$ for the
largest list having at least $t$ agreements with one received word.
For finite $F$, put $q=|F|$ and $B=\lfloor q/2^{128}\rfloor$.

The following complete budget intervals have exact first failures.

| Field hypothesis | Actual budget $B$ | Last safe errors | First failing errors | Supremum, excluded |
|---|---:|---:|---:|---:|
| Any characteristic admitting the domain | 80–154 | 28 | **29** | $29/32$ |
| Any characteristic admitting the domain | 160–495 | 29 | **30** | $15/16$ |
| Characteristic $p\equiv31\pmod{64}$ | 157–495 | 29 | **30** | $15/16$ |

The first two rows are **kernel-checked end to end**, including the
actual field budget and arbitrary positive widths. The third row is a
**written theorem**. Lean checks the Frobenius contradiction and the
numerical charge. Extracting matchings from incidences remains a written step.
No large-characteristic hypothesis or characteristic-zero transfer enters
that row. This last case requires extension fields since a prime
$p\equiv31\pmod{64}$ has $32\nmid p-1$.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PrizeSmallLines.lean)
and [standalone exact verifier](../../../scripts/probes/probe_pp26_smalllines.py)
are the two accompanying artifacts. These finite cases do not resolve a
production-length prize cell, the full rate at length 32, or the cubic
budget-five threshold.

## Prior results and precise gain

The earlier [five- and eight-line result](pp26-smallnext.md) gives the
length-32 affine thresholds at budgets four through seven. The
[length-sixteen ordinary-line argument](three-line-agreements.md) proves
a leaf obstruction in characteristic zero, transfers incidence patterns
above $2^{77}$, and ultimately determines its three-agreement maximum.
The present Frobenius argument is a different finite-characteristic
application of its matching identity. It avoids both its transfer bound
and its exhaustive classification.

The general existing results `PrescribedProductList.exceeds_budget`,
`AgreementSubsetListPacking.interleaved_lambda_le_choose_div` and
`ListInterpolationBoundary.good_iff` already imply the subintervals
82–154 and 165–495: ordinary pair packing gives caps
$\lfloor496/6\rfloor=82$ and $\lfloor496/3\rfloor=165$.
The new local rounding adds **budgets 80, 81 and 160–164**, uniformly in
the field. The Frobenius argument additionally adds **157–159** in its
specified characteristic class. The lower bounds use the existing
product-fibre and interpolation constructions.

## Local overlap degrees give the unrestricted upper bounds

Take any finite collection of distinct interleaved affine words, each
with at least $t\ge2$ agreements. Mark exactly $t$ of each word's
agreements, obtaining sets $H_i$. Distinct sets intersect in at most
one site: some component of the difference of the corresponding words
is a nonzero polynomial of degree at most one.

Fix a site $x$, and let $d_x$ be the number of marked sets containing
it. The sets $H_i\setminus\{x\}$, over these $i$, are pairwise
disjoint subsets of the other 31 sites. Consequently
\[
 d_x(t-1)\le31,\qquad
 |\mathcal L|t=\sum_xd_x\le32\left\lfloor\frac{31}{t-1}\right\rfloor.
 \tag{1}
\]
Thus $A(4)\le80$ and $A(3)\le160$. This argument is valid on **every
injective 32-site domain**, including nonsmooth ones, and directly treats
joint agreements. It makes no assumption on the received word or on the
form of the list. The Lean lemmas `local_degree`, `local_packing` and
`affine_upper` implement (1).

## Both lower endpoints

Normalize the sites to $x_j=z^j$. The centre
\[
                         y(x)=x^2-x^{-1}
\]
has exactly 155 affine words at three agreements. If $a,b,c$ are
distinct sites with $abc=1$, put
\[
 \ell_{a,b,c}(X)=(a+b+c)X-(ab+ac+bc).
\]
Then
\[
 x\bigl(y(x)-\ell_{a,b,c}(x)\bigr)=(x-a)(x-b)(x-c).
 \tag{2}
\]
It follows that the exact support of this word is $\{a,b,c\}$, that
no word has four hits on this centre, and that different triples give
different words. Rotation acts transitively on the 32 product classes,
since multiplication of all three roots by $z^h$ changes their product
by $z^{3h}$ and 3 is invertible modulo 32. Each class therefore has
$\binom{32}{3}/32=155$ triples. This count is independent of
characteristic.

The centre $y(x)=x^2$ has exactly 496 words at two agreements: the
secant through distinct $a,b$ is $(a+b)X-ab$, and its discrepancy
is $(x-a)(x-b)$. Every pair supplies a different exact two-site
support. Conversely no two distinct affine words can share a two-site
agreement set, so $A(2)=\binom{32}{2}=496$ on every injective domain.

Replace $x$ by $x/c$ for a coset $c\langle z\rangle$, and repeat
the scalar symbols in every row for any positive width. Combining these
constructions with (1) proves both sides of the first two rows of the
table. Monotonicity and the integer Hamming grid give safety at all
smaller errors and failure at the displayed supremum itself.

## Frobenius excludes two adjacent ordinary leaves

Assume now that $\operatorname{char}F=p\equiv31\pmod{64}$.
For scalar ordinates, call a line *ordinary* if it contains exactly two
of the 32 graph points. A site is a *leaf* if it is on fifteen exact
three-point lines and one ordinary line. Two leaves cannot be endpoints
of the same ordinary line.

Here is a direct proof. Suppose their abscissae are $a,b$. Subtract
their common line, so both ordinates are zero and all 30 other ordinates
are nonzero. Triple lines through $a$ pair those 30 sites; triple lines
through $b$ give a second perfect matching. The two matchings share no
edge, since such an edge would give a line through at least four points.
Their union consists of alternating even cycles. Bipartition every cycle
and collect its two sides into $U,V$, each of size 15.

Multiplying slope equalities along the two matchings and cancelling the
nonzero ordinates gives, with $r=b/a$,
\[
 v:=\prod_{x\in U}\frac{x-a}{x-b}
   =\prod_{x\in V}\frac{x-a}{x-b},\qquad v\ne0.
 \tag{3}
\]
The derivative of $X^{32}-1$ at $a,b$ gives
\[
 v^2=\prod_{x\ne a,b}\frac{x-a}{x-b}=-r.                 \tag{4}
\]
All sites have order dividing 32. Since $p\equiv-1\pmod{32}$,
Frobenius inverts each site, and
\[
 \left(\frac{x-a}{x-b}\right)^p
 =\frac{x^{-1}-a^{-1}}{x^{-1}-b^{-1}}
 =r\frac{x-a}{x-b}.
\]
Therefore
\[
                              v^p=r^{15}v.              \tag{5}
\]
On the other hand, (4) and $r^{32}=1$ give $v^{64}=1$. Writing
$p=64d+31$,
\[
             v^p=v^{31}=(v^2)^{15}v=-r^{15}v,            \tag{6}
\]
contradicting (5) in odd characteristic. The argument remains valid when the ordinates lie in an arbitrary
extension of the field generated by the sites. The Lean theorem
`frobenius_leaf_obstruction_mod` proves the contradiction from
(4)–(5) and $r^{32}=1$.

The residue condition is essential to this proof. At the control prime
127, which is 63 modulo 64, the two algebraic equations have 32 solutions
among the 62 possible square-root candidates for distinct anchor ratios.
Thus (5)–(6) alone cannot prove the obstruction in that characteristic.

### Counting ordinary degrees

Let $t_j$ count exact $j$-point lines, let
$e=t_2$, and let $L=\sum_{j\ge3}t_j$. Let $W$ be the sites on
no line of size at least four, and write $w=|W|$. Each site of $W$
has odd positive ordinary degree, because its triple lines use two of
the other 31 points at a time. Let $c$ count sites of $W$ having
ordinary degree at least three. The other $w-c$ sites are leaves.
The obstruction above ensures that no ordinary edge joins two of them.
Thus
\[
                         2e\ge w+2c,\qquad e\ge w-c,
                         \qquad 4e\ge3w.                \tag{7}
\]
Pair counting and covering sites outside $W$ give
\[
 496=e+3L+\sum_{j\ge4}\left(\binom j2-3\right)t_j,
 \qquad 32\le w+\sum_{j\ge4}jt_j.
\]
For every $j\ge4$, $4(\binom j2-3)\ge3j$. Therefore
\[
             4(496-3L)\ge3\cdot32,
             \qquad L\le\left\lfloor\frac{1888}{12}\right\rfloor=157.
 \tag{8}
\]
This bounds the complete list at three agreements, allowing arbitrarily
many larger collinear sets. It does not assume all rich lines are triples.

For vector ordinates, extend the field by independent transcendental
elements if necessary and take a generic linear combination of the rows.
There are only finitely many triple collinearity tests. Each nonzero
vector test excludes a proper hyperplane of linear combinations, so one
choice preserves every incidence and nonincidence. This preserves the
complete affine-list support pattern: any two graph points determine one
vector affine word, and its other agreements are exactly the vanishing
triple tests. Frobenius is used only on the abscissae and the products in
(3), so it remains available after this extension. This proves (8) at
every positive width without a field-size restriction for scalarization.
The 496-word construction supplies the other side of the third table row.

### The underlying dyadic statement

The matching obstruction is not confined to length 32. For every
$n=2^\nu\ge4$, every field of characteristic
$p\equiv n-1\pmod{2n}$ containing $\mu_n$, every nonzero coset, and
every positive finite width, the number of affine words with at least
three agreements is at most
\[
                    \left\lfloor\frac{n(2n-5)}{12}\right\rfloor.
\]
Indeed adjacent leaves would give $v^2=-r$, $r^n=1$, and
$v^p=r^{n/2-1}v$. But $v^{2n}=1$, while $n/2-1$ is odd, so
$v^p=v^{n-1}=-r^{n/2-1}v$. The same ordinary-degree count gives
$4(\binom n2-3L)\ge3n$. This is a written unconditional theorem with
all its geometric hypotheses specified; its length-32 algebra and
numerical specialization are the ones checked in Lean. It is not a
statement at a fixed positive rate as $n$ grows, since the message
dimension remains two.

## Literal finite fields at every newly settled budget

For the seven field-uniform additions, the verifier certifies prime
fields
\[
                         q=(B2^{58}+c)2^{70}+1
\]
with the following data; it also checks the two upper ends of the intervals.

| $B$ | $c$ |
|---:|---:|
| 80 | 47 |
| 81 | 169 |
| 154 | 33 |
| 160 | 303 |
| 161 | 329 |
| 162 | 871 |
| 163 | 123 |
| 164 | 47 |
| 495 | 145 |

In each case $3^{(q-1)/2}\equiv-1\pmod q$, $v_2(q-1)=70$,
and $q<2^{140}$. Every prime divisor $s\mid q$ must have
$2^{70}\mid s-1$, hence $s>\sqrt q$; this proves primality.
The same identity gives a primitive root $z=3^{(q-1)/32}$.
The checker verifies the actual budget and $q<2^{256}$.

For the three Frobenius additions, use $q=p^2$, with
$r=c2^{32}+1$, $p=30r+1$:

| $B$ | $c$ | $p$ |
|---:|---:|---:|
| 157 | 1793860831 | 231137208081611489311 |
| 158 | 1799563501 | 231871991516107898911 |
| 159 | 1805249431 | 232604618018028257311 |

The verifier checks $r<2^{64}$, odd $c$, and
$3^{(r-1)/2}=-1\pmod r$. As above, every prime divisor of $r$
is larger than $2^{32}>\sqrt r$, proving $r$ prime. Next it checks
\[
 2^{p-1}=1\pmod p,\qquad \gcd(2^{30}-1,p)=1,\qquad r^2>p.
\]
Since $p-1=30r$ and $r>30$ is prime, these identities force $r$
to divide $s-1$ for every prime divisor $s\mid p$. Thus $p$
is prime. All three have $p\equiv31\pmod{64}$,
$\lfloor p^2/2^{128}\rfloor=B$, and $p^2<2^{256}$.

The verifier implements these fields as $\mathbb F_p[i]$, $i^2=-1$,
which is a field because $p\equiv3\pmod4$. It certifies roots of
orders 64 and 32, exhausts all possible square-root candidates in
(4)–(5), and checks the Frobenius ratio identity for every ordered pair
of anchors and every other site. At all twelve displayed fields it
independently enumerates every secant of both lower centres, on both a
subgroup and a nonzero coset. The resulting complete secant histograms are
\[
 y=x^2:\quad 496\text{ lines with two hits};\qquad
 y=x^2-x^{-1}:\quad31\text{ with two hits},\ 155\text{ with three}.
\]
Their pair multiplicities sum to 496, an independent completeness check.

## A sharp extension obstruction for the previous five cubics

There is a second, independent result at dimension four, rate $1/8$.
Fix the actual budget-five prime and primitive root
\[
 p=1701411834604692317464446989748517470209,
 \qquad z=817880667255925111408284359028363541109.
\]
Take the five cubics from [the earlier eleven-hit construction](pp26-small.md#five-words-with-eleven-agreements):
with $F_S(X)=\prod_{j\in S}(X-z^j)$, put
\[
 A=(0,1,16),\quad B=(3,17,31),\quad C=(4,17,20),\quad D=(12,17,28),
\]
\[
 P_0=0,\quad P_1=F_A,\quad
 P_2=\frac{F_A(z^9)}{F_B(z^9)}F_B,\quad
 P_3=\frac{F_A(z^7)}{F_C(z^7)}F_C,\quad
 P_4=\frac{F_A(z^{15})}{F_D(z^{15})}F_D.
\]
The exact result is
\[
 \max_{P_5\notin\{P_0,\ldots,P_4\},\ \deg P_5\le3}
 \max_y\ \sum_{i=0}^{5}|\{x:P_i(x)=y(x)\}|=\boxed{63}.   \tag{9}
\]
In particular **no sixth cubic can extend these five to eleven hits
each, even after changing the received word arbitrarily**: six times
eleven is 66. The previous audit fixed the received word and found only
five rich cubics. Equation (9) allows every received word and every
sixth cubic in the named field. The proof uses a complete exact enumeration. It does not exclude configurations having a different set of
five initial cubics.

### Why the enumeration is complete

At a site $x$, let $M_x$ be the largest equality block of the five
fixed heads. Direct evaluation gives fourteen sites with $M_x=1$,
fourteen with $M_x=2$, three with $M_x=3$, and one with $M_x=4$.
Their sum is 55. Among the fourteen double sites there are **fifteen**
maximal double blocks: one site has two distinct blocks of size two.
Both values must be retained in the enumeration.

Adding a sixth distinct cubic raises the local maximum by one precisely
when it meets a maximal old block. Let $g$ be the number of such gains,
$h$ those on singleton sites, and $d$ those on double sites. Its five
nonzero differences have at most fifteen roots altogether. Hence
\[
                         2g-h\le15.                    \tag{10}
\]
A total score of at least 64 would require $g\ge9$, so $h\ge3$.
If $h\ge4$, four singleton matches determine the cubic. If $h=3$,
(10) forces exactly six further gains, all at double sites; three
singleton matches and one double match determine it. The two exhaustive
interpolation families are therefore:

* every four-subset of the fourteen singleton sites, with all five
  possible old values at each site;
* every three-subset of the singleton sites and every maximal double
  block at an outside site, with all five values at each singleton.

Their total size is
\[
             \binom{14}{4}5^4+\binom{14}{3}\,15\,5^3
             =1,308,125.
\]
The program interpolates the unique cubic on each selection and removes
duplicates and the five original heads. This leaves **1,286,865** new
cubics. Every possible counterexample to (9) is in this finite set.

| Singleton hits $h$ | New cubics |
|---:|---:|
| 3 | 667,395 |
| 4 | 619,195 |
| 5 | 272 |
| 6 | 2 |
| 7 | 1 |

For each new cubic the program counts $d$ and applies the additional
safe bound
\[
 g\le h+d+\min\!\left(4,\left\lfloor\frac{15-h-2d}{3}\right\rfloor\right).
 \tag{11}
\]
There are only four other sites, each costing at least three pair roots
per gain. Every candidate for which (11) permits nine is evaluated at
all sites; so are all candidates with $h\ge5$, to retain a lower
witness. All retained gains are at most eight. The multiplicity check
\[
 \sum_{P\text{ new}}\left[\binom{h(P)}4+\binom{h(P)}3d(P)\right]
   +5\binom{14}4+30\binom{14}3=1,308,125
\]
independently accounts for every interpolation loop, including the two
maximal double blocks at the same site.

### Attainment and scope

The following coefficients, in increasing powers of $X$, give gain
eight and hence attain 63:

```text
1493877964121120657774288636296390154028
1449012238071310806306324233793073872624
652716394726440736686596563768025439454
1161941695543253807293575122587639089093
```

The verifier chooses a largest equality block at each site, constructs
its received word, and directly checks that the six exact support sizes
sum to 63. The JSON transcript contains the centre and all six supports.
It also certifies the named prime by its 67-bit power-of-two order factor
and verifies the primitive root and actual budget five.

Equation (9) transports to every coset. It also bounds an **arbitrary
sixth interleaved word** when the first five words repeat these fixed
cubics in every row. To see this, choose a linear combination of rows
whose coefficients sum to one. It fixes all five repeated words. For
each of them, coincidence of the projected sixth word excludes a proper
affine hyperplane of coefficients, since the sixth vector word is
distinct. The field has more than five elements, so coefficients avoiding
all five hyperplanes exist. Projection preserves all joint agreements
and reduces to (9). Repeating the scalar maximizer supplies the reverse
inequality at every positive width.

This obstruction applies to extensions of the specified family.
The unrestricted budget-five question still needs an upper bound or
a different six-word construction at eleven agreements.

## Verification and remaining gaps

Run from the repository root:

```sh
python3 -B scripts/probes/probe_pp26_smalllines.py \
  --audit-cubic-extension --certificate /tmp/smalllines.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSmallLines.lean
```

`resolution_eighty` and `resolution_one_sixty` supply
`GrandListResolution` directly for the stated regimes. Their axiom reports are exactly `propext`, `Classical.choice`,
and `Quot.sound`. The local overlap lemmas, the two upper bounds, both
lower endpoints, and the Frobenius algebra also pass the focused check.
`ordinary_charge_bound` checks (8) from the displayed counting inputs;
it does not formalize the geometry producing them. All reported axiom
sets are subsets of the same three permitted axioms.

The characteristic-congruence theorem and the matching extraction are
written mathematics. The field certificates, exact centre censuses and
optional cubic calculation are reproducible integer computations, not
Lean proofs. No new axioms, admissions, or unchecked numerical assumptions
are used. At this length, affine budgets 8–79 and 155–159 in general
characteristic remain outside the new intervals; even in the Frobenius
class, budgets 155–156 remain unresolved here. The unrestricted cubic
budget-five case and the production-length thresholds remain open.
