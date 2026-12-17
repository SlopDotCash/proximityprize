# Reconstructing the missing labels from cubics

## Why look at the complement?

In a large list there are two ways to replace three agreement sites.
One can leave most of a message in place and study how its polynomial
changes. Or one can forget the message and ask which triples of roots
it left out. In a set of 36 labels each such triple supplies a cubic.
Three independent cubics already reveal all the parity checks of the
received data on those 36 labels, up to scale.

Now hide **two of the labels themselves**, keeping 34. If the three
cubics have their roots among the 34, we can read the checks without
knowing the two names we hid. Repeating the operation gives a graph.
Every edge tells us how the checks change on deleting one endpoint.
Two adjoining edges must give the same answer at their shared vertex.
This allows us to reconstruct the actual grid coordinates at the
other ends.

The distinction from the [three-error bound](list-fibre-directions.md)
is important. With scalar errors there is room for three independent
cubics, so counting only pencils misses the main case. Here their
independence lets us identify a whole component of the graph from
information *inside* the 34 labels. Even a common quadratic denominator
along the entire component leaves at most 36 possibilities. We use
the [cross-ratio lifting argument](list-palette-stars.md#2-all-cross-ratios-lift)
and a parity argument on successive groups of roots to prove this.

## Results and scope

Use the [scalar prediction problem](list-structure.md#5-the-remaining-mathematical-question).
Fix a prime $p$ in the sponsor range, $S$ any 254 labels of $\mu_{256}$,
one word $w$ on $S$, and a set of at most $2^{22}$ allowed values at one
missing label. Suppose $M$ distinct scalar polynomials of degree below 32
satisfy the prediction test and have at least 33 agreements each. Put
$$
 B=154095187621958656428822154526901524485
$$
and suppose $M\ge B$. Choose any 33 agreements $T$ for each message.
Two such sets cannot share 32 labels. Write $L_T(X)=\prod_{a\in T}(X-a)$.

* For a uniform marked message and a uniform exterior triple $E$,
  the mean number of triples $Q\subset T$ for which $T-Q+E$ is
  also selected is greater than **2.3554**. This part needs neither
  a special grid nor a prediction test.
* Even after excluding the ordinary product mechanism, on average
  more than **92** different pairs of triples in $T$ give the same
  ratio at a pair of exterior sites, in the precise sense of §3.
* For a uniform 34-set $K$, the graph defined in §4 has on average
  more than **841** edges. More than **749** on average are regular.
  The corresponding bounds at the BLS prime are **1004** and **894**.
  After repeatedly removing vertices of degree below four from the
  regular graph, more than **95** edges remain on average. At BLS,
  requiring degree at least five still leaves more than **24**.
* In either surviving graph, erase the names of the vertices. Keep the incidence
  graph and three independent internal cubic witnesses for each
  edge. The labels in each connected component have at most **36**
  possible assignments. A component with an edge at whose two ends
  the incident quadratics both vary has at most **one**.
* For a marked selector and four random exterior labels, more than
  **1.56%** of samples have at least four deletions with independent
  triples as in §7. At BLS the fraction exceeds **4.94%**.
  On each such 37-set the omission data determine *all* the
  selected predictions at the query together, up to one affine
  change. The same holds across overlapping sets as in §8.

These are necessary conditions. They do not bound the number of
simultaneously realizable graphs. Even a complete solution of this
prediction problem would leave the unrestricted physical problem,
including lists with dispersed hits.

## 1. Three-site exchanges without assumptions on the word

For a fixed 30-set $C$ take the triples extending it to selected
33-sets. They form a linear triple system on 224 sites, meaning two
distinct triples meet in at most one site. Write $m$ for their count
and $d_i$ for the degrees. Thus $d_i\le h=111$. Join the three pairs
of every triple to make a simple graph with degrees $2d_i$.

An edge $ij$ costs
$$
 h(d_i+d_j)\le h^2+d_i d_j
$$
by expanding $(h-d_i)(h-d_j)\ge0$. Sum over directed edges, then
allow *all* ordered pairs in the last term. This gives
$$
 4h\sum d_i^2\le 6h^2m+9m^2 .
$$
Exactly $\sum_i d_i(d_i-1)$ ordered pairs of distinct triples meet.
Consequently the number $r_C$ of ordered disjoint pairs satisfies
$$
 444r_C\ge435m^2-73038m .
$$
Each exchange counted in the first assertion determines its core
uniquely. Now $\sum_C m=5456M$ and there are $\binom{254}{30}$ cores.
Cauchy gives
$$
 \frac{\sum_C r_C}{M\binom{221}3}
 \ge\frac{5456}{444\binom{221}3}
 \left(\frac{435\cdot5456 B}{\binom{254}{30}}-73038\right)>2.3554.
$$

## 2. What two exchanges predict

Use exterior discrepancies
$$
 u_x=(w(x)-f(x))/L_T(x),\qquad U_x=xu_x .
$$
Write $E=\{x,y,z\}$ and let $Q$ denote both a deleted triple and
its monic cubic. If $T-Q+E$ is selected, the message difference
is $L_{T-Q}$ times an affine polynomial. Its three affine values
on $E$ must be $u_xQ(x),u_yQ(y),u_zQ(z)$.

For two exchanges $Q,R$ set
$$
 D_{Q,R}(a,Z)=\frac{Q(a)R(Z)-R(a)Q(Z)}{a-Z}.
$$
Eliminating the value at $z$ in the two collinearity equations gives
$$
 u_x D_{Q,R}(x,z)=u_y D_{Q,R}(y,z).                    \tag{1}
$$
The divided differences have degree at most two in $Z$. If both
displayed values of $D$ vanish, $Q-(Q(z)/R(z))R$ vanishes on
$E$, so $Q,R,L_E$ are dependent. These three cubics then have
disjoint root sets. Indeed any common root of $Q,R$ would also
be a root of $L_E$.

Otherwise, when $u_x u_y\ne0$, (1) determines $u_x/u_y$ from the
labels alone. For this fixed nonzero ratio the equation in $z$
is a **nonzero** polynomial of degree at most two. If it vanished
identically, clearing $(x-Z)(y-Z)$ would give a relation between
$Q(Z),R(Z)$ with affine coefficients. The coefficient of $R(Z)$
at $Z=y$ is $-u_yQ(y)(x-y)\ne0$. Yet $Q,R$ can share at most
one root, leaving coprime factors of degree at least two. This
proves nonvanishing.

For fixed $T,x,y$, a triple $Q$ cannot recur at a second $z$.
The two new selectors would share the same 32 sites. Thus many
identities cannot be explained by simply reusing one cubic at
each extension.

### The checks on 36 sites

For $J$ of size 36 and a polynomial $A$ of degree at most three put
$$
 s_J(A)=\sum_{a\in J}w(a)A(a)/L'_J(a),\qquad s_i=s_J(X^i).
$$
An interpolant of degree at most 31 contributes zero by the formula
for the leading coefficient. When $J=T+E$,
$$
 s_J(A)=\sum_{a\in E}u_a A(a)/L'_E(a).
$$
Each omitted triple of any selector in $J$ gives a cubic killed
by $s_J$. With two or more selectors $s_J$ cannot be zero or a
multiple of evaluation at a point. A zero syndrome would force
all three discrepancies to vanish by interpolation. Evaluation
at infinity cannot kill a monic cubic. A finite evaluation must
be at a root of each omitted triple, and forces all discrepancies
except possibly there to vanish. Agreement at 35 sites makes a
second message impossible.

Call $s_J$ flat if $s_1=s_2=0$. For a nonzero syndrome this says
precisely that the three $U_a$ are equal and nonzero, by the two
interpolation checks for a constant. In this case every omitted
triple has the same product.

At a fixed root $v$ the remaining pairs of the omitted triples
are disjoint and satisfy
$$
 (s_3-vs_2)-(s_2-vs_1)(a+b)+(s_1-vs_0)ab=0.
$$
The coefficients cannot all vanish. Four such pairs force
a common product or all antipodal pairs. Indeed, solve the
bilinear relation for one root in terms of the other. The map
is an involution and cannot be degenerate since a degenerate
relation forces a common root. Apply §5 to the eight matches.
Outside the flat case the first possibility needs $s_2-vs_1=0$
and thus occurs at at most one $v$. The second needs
$s_1-vs_0=s_3-vs_2=0$ and likewise occurs at most once.
In particular at most $\lfloor(31\cdot3+2\cdot16)/3\rfloor=41$
omitted triples can lie inside $T$ in a nonflat window.

We also use the disjoint cubic pencil count from the same reference.
Write $P_J$ for the number of unordered triples of mutually disjoint
monic cubic locators in a pencil on $J$, independently of the word.
For a uniform $J$,
$$
 \mathbb E P_J\le 2259114\frac{\binom{245}{27}}{\binom{254}{36}}
 <0.02025,\qquad
 \mu=\mathbb E\,\#\{T\subset J\}=\frac{M\binom{221}3}{\binom{254}{36}}
 \ge3.6696 .
$$

## 3. Charging the triples explained by a product

Choose $T$ and then an unordered exterior pair $x,y$ uniformly.
When $U_x,U_y$ are nonzero and different, count each pair of
different triples $Q,R\subset T$ giving exchanges with the same
new set $\{x,y,z\}$ and nonzero discrepancies at all three sites,
provided $Q,R,L_E$ are independent. Otherwise count zero.
Every counted pair gives a prediction (1).

### The level and shadow estimates used below

Let $\ell_i$ be the sizes of the nonzero levels of $U$ outside $T$.
Set $t_i=\min(\ell_i,25)$ for $\ell_i\le33$ and $t_i=0$ otherwise.
Write $N=\sum\binom{\ell_i}2$ and $N'=\sum\binom{t_i}2$. We use
$$
 \mathbb E N'<1501,\qquad \mathbb E(N-N')<28,\qquad
 \mathbb E\sum_{\ell_i\ge59}\binom{\ell_i}2<2.             \tag{2}
$$
The first bound is the [truncated two-anchor estimate](list-ratio-samples.md#5-the-cost-of-truncating-at-25).
The [joint tail estimate](list-lifted-paths.md#7-removing-the-explanation-that-defeated-the-local-test)
pays for deleting the levels above 33 entirely.
For the third use the large supports in the same tail proof.
A level of size $\ell$ gives $33+\ell$ agreements with
$f+\lambda L_T/X$, where $\lambda$ is its value.
There are at most 182 such references on 92 or more labels.
Outside a largest one their supports have size at most 143.
The normalized charge is therefore bounded by
$$
 \left(181\binom{143}{32}\binom{110}2/33+
 2^{22}U_{33}\binom{221}2\right)/B<2
$$
with the [uniform one-value bound](list-uniform-anchor.md).
At BLS the [tighter calculation](list-exchange-cycles.md#5-keeping-the-full-distribution-of-product-counts)
gives $\mathbb E N<1037$.

For a product $b$ let $t(b)$ count pairs of $T$ of product $b$.
For any function $a$ with $a(0)=0$, define $g(0)=0$ and
$$
 g(j)=(33a(j)-2j g(j-1))/(33-2j),\qquad 1\le j\le16.
$$
Then $H(T)=\sum_b a(t(b))$ is the mean of $G(I)=\sum_b g(t_I(b))$
on the 32-subsets $I$ of $T$. Indeed the product pairs form a
matching. Use the [two-matching moment tables](list-exchange-cycles.md#5-keeping-the-full-distribution-of-product-counts)
on the full 256-grid. The following upper bounds hold for the
mean and standard deviation of $G$ there.

| $a(j)$ for $j>0$ | Mean | Standard deviation |
|---|---:|---:|
| $(j-4)_+$ | 10.839 | 3.863 |
| $(1/3-2/(j+1))_+$ | 0.0913 | 0.0819 |

Put $q_0=\binom{256}{32}/(33B)$. The marked 32-subsets are all
distinct. Their distribution is uniform on a set of relative size
at least $1/q_0$. Thus a statistic with mean $m$ and standard
deviation $\sigma$ on the full grid has conditional mean at
most $m+\sqrt{q_0-1}\,\sigma$, by centered Cauchy. Also
$\mathbb E(H(T)-m)^2\le q_0\sigma^2$ by Jensen. In both inequalities use the true mean $m$, and only
then bound the resulting expressions using the table.

### The cost of flat windows

Write $W=\sum_i\binom{t_i}3/\binom{221}3$. From (2),
$$
 \mathbb E W\le w_*=\frac{23\cdot1501}{219\binom{221}2},\qquad
 W\le w^*=\frac{8\binom{25}3+\binom{21}3}{\binom{221}3}
$$
by maximizing with total at most 221 and cap 25.
In particular the mean fraction of exterior triples giving a
nonzero flat syndrome is less than
$w_*+28/\binom{221}2<0.00764$. Here the extra triples cost at most
$219/3$ per excess pair when a whole level was dropped, and for
truncation use the finer split just below.

A triple product $b$ occurs among deleted triples at most
$$
 \frac13\sum_{x\in T}t(b/x)
 \le (132+H(T))/3
$$
times, using the first row in the table. In a flat window the
product is prescribed. Therefore the mean number of exchanges from
the truncated levels, averaged over all $T,E$, is at most
$$
 ((132+10.839)w_*+3.863\sqrt{q_0 w_* w^*})/3<0.346.
$$
For the remainder, each extra pair through level size 58 costs
at most 28 extra triples, by differencing the binomials.
Above this size charge the whole triple count at 73 per pair.
Since levels above 33 were dropped entirely, each pair on a
level above 58 is already included in $N-N'$. Hence (2) gives a
mean excess triple budget of $28\cdot28+45\cdot2$. At most 176
deleted triples can have any given product by pair packing.
The remaining contribution is below
$176(28^2+45\cdot2)/\binom{221}3<0.087$.

### Other losses

If $e$ counts extra agreements of $f$, its full agreement set
uses $\binom{33+e}{32}\ge33+528e$ disjoint 32-subsets.
A new triple containing two extra agreements gives no exchange,
since the two messages would agree at 32 sites. A new triple
containing one has nonflat syndrome and at most 41 exchanges.
The loss is at most
$$
 \frac{41\cdot3}{221}\frac{\binom{254}{32}/B-33}{528}<0.271.
$$
If $r$ exchanges remain in a window there are at least $r-1$
pairs. The dependent ones cost at most $3\mathbb E P_J/\mu<0.017$
over marked windows, since one can designate any one of three
disjoint cubic locators as the original omission.
For every other pair at least two choices of the anchor pair
inside $E$ have different $U$ values. Each anchored prediction
is unique in its third site by §2. Thus the required mean exceeds
$$
 \frac{2\binom{221}3}{\binom{221}2}
 (2.3554-1-0.346-0.087-0.271-0.017)>92 .
$$

## 4. The graph visible from 34 sites

Fix a 34-set $K\subset S$. Use as vertices the 220 other labels.
Put an edge between $x,y$ if $J=K+x+y$ has nonflat syndrome
and the omitted cubics **supported inside $K$** span dimension
three. Keep any three independent ones. Their common annihilator
recovers $[s_J]$ by linear algebra on four coefficients.

For $s=(s_0,s_1,s_2,s_3)$ let $q_s$ be the binary quadratic whose
coefficients in ascending powers of $X$ are
$$
 (s_1s_3-s_2^2,\ s_1s_2-s_0s_3,\ s_0s_2-s_1^2).
$$
The two rows $(s_0,s_1,s_2)$ and $(s_1,s_2,s_3)$ are independent
by the evaluation exclusion in §2. Thus $q_s$ spans their common
kernel. Call the edge regular if neither $x$ nor $y$ is a root
of $q_s$. We will keep only regular edges for reconstruction.

### Trimming a 36-set

Start with all its omitted triples. Discard flat windows altogether.
Remove triples containing antipodes, then trim the vertex degrees
to at most two. If the degrees after the antipodal removal were
$d_v$, at most $\sum_v(d_v-2)_+$ further deletions are needed.
Charge the original incidences at $v$ a price $(d_v-2)_+/d_v$
when $d_v>0$. Here are all the costs, in units of $\mu$.

1. Flat windows with nonzero syndrome cost below $0.00764$ by §3.
   A zero syndrome window has at most one selector. We may simply
   leave it untouched, since its count is already below two.
2. Antipodes cost at most $3\cdot110/\binom{221}2$, by choosing
   one of at most 110 antipodal exterior pairs and a third label.
3. A vertex with $d_v\ge3$ for which the remaining pairs have a
   common product is charged as follows. From one marked selector
   $T$ the omitted triple is $\{v,x,y\}$. The other $d_v-1$ pairs
   lie in $T$ and have product $xy$, hence $d_v\le1+t(xy)$.
   The exchange forces $U_x=U_y\ne0$, since for a deleted pair
   $Q$ of this product one has $Q(x)/x=Q(y)/y\ne0$ and
   $u_x Q(x)=u_y Q(y)\ne0$. The message difference is the vanisher
   of the common 31 sites times a nonzero constant by distinctness.
   The price is bounded by
   $$
     2/3+(1/3-2/(1+t(xy)))_+ .
   $$
   There are at most 110 exterior pairs of any given product.
   Using the second row of the shadow table, the mean sum of
   prices over exterior pairs is below
   $$
      (2/3)\cdot1529+
      110(0.0913+0.0819\sqrt{q_0-1})<1059 .
   $$
   At BLS replace 1529 by 1037 and 1059 by 731.
   Multiply by $3/\binom{221}2$ to account for the third site.
4. At a vertex with three pairs of different products we must pay
   $1/3$ per incidence. Two equal products would force the sum
   coefficient in the pair equation to vanish, since two different
   pairs with equal product have different sums. Then all products
   would agree. After antipode removal four pairs of different
   products are impossible. The next
   subsection bounds the total price by
   $2142.37/\binom{221}2$.

### Why three pairs need a separate calculation

Take the exponents $(0,132),(1,130),(3,126)$ in the 256-grid.
All three pairs are nonantipodal and their products have distinct
exponents. Yet their monic quadratics lie in a pencil. For example,
write $u$ for a primitive root. The rows
$(1,x+y,xy)$ are
$$
 (1,1-u^4,-u^4),\quad(1,u-u^2,-u^3),\quad
 (1,u^3-u^{-2},-u).
$$
Their determinant vanishes. The proof must count how often both
of the alternative pairs lie in $T$.

For a gain $x,y$ the loss candidates are bucketed by $Q(x)/Q(y)$.
For a nonproduct pencil the two remaining pairs must constitute
an entire double bucket. Indeed the pairs avoid the gain labels,
and the ratio specifies a matching by injectivity of
$z\mapsto(x-z)/(y-z)$. Its linear equation on quadratic
coefficients also kills the gain locator, which vanishes at both
points. Three or more bucket members would give four pairs in
one pencil, hence a common product since the gain is nonantipodal.
The [pair transfer](list-ratio-height.md#a-direct-check-for-pairs)
preserves this partition at all the primes in question. On the
full grid count one mark for each nonantipodal gain and double
bucket of nonantipodal losses. Its four sites are the losses.
Let $X(T)$ count marks whose four sites are in $T$, even allowing
gain sites in $T$. For a fixed incidence there is at most one
choice of the two other pairs once the gain is fixed, because
$u_x/u_y$ specifies the bucket. Thus the charge is at most
$\mathbb E X(T)/\binom{221}2$ after including the third site.

There are 7,999,488 marks. The counts of ordered pairs of marks by
intersection size zero to four are
$$
 60064439228416,\quad3855638028288,\quad71351218176,\quad
 371597312,\quad8189952.
$$
To reproduce them take gain exponents $0,v$ for $1\le v<128$,
then allow all 256 rotations. For each $j$-subset of a mark, record
its orbit under rotation. If an orbit with stabilizer size $s$
appears $c$ times before rotation, its contribution to the sum of
squared $j$-subset degrees is $256sc^2$. The orbit contains $256/s$
sets of degree $sc$. The sum counts a pair meeting in $i$ points
$\binom ij$ times, so descending subtraction recovers the table.

Put $p_i=\binom{32}i/\binom{256}i$. The mean on 32-sets is the
mark count times $p_4$, and the second moment weights the displayed
counts by $p_{8-i}$. Apply centered Cauchy from §3, then multiply by
$33/29$ since a marked four-set survives 29 of the 33 single
deletions. The result is $\mathbb E X(T)<2142.37$.

### From survivors to edges

Write $n_J$ for the number after trimming. It is at most 24 by
the degree cap. For fixed $J$, let $p_J$ be the probability of a
regular edge on deleting a uniform pair from $J$ to form $K$.
We claim
$$
 n_J-2\le 22\cdot\frac{630}{561}\,p_J+P_J .                \tag{3}
$$
For the version counting all edges drop the factor $630/561$.

For $n_J\le2$ there is nothing to show. At rank two any shared
root belongs to the entire pencil, impossible at maximum degree
two when there are three or more triples. Thus the triples are
disjoint and $P_J\ge\binom{n_J}3$. Distinct monic cubics cannot
give rank one. At rank three with $n_J\le12$, fix a basis.
Avoid its at most nine roots and the at most two roots of $q_s$
when deleting. This leaves at least $\binom{25}2$ of 630 choices,
enough for (3), even without its factor. For $n_J\ge13$ at most
four triples are lost by any deletion. If some deletion leaves rank
below three, then $P_J\ge\binom93$ by the disjointness argument.
Otherwise every deletion avoiding the two poles works, giving
at least $\binom{34}2=561$ choices. This proves (3).

A uniform $J$ followed by a uniform deletion is equivalent to a
uniform $K$ followed by a uniform exterior pair. The lower bound
for the mean regular edge count is therefore
$$
 \frac{\binom{220}2}{22}\frac{561}{630}
 \left[
 \mu\left(1-0.00764-\frac{3}{\binom{221}2}
          (110+1059+2142.37/3)\right)-2-0.02025
 \right]>749 .
$$
The analogous calculations give the other entries in the statement.
In a graph on 220 vertices, removing vertices of degree below $d$
successively loses at most $220(d-1)-\binom d2$ edges, since the
last vertices have fewer possible neighbors. This proves the
claimed survival bounds.

## 5. Six matches on a dyadic grid

**Lemma.** A projective transformation $M$ of the line mapping at
least seven distinct members of $G=\mu_{256}$ into $G$ is $aX$
or $a/X$ for $a\in G$. The number six is sharp.

It suffices to prove this over the complex numbers. Indeed take
any three matches, lift the roots by a chosen generator, and
interpolate the unique complex projective transformation on those
three pairs. The [cross-ratio transfer](list-palette-stars.md#2-all-cross-ratios-lift)
makes every other match persist. A rotation or reflection descends
by the same three pairs.

Work over the complex numbers. Suppose there are seven or more
matches, and neither special form holds. A match $x\mapsto y$ is
exceptional if $-x\mapsto-y$ is also a match. There are at most
two such matches. For $M=(aX+b)/(cX+d)$ the equation
$M(-x)=-M(x)$ requires $acx^2-bd=0$. Identical vanishing would
give one of the two special forms.

By independent rotations put all matches on the smallest possible
dyadic grid $\mu_N$. Then $N\ge8$. Color each pair by the parities
of its source and target exponents. Here are two rules valid even
for a subset of matches on any dyadic grid of size at least four.

1. At most three colors occur. The match rows $(1,x,y,xy)$
   satisfy one nonzero linear relation. Write $\pi=\zeta_N-1$
   and change the four columns by an invertible transformation
   so that the rows are
   $$
       (1,(x-1)/\pi,(y-1)/\pi,(x-1)(y-1)/\pi^2).
   $$
   These entries are integral. Reducing modulo $\pi$ gives
   $(1,i,j,ij)$ over $\mathbb F_2$ for color $(i,j)$, by
   the geometric sum formula. The four possible rows are
   independent, contradicting the vanishing of a determinant
   if all occur.
2. If a color contains three matches, every match of a different
   color has opposite parity in both entries and is exceptional.
   Three matches put the map over $\mathbb Q(\zeta_N)$.
   Let $\epsilon,\eta$ be the two signs of that color. The
   automorphism $\sigma:\zeta_N\mapsto-\zeta_N$ implies
   $M^\sigma(\epsilon X)=\eta M(X)$ by uniqueness on three pairs.
   A change of just one sign on another pair would contradict
   injectivity or nonvanishing. A change of both signs forces
   $M(-x)=-M(x)$.

Some color contains at least three matches. Minimality requires
another color, which must consist of an exceptional antipodal pair.
Normalize it by rotations to $1\mapsto1,-1\mapsto-1$. The other
matches now have odd source and target exponents. The map is
$(aX+b)/(bX+a)$ and commutes with inversion. Hence the remaining
matches are stable under simultaneous inversion.

Multiply both lists of remaining labels by $\zeta_N^{-1}$.
They now lie on the half-size grid. The involution inherited from
inversion is
$$
        (u,v)\longmapsto (\zeta_N^{-2}/u,\zeta_N^{-2}/v).
$$
It flips **both** parity bits on the smaller grid. The colors
present come in opposite pairs, so there must be exactly two
by Rule 1. At least five matches remain. Rule 2 again forces
an exceptional match, impossible since rotations preserve
exceptionality and both exceptional labels were removed.

For sharpness the three pairs of §4 lie in a quadratic pencil.
The relation $Dxy+E(x+y)+F=0$ defining the pencil gives a
projective involution by solving for $y$. It is invertible since
a degenerate relation would force one common root among disjoint
pairs. It exchanges all three pairs, and is neither a grid rotation
nor a reflection.

## 6. Propagation along the graph

Fix $K$ and write $s$ for the projective syndrome of an edge.
Define
$$
 U_s(x)=[s_1-xs_0:s_2-xs_1:s_3-xs_2].
$$
This is a projective isomorphism onto the line $q_s^\perp$.
For incident edges $xy,yz$ with respective syndromes $s,t$,
$$
             U_s(x)=U_t(z).                               \tag{4}
$$
Indeed dropping $x$ multiplies the interpolation test by $X-x$,
leaving precisely the syndrome on $K+y$. The same holds on
dropping $z$ from the second window. The restrictions are
nonzero by independence of the two rows.

If $q_s$ and $q_t$ are distinct projectively, their lines
intersect at one point. Therefore (4) recovers $x$ and $z$
uniquely. If they agree, then $z=U_t^{-1}U_s(x)$.
This transformation is nonidentity by the distinct labels and
its fixed points are exactly the roots of $q_s$.

Indeed let $A,B$ be the consecutive rows of $s$. The two rows
of $t$ have the form $aA+bB,cA+dB$. Their overlapping entries
say that $(c,d-a,-b)$ annihilates both $A$ and $B$. Meanwhile
$U_t(x)$ has coordinates $(c-ax,d-bx)$ in that basis, so the
fixed-point equation is
$$
                 c+(d-a)x-bx^2=0.
$$
Its coefficients are not all zero by nonidentity. The homogeneous
quadratic must therefore be proportional to $q_s$.

Thus the six-match lemma leaves at most six choices for the
two ends of a walk, except for rotations and reflections.
A nonidentity rotation would require $q_s$ to vanish at zero
and infinity, precisely the excluded flat syndrome. A reflection
requires $q_s$ proportional to $X^2-a$ and sends $x$ to $a/x$.
For a fixed first edge at a vertex, **at most one** other edge
there can yield a reflection, since the first quadratic fixes
$a$ and the neighbors have distinct labels.

Choose one edge in a component of minimum degree at least three.
At each end pick another incident edge giving a nonreflection.
This can be done from the edge certificates alone by forming
the maps in (4). There are at most six possibilities for each
endpoint of the original edge. Once they are given, (4) propagates
deterministically through the component. This proves the bound
of 36, including bipartite graphs. If at each end we can pick an
edge with a different quadratic, both labels are uniquely known.

The edge data have one further invariant. On a regular edge the
projective syndrome on $K$ is
$$
 [s_2-(x+y)s_1+xy s_0:s_3-(x+y)s_2+xy s_1].              \tag{5}
$$
It is nonzero since
$(s_1-xs_0)(s_3-xs_2)-(s_2-xs_1)^2=q_s(x)\ne0$.
Hence the two consecutive rows of length two after restricting at
$x$ are independent. It must agree
on every edge, even across different connected components.
Given this invariant and either endpoint, the other endpoint is
unique. Indeed the same determinant makes the next restriction injective. Consequently each component
containing two adjoining edges of distinct quadratics can supply
at most one placement **for a fixed (5)**. The remaining components
have constant quadratic.

On such a constant component, $q_s w=A$ holds with one polynomial
of degree at most 33 on $K$ and the entire component. On each
edge this is the pair of interpolation checks $s(q_s)=s(Xq_s)=0$,
and 34 common values on $K$ fix the numerator. This is a polynomial
identity on those sites even in the presence of poles on $K$.
It does not imply that the rational reference holds outside them.

There are two useful refinements. First, one label propagates
along any walk of even length by (4). In a connected nonbipartite
graph every vertex can be reached by such a walk, by inserting a
detour through an odd cycle if necessary. This gives at most six
placements for the whole component. Second, one component fixes
(5) once placed. If there are $c\ge1$ components, there are at
most $36\cdot 6^{c-1}$ joint placements. If any one of them is
nonbipartite this improves to $6^c$.

## 7. Four different deletions of a 37-set

We can force a comparison even one dimension higher. Take a uniform
marked message and four uniform exterior sites, and let $H$ be their
union with the selector. Call $x\in H$ rich when the omitted triples
in $H-x$ span a three-dimensional space of cubics. These tests
use all selected triples, without trimming or rejecting flat windows.

**Theorem.** More than **1.56%** of these marked samples have
at least four rich deletions. At BLS the fraction exceeds **4.94%**.
Each such sample either has a common quadratic relation
$q w=A$ through all 37 sites, $\deg A\le33$, or the rich deletions
determine distinct quadratics on one smooth conic. In the latter
case the four full checks determine the parent uniquely. Even
the *quadratics alone* leave at most two possible parent pencils
if no three deletions lie in one fibre of the cubic map below.

### A saving when two deletions have the same obstruction

Now sample $H$ uniformly among 37-sets. Write $k$ for its number
of selectors. View the $k$ complementary four-sets as edges.
Write $d_x$ for the number at $x$ and $l_{xy}$ for the number
containing both $x,y$. Thus $\sum d_x=4k$, and the mean of $k$
is $m=37\mu/4$. Two four-sets meet in at most two labels.
At a pair $x,y$ the remaining two labels of the edges through it
form a matching of size $l=l_{xy}$ on the other 35 sites.

Suppose there are at most three rich vertices. Put them in a
set $R$ of size three, padding arbitrarily. Let $Z$ count the
edges disjoint from $R$. We have
$$
 \sum_{x\in R} d_x
 \le k-Z+6+\sum_{\{x,y\}\subset R}(l_{xy}-2)_+ .
$$
Indeed every edge meeting $R$ pays one plus at most the number
of pairs it contains there.

For the 34 other vertices allow two each. If $d_x\ge3$ the
omitted triples in $H-x$ are in a pencil. If they are disjoint,
pay $d_x-2$ from $P_{H-x}$. Otherwise they have one common
vertex $y$ and $l_{xy}=d_x$. Charge $l-2$ to this pair.
In total the baseline for $3k$ is now $74-Z$.

A pair of multiplicity $l\ge3$ can be charged at most twice.
Call it a product pair in this count when its **remaining**
pairs have one common product. For these pay only $l-1$ in total.
This suffices immediately for one charge. If charged twice,
both vertices are outside $R$, and each occurs only in edges
through the other. Such doubly charged pairs form a matching.
At most three of their $l$ edges can meet $R$ because the two
remaining labels form a matching. Thus at least $l-3$ avoid $R$,
paying the difference $2(l-2)-(l-1)$ from $Z$.

One edge can spend that credit twice if it consists of two
doubly charged product pairs. Add back one for every such edge.
For its selector $T$, each of these pairs can replace a pair
of $T$ with the same product, by using another edge through
the other pair. So both pairs have equal nonzero $U$ within
the pair. This gives a bound independent of the padding in $R$.
Call the overcount $D_H$, bounding it by all such unordered
pairs of level pairs. Since $N'\le2610$, (2) gives
$$
 \frac{\mathbb E D_H}{m}
 \le \frac{\mathbb E N^2}{2\binom{221}4}
 \le \frac{2610\cdot1501+(24310+2610)28}{2\binom{221}4}
 <0.02415 .                                             \tag{6}
$$
This step changes from uniform windows to uniform marked
incidences. It is essential that both exchanges belong to the
**same** message.

### The price of the other pairs

In each of the two orientations of a product pair allocate
$(l-1)/(2l)$ per incidence. This covers $l-1$. In the 36-set
$H-x$ at the vertex $y$ the price for a given remaining pair of
product $b$ is at most
$$
 5/12+(1/3-2/(1+t(b)))_+/4 .
$$
Use $l\le1+t(b)$ as before. The calculation in §4 now costs less
than 648 per selector summed over exterior pairs, or 443 at BLS.

For any other pair allow the full $l-2$ in each orientation.
The remaining matching satisfies one nontrivial linear equation
on its quadratic locators. Indeed two different pairs determine
a pencil, and the syndrome on the common 35 sites is nonzero
since otherwise all data there would be a single message.
Four pairs force the antipodal case. For three, if one is
antipodal it pays for the excess. Otherwise the nonproduct
double-bucket calculation pays one third per incidence as before.
Thus with $W=648$ or $443$, all pair and pencil costs $C_H$,
defined over all 37-sets regardless of richness, satisfy
$$
 \mathbb E C_H\le37\left(0.02025+
       \frac{3\mu}{\binom{221}2}(110+W+2142.37/3)\right).
$$
We used that each 36-set obtained by one deletion is uniform.
There is no extra factor of two, since the two orientations
correspond precisely to the two different deletions.

On samples with at most three rich deletions we have proved
$3k\le74+C_H+D_H$. Let $m_+$ be the mean of $k$ times the
indicator of at least four rich deletions. Averaging gives
$$
 3(m-m_+)\le74+\mathbb E C_H+0.02415m.
$$
Substitution gives $m_+/m>0.0156$ and at BLS $m_+/m>0.0494$.
This ratio is exactly the probability under the marked sampling
in the theorem.

### One rational cubic through all the checks

Use $V_i$ for binary forms of degree $i$, with an affine chart
in which all grid labels are finite. Write the functional of $H$
on quartics as $h$, with coordinates $h_0,\ldots,h_4$ defined by
the same interpolation sum as in §2. Let $C=(h_{i+j})_{0\le i,j\le2}$.
For a rich deletion $x$ put $s_x(g)=h((X-x)g)$ and take its
quadratic $q_x=q_{s_x}$. It satisfies
$$
              C q_x\in \operatorname{span}(1,x,x^2)^{\mathsf T}. \tag{7}
$$
If $C$ is singular, any nonzero kernel vector $q$ belongs to
the quadratic kernel of every $s_x$. Thus $q_x=q$ projectively.
The three equations $Cq=0$ are precisely the three interpolation
checks on $q w$ for degree at most 33. They give the first
alternative, including possible zeros of $q$ on the grid.

Otherwise (7) identifies the $q_x$ with distinct points of a
smooth conic by applying $C^{-1}$ to the ordinary conic. Define
the two-dimensional space
$$
 \mathcal P=\{F\in V_3:h(F)=h(XF)=0\}.
$$
The rows are independent by invertibility of $C$. There is no
common root over the algebraic closure. Indeed factoring out
a common linear form $L$ would give at least two independent
quadratics killed by both rows $h(L\,\cdot),h(XL\,\cdot)$.
These are independent since multiplication of $1,X$ by $L$
gives two independent rows before applying $C$.
A basis $A,B$ therefore gives a degree-three map $[A:B]$.
Since $(X-x)q_x\in\mathcal P$, its fibre at $x$ consists of $x$
and the two roots of $q_x$, with multiplicity. The choice of
basis only changes the target coordinate.

In particular, the full cubic checks from two rich deletions
determine both deleted labels by (4) since their quadratics
differ. After rescaling the checks to agree on the common
35 sites they determine $h$ uniquely up to scale. The subspaces
$(X-x)V_3$ and $(X-y)V_3$ together span $V_4$, and their
intersection consists of $(X-x)(X-y)V_2$.

### What is left if we forget the checks?

For a quadratic $q$, let $D_q$ be the projective line of cubics
$qV_1$. The unknown projective line of $\mathcal P$ must meet
all four $D_q$. Here is an elementary explanation of the
two-choice bound. Represent a line by the six minors of two
spanning vectors, up to common scale. They satisfy the single
quadratic Plücker equation, which conversely defines lines
by row reduction in any nonzero minor chart. The condition of
meeting a specified line is linear in these six coordinates,
by the four-row determinant.

For $q=(a,b,c)$ its line has coordinates
$(a^2,ab,ac,b^2-ac,bc,c^2)$. This is an invertible change of
the six quadratic monomials. Four distinct points on the smooth
conic give four independent rows of such monomials. To isolate
one point take the product of two lines covering the other
three but missing it, using that no three are collinear.
The four meeting equations are independent since the bilinear
pairing by complementary minors is nonsingular. They leave a
projective line of candidate coordinates, hence at most two
solutions unless the entire line lies on the Plücker quadric.

Suppose the entire line lies on that quadric. The corresponding
lines of cubics all pass through a point $P$ in a plane $\Pi$ and
sweep out the pencil in $\Pi$ through $P$. Indeed take two distinct
lines of the family. The mixed term of the quadratic equation
vanishes, so the two lines meet. Factoring out their common vector
from the two exterior products describes all combinations.

Every $D_q$ would have to pass through $P$ or be contained in
$\Pi$, since it must meet the whole pencil. Two such $D_q$
intersect exactly when their quadratics share a root. This puts
the corresponding deletions in one cubic fibre, and the point
of intersection is that fibre cubic. Under the no-three hypothesis
there must therefore be two pairs from different fibres. But
the two lines contained in $\Pi$ span the plane of cubics divisible
by their common root. The fibre cubic at $P$ comes from a different
fibre and cannot be in that plane. This is impossible.

In fact, under the no-three hypothesis, if *two* deletions share
a fibre the admissible pencil is unique. Their two lines meet
at the fibre cubic $F$, and span a plane of cubics with a common
factor. A transversal cannot be contained in that plane since
its pencil would have a base point. It therefore goes through
$F$. It lies in both planes joining $F$ to the remaining two
lines. Neither of these lines contains $F$, and the two planes
are distinct since otherwise there would be an entire pencil
of transversals. Their intersection determines the answer.

If three deletions share a fibre, their quadratics are the three
pairs of its roots. They determine the fibre cubic, but lines
joining that point to a point of the fourth $D_q$ already give a
one-parameter family of transversals. This is why the hypothesis
in the quadratics-only assertion matters. The argument with
the full checks does not have this ambiguity.

## 8. What the omissions say about the prediction alphabet

Fix a query $b\notin S$. Three independent omitted triples
$E_0,E_1,E_2$ in $J$ of size 36 prescribe an affine pattern of
three predictions from **at most nine labels and the query**.
No knowledge of the other labels or of their received symbols
is necessary.

Write $L_i=L_{E_i}$ and $d_i=f_i(b)$. Find a nonzero relation
$$
            \ell_0 L_0+\ell_1 L_1+\ell_2 L_2=0
$$
with coefficients of degree at most one. This is possible by
six unknowns and five equations. The polynomials $L_i$ have
no common factor. Indeed their span is the kernel of $s_J$,
which is not a point evaluation by §2. Any two intersect in at
most one root by the selector overlap bound. Hence every
$\ell_i$ is nonzero. The coefficients have no common root and
cannot all be constant, by independence. For any two solutions,
their cross product is proportional over the function field to
$(L_0,L_1,L_2)$. Since the latter vector is primitive this
proportionality factor is a polynomial. Degree at most two for
the cross product forces it to vanish. Primitivity and the degree
bound on the coefficients now give uniqueness up to constant scale.

The identity of projective triples is
$$
 [d_1-d_2:d_2-d_0:d_0-d_1]=
 [\ell_0(b)L_0(b):\ell_1(b)L_1(b):\ell_2(b)L_2(b)] .
$$
Indeed $(f_1-f_2)L_1 L_2/L_J$ is a polynomial of degree at most
one. Every factor of $L_J$ cancels, even if $L_1,L_2$ share a
root. The three cyclic expressions give the relation by telescoping.
All $L_i(b)$ are nonzero, and the linear coefficients cannot vanish
simultaneously at $b$. Thus the three predictions cannot all agree.
The test also handles equality of exactly two predictions.

### One affine change for a whole set of omissions

Take any $J$ of size $33+r$ with at least two selectors and
write $s=s_J$ on polynomials of degree at most $r$. Suppose its
omitted locators span dimension $r$. The common kernel description
recovers $s$ up to scale. For a locator $L$ of an omitted set,
the corresponding prediction is
$$
            d_L=c-L_J(b)\,
              s\left(\frac{L(X)-L(b)}{(X-b)L(b)}\right),
 \qquad c=-L_J(b)\sum_{a\in J}\frac{w(a)}{(a-b)L'_J(a)} .
$$
To check this, interpolate the message on the complement
of the omissions, using $L_J/L$ as its vanishing polynomial.
Splitting off $L(b)$ gives the displayed expression. Thus one
translation and one nonzero scale suffice for *all* the
predictions. The same holds for every message with a 33-set
of hits there, even if that selector was never marked.

There is a useful way to glue these descriptions. The selector
conditions on the word are precisely the vanishing of its leading
interpolation coefficient on each selector. As linear functions of
the word on $J$ their rows are $L(a)/L'_J(a)$, of rank $r$ by
injectivity of evaluation. Thus the space of words satisfying the
conditions has dimension 33. It contains the degree-below-32 code
and $w$, which lies outside this code by distinctness of the messages.
Every such word is therefore $\lambda w+g$ on $J$ with $\deg g<32$.

If two such sets meet on data that do not interpolate in degree
below 32, the two expressions must have the same $\lambda$ and $g$.
Their union has the same property, even using only the original
selectors. In particular **two** rich deletions in §7 already
suffice for this conclusion. The common 35 sites have nonzero
syndrome by the independence of the two consecutive rows in §2.
The same argument glues *all* regular edges from §6 with the same
$K$, including different components, since (5) is nonzero.
An arbitrary further label can be added as soon as a selector
containing it has its other 32 labels already present. Its symbol
is then forced by interpolation.

This gives a way to continue a local reconstruction. It does not
bound the number of distinct values in the resulting affine
pattern. To exclude an overflow this way, it would suffice to
force more than $2^{22}$ distinct values on just one union.
In particular, the count of regular edges alone cannot finish
the argument.

### Verification

The [first Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListTripleExchange.lean)
checks the shadow and counting inequalities of §1 and the algebra
of (1). The [second](../../../ArkLib/Research/ProximityGap/Frontier/ListWindowGraph.lean)
addresses propagation, the two consecutive rows, the cost inequalities
and the final real inequalities for regular edges and rich deletions.
The [exact replay](../../../scripts/probes/probe_list_triple_exchange.py)
checks the numerical comparisons, including the double-bucket
calculation. It uses earlier bounds cited in the text. The transfer,
the reconstruction from cubic fibres, the prediction formula and the
combinatorial arguments assembling the estimates are written proofs.
There is no formal proof of the full list bound here.
