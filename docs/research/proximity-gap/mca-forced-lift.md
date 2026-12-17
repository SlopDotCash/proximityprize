# When agreement sets force a global pair after lifting

Take the BLS12-381 scalar prime $p$, $n=2^{30}$, $k=N=n/2$.
Identify smooth cosets by matching primitive generators, with arbitrary
dilations. Throughout this note
$$
342360225\le e\le520091245,\qquad t=n-e=k+g .
$$
This includes the full unresolved [half-rate MCA interval](full-prize-review.md).
Use distinct projective labels $[a:b]$ for folds $aU+bW$. On a mark
of size $t$ the fold must agree with a polynomial of degree below $k$.
An **exact** mark is its full hit set. An MCA witness additionally
requires that the two received words do not both have such polynomial
representatives on the mark.

* **Four** is the smallest number of exact MCA marks over BLS for which
  even allowing new labels, received words, polynomials and extra hits
  cannot preserve the MCA marks over $\mathbb C$.
* If the target may even fit the marks jointly, ask for the stronger
  conclusion that **every** simultaneous fit forces both received rows
  to be global codewords. The smallest possible number of exact BLS MCA
  marks forcing this is
  $$h=\left\lceil 2N/g\right\rceil.$$
  It runs from 6 to 64 in this interval. The result allows any choice
  of distinct labels after lifting. The second minimum concerns forcing
  a global pair, a stronger property than failure to preserve badness.
* A [different construction](mca-characteristic.md) forces a global
  pair using $B+1$ marked subsets at **520,091,245 errors**, the
  written BLS ceiling, with $B=\lfloor p/2^{128}\rfloor$. It uses
  the two-pole count and excludes every other characteristic.

All constructions use fewer than $p+1$ labels, so a change of basis
makes every label finite. Repeat a scalar pair in every column for the
positive-width assertions. For global forcing apply the proof one
coordinate at a time with the same labels. The characteristic-zero
arguments apply with every primitive root. No claim concerns arbitrary
permutations of the sites.

## 1. What would an arithmetic argument need?

The [abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
uses information across places. A direct way to try to reach such an
arithmetic setting would be to lift just the pattern of agreement,
forgetting the field elements entirely. The difficulty is visible in
a minor with two columns. A congruence at one split prime can force
rank one while the same minor has rank two in characteristic zero.

The first trick is to put that minor in the difference of two polynomial
pairs, with almost all the degree already spent on their common roots.
The second is to count exactly how many site constraints are lost in
this construction. We can allocate every remaining constraint in pairs
and put all the rounding loss on one triple of labels. This meets the
dimension lower bound even with exact hits over BLS. The comparison
with [projected supports](mca-projected-supports.md) is that the labels
in a lift can move freely. The obstruction acts on the supports alone.
It does not rule out transferring a different family witnessing the
same threshold, or a theorem specific to minimal budget violations.

## 2. Why three always lift

Let $E_i$ be the complements, $V$ the quotient by the scalar code and
$W_i$ the span in $V$ of the coordinate images from $E_i$. Every sum
of these spans has dimension the smaller of $N$ and the size of the
union, by the MDS property. With three distinct projective labels,
rescale so the supported errors $u_i$ satisfy
$$\pi u_1+\pi u_2+\pi u_3=0\quad\text{in }V.$$
Indeed a dependence of the three labels has all coefficients nonzero.
Conversely take $u_1,u_2$ as the words and their negative sum as
the third fold. The relation gives a correction for that fold.

Nonjointness at $i$ requires $\pi u_j$ outside $W_i$ for $j\ne i$.
The possible images of $\pi u_j$ modulo $W_i$ in the solution space
are exactly
$$((W_i+W_j)/W_i)\cap((W_i+W_\ell)/W_i),$$
where $\ell$ is the third index. Representatives of an element of
the intersection differ by an element of $W_i$. The dimension follows
by inclusion-exclusion using just the sum dimensions above. Hence
whether this avoidance excludes a proper subspace is field independent.

Exactness requires each designated error coordinate nonzero. A repeated
site in two complements can carry opposite nonzero errors. A site unique
to one complement can carry a nonzero error exactly when the union has
more than $N$ sites, by independence of any $N$ columns. Thus all needed
avoidances remain proper over $\mathbb C$, where finitely many proper
linear subspaces cannot cover the solution space. For two labels the
errors are free and each span must have a vector outside the other.
For one label the free direction must be outside the span. For an
interleaved source, every required nonvanishing has a witness in some
coordinate, which again suffices for simultaneous scalar avoidance.

## 3. A two-column determinant

Write $c=\zeta=7^{(p-1)/n}$. The verifier checks $\zeta^{n/2}=-1$.
For a set $P$ let $L_P$ be its monic locator. Use this pool of sites
$$c\zeta^j,\qquad j=256i+s,\quad 0\le i<61679,\quad
s\in\{254,1,2,251\}.$$
Neither $c$ nor $-c$ is in the pool. There are
$\binom{246716}{17}>p$ subsets of size 17. Compare $L_P(c)/L_P(-c)$
and cancel the common part of a collision. This gives disjoint $P,Q$
of the same size $2\le d\le17$, since a fractional linear map separates
singletons. In BLS
$$\Delta=L_P(c)L_Q(-c)-L_P(-c)L_Q(c)=0.$$
After lifting, equality would equate the two products of
$(1-Z^j)/(1+Z^j)$ at a primitive complex $n$th root. In the cleared
difference the smallest exponent occurring in either set has coefficient
$\pm2$. Its degree is at most $34(256\cdot61679-1)=536853982<n/2$.
The minimal polynomial $Z^{n/2}+1$ is irreducible by Eisenstein after
translation by one. Hence $\Delta\ne0$ after lifting by matching exponents. The pigeonhole argument proves existence without computing $P,Q$.

Here and below $A,C$ are two patches of size at least $k$ with
$O=A\cap C$ of size $k-d-1$, $P,Q\subset C\setminus A$ and
$c,-c\in A\setminus C$. Suppose two distinct folds fit on each
whole patch. This forces polynomial pairs on both. Their difference is
$L_O(D_0,D_1)$ with degrees at most $d$. In the basis of the first
two labels fitting $A$, require also hits on $P$ and $Q$ respectively.
The two residuals are then $\alpha L_P,\beta L_Q$. A third label,
fitting $C$ and also $c,-c$, has two nonzero coordinates in this basis.
The resulting two equations have determinant a nonzero multiple of
$\Delta$. Over $\mathbb C$ both residuals vanish. The same conclusion
holds if the patches are known separately and each of these three tests
uses only $k$ or more points of its patch.

Over BLS put the zero pair on $A$ and
$$F=L_O V,\qquad V=(L_P,L_Q)$$
on $C$. Use the two coordinate labels and the annihilator $\lambda_3$
of $V(c)$. For the four-mark result take $|A|=t-d,\ |C|=t-2$.
Choose $x$ in $A\setminus C$ with projective value $[V(x)]$ different
from those at $P,Q,c$. Use the annihilator of $V(x)$ as fourth label.
Put any other preimages of $[V(c)]$ and $[V(x)]$ in $O$ first.
Each value has at most $d$ preimages by coprimality. The union size
$k+2g-1$ leaves ample room for a site $v$ outside it. The marks are
$$A\cup P,\quad A\cup Q,\quad C\cup\{c,-c\},\quad C\cup\{x,v\}.$$
At $v$ impose only the fourth agreement and avoid the other three
lines. Elsewhere outside the union avoid all four. This gives exact
hits, and the pair differs from the unique patch representatives on
the cross sites. In any lift the preceding determinant forces the first
mark joint. This finishes the four-mark result.

## 4. The minimum for forcing a global pair

### The lower bound

Fix distinct labels in characteristic zero. In the space of pairs
modulo global codeword pairs, of dimension $2N$, a single mark costs
at most $t-k=g$ linear conditions. Indeed restriction of the code
to that mark has dimension $k$. So fewer than $h$ marks leave a
nonglobal pair. This lower bound even holds for fixed target labels.
The common size $t$ is essential for the stated minimum. With sizes
$t_i\ge k$, the necessary condition becomes $\sum_i(t_i-k)\ge2N$.

### Centres on the two patches

Take $u=0$ when $h=6$ and $u=100$ otherwise. Use $|A|=k+u$, $|C|=k+u+d$ in §3 and use the same BLS
pair there. The number of outside sites and the excess are
$$U=N-2d-1-2u,\qquad R=hg-2N,\qquad 0\le R<g.$$
Call a polynomial pair a centre. A label with centre $G$ at a site
prescribes one line of possible received values, the line through
$G(x)$ with that label as normal. We use the following centres.

* Give labels 1 and 2 centre zero. On the union they hit $A\cup P$
  and $A\cup Q$. Give labels 3 and 4 centre $F$. Label 3 is
  $\lambda_3$ from §3 and hits $C\cup\{c,-c\}$. Label 4 is generic
  and hits $C$.
* When $h=6$ give label 5 centre zero, hitting $A$. The designated
  triple is the zero group $1,2,5$.
* When $h\ge7$ give labels $5,6,7$ one new centre, the designated
  triple. In both cases give every remaining label its own new centre.
  Apart from the first three, all labels are generic and distinct.

Here are the new centres. Choose $y\in C\setminus A$ with both
coordinates of $V(y)$ and $\lambda_3 V(y)$ nonzero. In $C\setminus A$
avoid the other preimages of $[V(y)]$. In $A\setminus C$ choose a
common set of $d-1$ sites and a different last site per new centre,
with some point of each $S$ away from the preimages of $[V(c)]$.
When $h=6$ the single $S$ uses $c$ and the other $d-1$ points outside
$\{c,-c\}$. Otherwise all $S$ can avoid both. There is room since
$|A\setminus C|=u+d+1$ and $h\le64$. For the resulting $d$-set $S$ use
$$G_S=L_O\,V(y)\, L_S/L_S(y).$$
It agrees with the received pair on precisely $O\cup S\cup\{y\}$
within the union, of size $k$. Outside, the different $G_S$ are
distinct. Indeed the difference of the two normalized locators has
the $d-1$ common roots and $y$ as its only roots. Each $G_S$ is
nonzero there and distinct from $F$ after putting all other preimages
of $[V(y)]$ into $O$.

More explicitly, choose the two patch differences first, keeping the
other preimages of $[V(c)]$ and $[V(y)]$ out of both differences.
In $O$ include all such other preimages and every available root of
$$\lambda_3\big(V(X)-V(y)L_S(X)/L_S(y)\big)$$
outside the two differences for each $S$. These polynomials are
nonzero by evaluation at the chosen point of $S$. This costs at most $(h+2)d$ sites.
Fill $O$ arbitrarily to size $k-d-1$. All outside sites now have
the following separation property. Each of the first three lines
contains no centre except its own, and the three lines are not
concurrent. For lines 1 and 2 this uses the nonzero coordinates,
and for line 3 it uses the root exclusions.

Choose the generic labels successively. On the union avoid extra hits
wherever the received pair differs from the centre. At each outside
site avoid every other centre and every intersection of two previous
lines unless the intersection is the prescribed centre. Each avoidance
rules out at most one projective direction, and the total per label
is below $h+n(1+h+h^2)<p$. Also avoid previously used labels.
Inductively the only possible concurrent triples outside are the
three labels of the designated group, through their common centre.
In particular any two labels from different groups give a unique
point hitting just those two, different from both centres.

### Filling the outside sites

The numbers of remaining hits needed for labels $1,2,3,4$ respectively
are
$$g-u-d,\quad g-u-d,\quad g-u-d-2,\quad g-u-d.$$
Here label 4 and the first two have the same demand because the two
patch sizes differ by $d$. Label 5 needs $g-u$ when $h=6$.
Every new-centre label needs $g$. The sum is $2U+R$.

At $R$ sites use the centre of the designated triple. Subtract $R$
from each of its demands. All individual remaining demands are
positive, including for $h=6$ since $g-R=2N-5g>u+d$ there. Put
$M=U-R$. The demands now sum to $2M$. Each group has demand at most
$M$, as follows.

* For six labels the zero group needs $3g-3u-2d-3R$, leaving slack
  $N-3g+2R+u-1=3R/2+u-1$. Here $R\ge2$ since $3\nmid N$.
* For seven or more labels the zero group needs $2g-2u-2d$, leaving
  slack $N-2g-R-1$. The new triple needs $3(g-R)$, leaving slack
  $N-3g+2R-2d-1-2u$.
* In all cases the $F$ group needs $2g-2u-2d-2$ and the other groups
  need $g$ each.

For six labels $N-2g-R=3N-8g>0$ by the endpoint on $g$. For seven
labels $N-2g-R=3(N-3g)\ge3$. For eight or more use $R<g$ and
$g<2N/7$. For the new triple use $N-3g+2R=(2h-3)g-3N\ge N/7$
when $h\ge7$. These bounds also give $g\le M$.

List the remaining slots consecutively by group and within each group
by label. Pair slot $i$ with slot $i+M$ for $0\le i<M$. The two labels
belong to different groups. At the corresponding site use their line
intersection. This supplies exactly the requested hits. Every label
has a double site where the pair differs from its centre, and at least
$k$ sites in the union where its polynomial pair is uniquely fixed.
For labels 1 through 4 these are their patch sites, for label 5 at
$h=6$ they are $A$, and for a new centre they are $O\cup S\cup\{y\}$.
Thus all marks are exact and nonjoint.

Over characteristic zero the first three tests and the two fits on
each patch force a single polynomial pair on the union by §3. Every
label has at least $k$ hits there, fixing its fold of that pair on the
entire grid. Every outside site has at least two distinct labels.
They force the received pair there as well. This proves global forcing
with $h$ marks and finishes the sharp count.

## 5. Checks

The [verifier](../../../scripts/probes/probe_mca_forced_lift.py)
checks 1,888 endpoints, two for each possible $h,d$. Between the
endpoints all demand inequalities are affine in $g$. For nine examples
at length 128 it constructs every mark, tests every hit and miss and
checks nonjointness directly by barycentric parity equations. Using
the first $k$ entries to remove the two polynomial freedoms, the same
equations have rank 127 over $\mathbb F_{12289}$ and 128 with fresh
labels over $\mathbb F_{65537}$. These examples test the mechanism.
The proof for every choice of labels uses the patch argument.

```sh
python3 -B scripts/probes/probe_mca_forced_lift.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaForcedLift.lean
```

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaForcedLift.lean)
checks the two-column implication, the dimension inequality for an
injective linear map and the pairing of slots. The passage from marks
to those data and the exact construction are written proofs.
