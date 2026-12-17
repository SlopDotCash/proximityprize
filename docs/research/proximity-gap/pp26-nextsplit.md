# Component rank budgets exclude the dimension split (72,61)

Set
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A=524287869,\quad g=A-D=12583044,
\]
and
\[
 B=154095187621958656428822154526901524485
   =\lfloor p_{\rm BLS}/2^{128}\rfloor.
\]

**Theorem (written mathematics).** Over every field of characteristic zero
or greater than \(n\), on every injective grid of length \(n\), consider
any finite list of distinct messages of degree at most \(D\) agreeing with
one received word at least \(A\) times. For every choice of exactly \(A\)
marked hits per message, let \(r,s\) be the affine dimensions of the
messages and their monic complementary locators. At every positive finite
interleaving width,
\[
                 M>B\quad\Longrightarrow\quad(r,s)\ne(72,61).       \tag{1}
\]
For messages of every such width with this dimension pair the proof gives
\[
 M\le C:=153772632259622133262371247405172545219<B.                  \tag{2}
\]
The margin is \(322555362336523166450907121728979266\).
This excludes one further sector. It does not exclude combined dimension
133, determine an unrestricted threshold, or solve the prize.

The [degree-resolved bound](pp26-sandwich.md) leaves
\(61\le r\le72\) at combined dimension 133. The earlier
[curvature argument](pp26-curvature.md) excludes \((61,72)\), but its
justified five-root floors at \((72,61)\) give
\(164361978691936116576901131934167976950>B\).
A sixth root on the locator side was a sufficient, unproved input.
Here the actual label structure excludes locator series degree 65.
This supplies that sixth root in the surviving case. The two new ingredients
are a componentwise weighted-forest estimate and a count that retains the
rank of locators restricted to the outside fibres.

## 1. Parameters and the remaining degree

Translate by one message and use the notation of [secant-rank.md](secant-rank.md):
\(U=\langle f_i\rangle\), \(V=\langle L_i\rangle\),
\(\dim U=72\), \(\dim V=m=62\). Work over an algebraic closure,
freely adjoining independent generic parameters. Let \(d_U,d_V\) be the
degrees of their base-point-free birational series in their own rational
parameters. Their heights obey \(d_Uh_U\le D\), \(d_Vh_V\le e\).

Plane separation gives the following absolute population ceilings:
\[
\begin{array}{c|c}
 d_U\le74 & \binom{138}{61}/62\le151410062016904477266512350206529623840\\
 d_V\le64 & \binom{137}{72}/73\le135968739499340663635955500295788459350.
\end{array}                                                       \tag{3}
\]
Both are below \(C\). The height bounds needed for separation are
\(h_U\le D/71<g\), \(h_V\le e/61<g\).
We next prove (2) when \(d=d_V=65\).

Write the locator series homogeneously as
\[
 V=G_0\mathcal H(a,b),\qquad t=a/b,\quad h=\deg t,\qquad
 \dim\mathcal H=62,\quad\deg\mathcal H=65.
\]
Thus \(\mathcal H\) has codimension \(c=4\) among binary forms of
degree \(d\), and \(\deg G_0=e-hd\). Since every locator is squarefree
and split on the grid, its roots outside \(G_0\) are exactly \(d\)
entire fibres, each containing \(h\) distinct grid sites. Denote this
\(d\)-set of parameter values by \(S_i\). All such fibres are disjoint
from the roots of \(G_0\). In particular
\[
                         h\le e/65<g.                            \tag{4}
\]
Two different labels cannot share a \((d-1)\)-subset of their fibre
sets: their messages would agree at least \(A-h>D\) times.
This remains true for modified fibre sets containing all actual errors;
unmarked agreements may be dropped, and dummy positions may be added.

## 2. Quadratic restrictions and their component losses

Fix a label \(i\). On its marked hit set \(T_i\), group the evaluation
vectors of \(U\) by their value of \(t\), ignoring zero groups. The family
has rank \(r=72\), even after deletion of one group, since \(A-h>D\).
Every active group belongs to a complete grid fibre: some actual message
variation is nonzero there, so some complementary locator contains it.

Let \(d_{ab}\) be the rank drop after deleting groups \(a,b\). Equivalently
it is the dimension of the subspace of \(U|_{T_i}\) supported on their
union. There is no nonzero vector supported on one group. Assign pair
\(a,b\) the edge weight \(d_{ab}\) when this is positive, and put
\[
                         H_i=\sum_{a<b}\binom{d_{ab}+1}{2}.
\]
For a forest, its edge-supported subspaces form a direct sum: at a leaf,
only its incident edge can contribute, and a vector on that edge vanishing
at the leaf would be supported on one group. Delete leaves successively.

For each connected component \(K\), let \(w_K\) be the maximum weight of
one spanning tree. Then
\[
 \sum_Kw_K\le r,\qquad |K|\le w_K+1,\qquad
 \dim\{u\in U:\operatorname{supp}(u|_{T_i})\subset K\}\ge w_K.     \tag{5}
\]
The last statement uses the direct sum on a maximum-weight tree, not just
the number of its edges.

**Component inequality.** The loss belonging to component \(K\) is at most
\(\binom{w_K+1}{2}\). To prove it, for each positive integer \(\ell\) let
\(q_\ell\) be the maximum forest size among edges of weight at least
\(\ell\), within \(K\). Kruskal's algorithm gives
\(q_1\ge q_2\ge\cdots\) and \(\sum q_\ell=w_K\). There are at most
\(T(q_\ell)\) such edges, where \(T(u)=u(u+1)/2\). Finally
\[
 \sum_\ell\ell T(q_\ell)\le T\left(\sum_\ell q_\ell\right).       \tag{6}
\]
For a direct proof, remove the first part \(q\) of the partition.
The weighted sum is \(T(q)\) plus the tail's weighted sum plus its
unweighted triangular sum. Every tail part \(a\le q\) has
\(T(a)\le qa\). Induction and \(T(q+v)=T(q)+T(v)+qv\) prove (6).
This inequality is kernel-checked in `PrizeNextSplit.weightedTri_le`.

If every component has \(w_K\le69\), convexity and (5) give
\[
 H_i\le T(69)+T(3)=2421,\qquad \binom{74}{2}-H_i\ge280.           \tag{7}
\]
Here the component budgets, rather than only the global level counts,
are essential.

For completeness, the product-of-bases lemma used to turn (7) into a label
count is as follows. Give each group a linear form in three variables, with
any three distinct forms independent. For a rank-\(r\) vector family whose
single-group deletions preserve rank, the span of products indexed by bases
has dimension at least
\[
                           \binom{r+2}{2}-H_i.                   \tag{8}
\]
Induct by contracting a generic vector in a nonzero group \(a\).
Single deletion ranks stay full; positive pair drops incident to \(a\)
decrease by one, and other pair drops stay the same. Modulo the form for
\(a\), bases avoiding \(a\) supply at least
\(r+1-\sum_{b\ne a}d_{ab}\) dimensions. This is the binary version of the
same induction: for pairwise independent binary forms the lower bound is
rank plus one minus the sum of single-deletion drops. The contracted
products times the form for \(a\) supply the other dimensions. Their
intersection with the quotient contribution is zero, proving (8).

Apply (8) to \(P_i=L_i\langle a^2,ab,b^2\rangle\). A product indexed by
an evaluation basis on \(T_i\) vanishes on every other \(P_j\): some basis
site detects \(f_j-f_i\), forcing \(L_j\) to vanish there. On \(P_i\),
the group forms are quadratic evaluation forms, so any three are independent.
The ambient space has dimension at most \(d+3=68\). Thus, if (7) holds
for every target,
\[
                  280M\le\binom{r+d+2}{r}=\binom{139}{72},         \tag{9}
\]
which gives exactly (2).

Otherwise one component at one target has weight 70, 71 or 72. By (5),
a subspace of that dimension is supported on at most 71, 72 or 73 fibres
of \(T_i\), respectively. The remaining sections count these exceptions.

## 3. A count allowing arbitrary extra unmarked hits

The following count is useful independently. Suppose fixed forced fibres
have already been removed from every locator in a class. The residual
polynomials have degree \(j\), lie in a space of codimension at least \(c\)
among binary degree-\(j\) forms, and all remaining actual errors are in a
base of \(N\) fibres. Define \(P(N,0)=1\),
\(P(N,j)=\binom N{j-1}/j\) for \(j>0\), and
\[
 C_c(N,j)=\min\left\{P(N,j),\quad
 \frac{\displaystyle\sum_{k=c-1}^{c}\binom ck\binom{N-c}{j-1-k}}{j}
 +\frac{\binom N{j-1}}{1+(j-1)(N-j+1)}\right\}.                  \tag{10}
\]
For \(c=0\), start the sum at zero. Put \(C_c(N,0)=1\) if \(c=0\),
and put the bound equal to zero when the polynomial space has dimension
zero or \(j<0\). Binomials with inadmissible indices are zero.

The class size is at most (10). For locators wholly in the base, count
potential \((j-1)\)-faces. After \(u\) distinct evaluation conditions with
\(b\) dependent ones, the residual space has dimension at most
\(j+1-c-u+b\) and degree \(j-u\), hence at most \(c-b\) common roots
if it is nonzero. Start with a containing space of dimension exactly
\(j+1-c\) if necessary. Sequential sampling without replacement is
therefore dominated by sampling from \(N\) positions with \(c\) marked
ones. Survival through \(j-1\) draws needs at least \(c-1\) dependencies.
This gives the numerator in (10). Divide by \(j\), since different labels
have disjoint collections of faces.

For a locator with a root outside the base, drop all such roots; they are
unmarked hits. Pad to one \((j-1)\)-set in the base and take all its
\(j\)-element extensions. Their distinct faces number
\(1+(j-1)(N-j+1)\). These face collections are disjoint across labels by
(4), giving the second summand. Finally, padding each label just once to
a \(j\)-set gives \(P(N,j)\) for the whole class, justifying the minimum.
No assumption that marked misses are actual errors is made.

## 4. Full support and one outside direction

Include \(S_i\) and the supporting component in the base, padding when
needed with distinct unused parameters representing no grid sites.
If its weight is 72, use \(N=d+73=138\). All actual errors lie in that
base or at roots of \(G_0\), so (10) gives
\[
                    M\le C_4(138,65).
\]
If its weight is 71, use \(N=d+72=137\). Message restrictions outside
the base have rank at most one. Inside labels contribute at most
\(C_4(137,65)\). All other labels have exactly the same nonempty actual
error support outside, forcing the same \(t_0\ge1\) fibres into their
locators. Evaluation at one such parameter is nonzero on the original
base-point-free locator space. Dividing their common factors therefore
leaves degree \(65-t_0\) and codimension at least \(\max(0,5-t_0)\).
Thus
\[
 M\le C_4(137,65)+\max_{1\le t_0\le65}
                   C_{\max(0,5-t_0)}(137,65-t_0).                \tag{11}
\]
Both bounds are below \(C\), as recorded below.

## 5. Two outside directions and the actual locator restriction

For weight 70 use \(N=d+71=136\). If the outside restriction of \(U\)
has rank zero or one, pad to a preceding case. Assume its rank is two.
Choose two actual message differences whose restrictions span it. Each
has actual errors in at most \(d\) outside fibres. Their union contains
all active outside fibres, so their number \(v\) is at most \(2d=130\).

On an outside fibre the restriction of this two-dimensional message space
has rank one or two. A rank-two fibre contains an error for every nonzero
outside message direction. A rank-one fibre can be error-free only for its
one kernel direction. Group rank-one fibres sharing that kernel into
blocks. These blocks are disjoint, of sizes \(a\); all other outside
fibres are always forced into a locator. Consequently a nonzero outside
message direction either forces all \(v\) fibres, or forces the complement
of one block. Every block has \(1\le a\le v-1\); a block containing all
active fibres would make the outside message rank one.

Now retain the **actual locator evaluation space** on those \(v\) distinct
parameter values. Let its dimension be \(z\), with kernel dimension
\(k=m-z\). Degree bounds give
\[
 \max(1,\min(v,d+1)-4)\le z\le\min(v,m).                         \tag{12}
\]
For a block, let \(b\) be the dimension of the locator restriction
subspace supported in that block. Distinct blocks have disjoint support,
so
\[
                            \sum a\le v,\qquad \sum b\le z.      \tag{13}
\]
Blocks with \(b=0\) supply no nonzero locator restrictions. All labels with
zero locator restriction on the outside fibres are counted once, separately.

For \(b>0\), forms vanishing on the complement of the block have dimension
\(k+b\). After dividing out those \(v-a\) forced roots, their degree and
codimension are
\[
 j=d-v+a,\qquad c'=j+1-k-b.
\]
The admissible integers obey
\[
 \max(1,v-d)\le a<v,\qquad
 \max(1,z-v+a)\le b\le\min(a,z,j+1-k).                           \tag{14}
\]
In particular \(0\le c'\le4\). Count that class by
\(F_{v,z}(a,b)=C_{c'}(136,j)\). By (13), the sum over all nonzero
block classes is bounded by either resource estimate
\[
 \min\left\{v\max_{(a,b)}\frac{F_{v,z}(a,b)}a,
             z\max_{(a,b)}\frac{F_{v,z}(a,b)}b\right\}.           \tag{15}
\]
An empty option set contributes zero. Zero outside locator restrictions
contribute \(C_{4+z-v}(136,65-v)\) when \(v\le65\), and zero otherwise.
Inside messages contribute \(C_4(136,65)\). These three contributions
bound the entire list; any overlap only weakens the upper bound.

The verifier checks all 374 pairs \((v,z)\) in (12), and all 48,761 block
options in (14), with rational arithmetic. The maximum occurs at
\((v,z)=(6,3)\), and is
\[
 \frac{56356863346430696444524664371713500227890}{419}
 <134503253810097127552564831436070406272<C.                      \tag{16}
\]
This is a finite upper-bound optimization, not a claim that its maximizer
is realized by a list. Counting the blocks independently without (13)
would fail: even the relaxed five-singleton pattern gives an upper bound
above \(B\). The restriction rank is the necessary extra label information.

The exact integer floors for all degree-65 alternatives are:

| Alternative | Population ceiling |
|---|---:|
| Every component weight at most 69 | 153772632259622133262371247405172545219 |
| Component weight 72 | 68671371130734107159951737742647372299 |
| Component weight 71 | 105514286542783046817392645841934121708 |
| Component weight 70 | 134503253810097127552564831436070406271 |

This proves the previously missing degree-65 exclusion.

## 6. Finish with the sixth locator root

If \(M>C\), (3) and the preceding argument force
\(d_U\ge75\), \(d_V\ge66\). The generic-root lemma therefore gives
\[
 R(2,j)\ge j+\min(j,5),\qquad R(i,2)\ge i+\min(i,6).             \tag{17}
\]
The growth-two pencil argument and rank-one descent of
[pp26-curvature.md, Sections 2–3](pp26-curvature.md) apply here too.
Explicitly, a pencil with \(\dim(V+tV)\le m+2\) has
\(\deg t\le e/30<2g\). There are at most \(\lfloor A/g\rfloor=43\)
exceptional single-fibre overlaps, and separation gives
\(30M\le\binom{135}{72}\), below \(C\). Thus no such pencil exists,
and the descent gives \(R(3,3)=9\).

Concavity forces \(R(4,3),R(3,4)\ge11\). For the second inequality,
if \(R(3,4)\le10\), row concavity gives \(R(3,j)\le j+6\).
For large \(j\), (17) makes the increment from row two to three at most
one, hence \(R(r,j)\le r+j+3\). Positive growth from
\(R(r,2)\ge r+6\) contradicts this. The first inequality follows
similarly, or directly from the six-root column as in the earlier proof.
A simultaneous lower profile is therefore the two axes, (17), rank nine
at \((3,3)\), and \(R(i,j)\ge i+j+4\) elsewhere in the interior.

Use the degree-preserving diagonal contraction, with
\(w_1(i,j)=ij-R(i,j)\) and pencil edge
\(w_a(2,j)\le(j-a-4)_+\). The exact count is
\[
            M\le136669840179188247373695935848401122250<C.        \tag{18}
\]
The probe compares the full degree recurrence, its summed recurrence,
and the first-exit path formula. The latter is also kernel-evaluated.
This contradicts \(M>C\), proving (2).

For finite interleavings, packing coordinates with powers of a transcendental
preserves distinctness, hits, and locator dimension, and can only lower
message dimension. If the original pair is \((72,61)\) and
the dimension decreases, the [sum-at-most-132 bound](pp26-sandwich.md)
gives \(M\le140457559935390841199589537827082032850<C\).
Otherwise the scalar proof applies. This establishes (1) and (2) for every marking
and every positive finite width.

## Verification and remaining gap

Run:

```sh
python3 -B scripts/probes/probe_pp26_nextsplit.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeNextSplit.lean
```

The standalone exact probe checks 9,295 small partitions, the component
budget optimization, every outside-rank option, and all contraction cells
through \((72,62)\). Twelve polynomial-space tests check the partial-face
bound, including four parameter values with proportional evaluations.
It also checks 252 actual shared-label identities over primes 11 and 13,
allowing extra unmarked agreements. These small-field examples are regression
tests only. The universal proof uses the stated large-characteristic generic
root theorem; it does not extrapolate from finite samples.

**Kernel-checked:** the general partition inequality (6), the binomial
identities and budget comparisons, and the high-degree path sum.
All printed axiom sets are contained in `propext`, `Classical.choice`,
`Quot.sound`; there are no admissions. The Lean compression comparison
checks the rational number (16) against \(C\), not its enumeration.
**Written mathematics:** the polynomial application, quadratic basis-product
lemma, fibre compression and rank-one descent input.
**Exact computational certificate:** the finite bounds (10)–(16) and the
contraction evaluations. No conjecture is used as a theorem input.

The split \((62,71)\) remains open. The same degree-\(s+4\) attempt there
still allows a rank-one outside case with the relaxed upper bound
\(210814159150095731930392805285998869144>B\). This failed comparison
is not an actual counterexample. The central sectors, larger combined
dimensions, and the unrestricted half-rate first failure also remain open.
