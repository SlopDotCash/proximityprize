# Sampled folds with many inputs, and an exact-support affine check

At the BLS scalar prime, one sample followed by two fresh samples
certifies at least **136 bits** for one fold of any positive number
of scalar words or interleaved arrays at the
[pinned list radii](pinned-list-floors.md). The final coefficients are
independent uniform scalars, with an optional fixed first coefficient
one. Every successful explanation has to preserve the chosen folded
codeword, all individual replies and every site in the witness set.

A separate experiment with two inputs uses a position-dependent
combiner and delays a mixing scalar until after the replies. It
certifies at least **132 bits** even with lists larger than the prize
budget. The extra samples are essential to this analysis. Neither
experiment changes the ordinary MCA or list thresholds.

[Lean checks the conversion from sampled lines to arbitrary input counts
and widths](../../../ArkLib/Research/ProximityGap/Frontier/DeepBatchDirection.lean).
The sampling arguments below are written proofs. The
[exact probe](../../../scripts/probes/probe_deep_batch_directions.py)
checks their numerical consequences, including the enlarged interpolation
profiles. No deployed protocol or full knowledge-soundness proof is assumed.

## What has to survive a projection

Fix $n=2^{30}$, an injective grid, scalar code $C=\mathrm{RS}_k$ and
a radius of $e$ errors. All words are fixed before sampling. Each sample
is an independent linear evaluation of the message and elicits a reply
for each input and each row. Fix any deterministic strategy for these
replies, including dependence on preceding batches. Randomized strategies
follow by conditioning on their private randomness.

For a sample tuple $\omega$ and a support $S$ of at least $n-e$ sites,
form the subspace
$$
 K_{\omega,S}=\{(u,b):\exists f\in C,\
      f|_S=u|_S,\quad \Phi_\omega f=b\}.
$$
The ambient vector contains a whole word and its individual reply
vector. Here $\Phi_\omega$ collects the evaluations in both batches.
Membership is linear, including when a reply is false. Write $Z$ for
the array of constant input data and $U_i$ for the other input arrays.
For a uniformly sampled vector $x$, the fold is $Z+\sum_i x_iU_i$.
Use $Z=0$ if all coefficients are random.

A bad outcome has some $S$ where every row of the fold is in
$K_{\omega,S}$ and some input row is outside. If only a row of $Z$
failed, subtracting the other inputs would put it back in the subspace.
Conversely, if all input rows belong, their explaining codewords combine
to the selected folded codewords by uniqueness on $S$, since $|S|\ge k$.
This covers the full agreement set of every consistent candidate.
It does not require one explanation to work for different candidates.

**Two projections.** Independently choose uniform row coefficients $r$
and a uniform direction $d$ in the input coefficient space. Let
$U(r,d)=\sum_i d_i(r\cdot U_i)$. For each fixed bad outcome, choose
one bad support and one failing row and input. A separating linear
functional vanishing on $K_{\omega,S}$ shows that the projection of
this input still fails with probability at least $1-1/q$ over $r$.
For every such $r$, the same reasoning over $d$ gives
$U(r,d)\notin K_{\omega,S}$ with probability at least $1-1/q$.
The projected fold remains in the subspace. This argument lets the
support depend on the entire outcome. It never counts the supports.

For each fixed $d$, uniform $x$ has the distribution of $y+ad$ with
$y$ uniform and $a$ an independent uniform scalar. Thus, conditional
on the sample tuple, the full bad probability over $x$ is bounded by
$H=(q/(q-1))^2$ times the average over $r,d,y$ of the bad scalar
probability on
$$
 (r\cdot Z+U(r,y)) + a U(r,d).
$$
In the Lean theorem <code>sampled_space</code>, <code>T</code> indexes
uniform sample tuples, <code>R</code> and <code>D</code> are the row and
input coefficient spaces, and <code>J</code> indexes admissible supports.
Taking a singleton <code>T</code> gives the conditional statement.
The theorem takes a line bound as a hypothesis. It does not assume the
same support for different transcripts.

The scalar estimate can be applied for each fixed $r,d,y$ because
projecting the original replies respects their time order. This step
would fail if the first replies could depend on later samples.
The earlier [lossless lift](operational-lossless-lift.md) requires a
uniform line bound for one fixed family of kernels. An average over
transcripts does not supply that hypothesis.

## One-fold probability and conditional bounds

Use univariate evaluations with $x_0=(k-1)/q$ or multilinear evaluations
with $x_0=(\log_2 k)/q$ as in the [two-word calculation](deep-list-budget.md).
For $a$ first samples and $b>0$ fresh second samples, the overall bound is
$$
 H\left(\frac{e+1}{q}+
 \min\{L,1+L\sqrt{x_0^a}\}\,x_0^{b/3}\right).
$$
Here $a$ denotes the first batch size, independently of the scalar used
in the preceding change of variables. The proof also covers the
stronger subspace event with replies. For two distinct scalar labels on
a line of selected codewords $F+zG$, consistency forces $F,G$ to match
the individual replies by subtraction. Each bad label on that line must
therefore use a site outside their joint agreement. All such sites for
other labels lie outside one fixed witness, so at most $e+1$ labels
occur. The remaining pair and triple counts are unchanged.

For a conditional guarantee, choose a failure allowance $\eta$ per
sampling batch. Except on an $\eta$ fraction of first batches, for every
first reply the mean surviving list size over the projected lines and
their scalar is at most
$$
 M_*=\min\{L,1+L\sqrt{x_0^a/\eta}\}.
$$
Indeed, the mean ordered collision count before looking at replies has
expectation at most $L^2 x_0^a$. Apply Markov and concavity of the square
root. When $a=0$ simply use $M_*=L$.

Fix these first replies before drawing the next samples. For a projected
line $j=(r,d,y)$ let $M_j$ denote its surviving list size averaged over
the scalar. Let $T_j$ count all ordered noncollinear candidate triples
passing the second batch, divided by $q^3$. A triple passes if its nonzero
linear difference vanishes at every fresh sample. This count is
independent of the second replies. The [triple argument](deep-list-budget.md)
gives $\mathbb E_2 T_j\le M_j^3 x_0^b$ and bounds the scalar bad fraction
by $(e+1)/q+T_j^{1/3}$. To average the cube roots, use Hölder with the
weights $M_j$, discarding the zero lists.
$$
 (\mathbb E_j T_j^{1/3})^3
 \le (\mathbb E_j M_j)^2\,\mathbb E_j(T_j/M_j^2).
$$
Its expectation over the second batch is at most $M_*^3x_0^b$.
Another Markov bound gives, except on an $\eta$ fraction of second
batches and for every second reply, final coefficient error at most
$$
 H\left(\frac{e+1}{q}+ M_* (x_0^b/\eta)^{1/3}\right).
$$
The overall formula follows directly by averaging without Markov losses.
These are bounds on one combination step. They do not establish extraction
or the security of a composed protocol.

The table gives whole bits at $q=P_{\rm BLS}$ with the
[pinned caps](../../../scripts/probes/replay_pinned_list_floors.py).
Each pair is univariate / multilinear. For the four samples sent together,
the last column bounds the final challenge on good samples with
$\eta=2^{-128}$.

| Rate | Errors | Overall, 1+2 | Final challenge, 0+4 |
|---|---:|---:|---:|
| 1/2 | 347,262,783 | 136 / 164 | 131 / 163 |
| 1/4 | 594,075,856 | 137 / 164 | 132 / 163 |
| 1/8 | 756,446,318 | 138 / 164 | 134 / 163 |
| 1/16 | 862,745,373 | 140 / 164 | 135 / 164 |

Across all splits with one to three samples, only 1+2 passes the overall
$2^{-128}$ target in these estimates. For $\eta=2^{-128}$ and a
$2^{-128}$ final target, no split through three passes. With four,
0+4 passes for both evaluations, and 1+3 passes for multilinear only.
Using 0+4, both the exceptional seed probability and the residual
challenge bound can instead be set at $2^{-129}$, for a combined
$2^{-128}$. These limits concern the displayed bounds.

## A different experiment with affine polynomials

Use two fixed words $u,v$ and the equal-degree change of variables of
[Affine Combiners, §5](https://opencryptology.org/2026/2863.pdf#page=26)
and [BEEP, Remark 5.6](https://opencryptology.org/2026/2930.pdf#page=29).
Request **one univariate sample, then two fresh ones, before revealing
the mixing scalar**. Replies are pairs for $u,v$. Draw $\xi$ uniformly
and set $v'=v+\xi u$, transforming its replies the same way.
Independently draw $p(X)=\sigma+\tau X$ with both coefficients uniform.
Look for $h\in C^+=\mathrm{RS}_{k+1}$ agreeing with $u+p v'$ on at least
$n-e$ sites, and with the corresponding combined replies at the three
samples. We require a lift to $F,G\in\mathrm{RS}_k$ matching the input
replies on every sample and the input words on the **entire** witness
support, with $h=F+p(G+\xi F)$.

Let $L_+$ cap both the scalar and the two-row lists of $C^+$ at $e$.
Set $x_1=k/q$ and $x_2=(k+1)/q$. The one-fold error is bounded by
$$
 \frac{e+1}{q}+
 (1+L_+\sqrt{x_1})x_2^{2/3}
 +\frac{1}{q}+\binom{L_+}{2}x_1^3.
$$

**Exact support.** First allow a relaxed pair $F\in C^+$ and
$G'\in\mathrm{RS}_k$ for $u,v'$, with both individual reply vectors.
Fix $\xi$ in the analysis. The collision count on each list uses $x_1$.
A triple off a line in the rational function field gives a nonzero
difference of degree at most $k+1$, hence the second batch uses $x_2$.
This is the affine triple calculation of
[BEEP, Theorem 5.3](https://opencryptology.org/2026/2930.pdf#page=25)
with a changed line count.

Indeed, on a line $h=F+pG'$ over the rational function field, more than
$q$ distinct selected parameters span the affine plane of parameters.
Taking two independent differences yields $G'$ and $XG'$ in $C^+$,
hence $\deg G'<k$ and $F\in C^+$. At each sample $z$, the values
$p(z)$ cannot all coincide, since each fibre has size $q$. Thus the
individual replies hold for $F,G'$. Outside their joint agreement, a
site can match at most $q$ parameters. If there are $D$ such sites,
each failure uses at least $\max(1,D-e)$ of them. The number on the
line is at most $qD/\max(1,D-e)\le q(e+1)$ when $D>0$, and zero when
$D=0$. Lines with at most $q$ selected parameters already satisfy the
bound. Dividing by $q^2$ gives the first term. The triple count as before
gives the second. This keeps every site at a larger line charge than
the one-site-loss bound in BEEP.

**Recover both degree bounds.** Consider all pairs in $(C^+)^2$ agreeing
with the original words on a common qualifying support before sampling.
Except with probability at most $\binom{L_+}{2}x_1^3$, no two such pairs
agree at all three sampled evaluations. At least one component of their
difference is a nonzero polynomial of degree at most $k$. After the replies
at most one pair remains, independently of $\xi$. A relaxed lift gives
such a pair $(F,G'-\xi F)$. If its degree-$k$ coefficients $(s,t)$ are
not both zero, the condition $t+\xi s=0$ holds for at most one $\xi$.
This gives the last two terms. Revealing $\xi$ before the replies would
lose this argument.

**List inputs.** The original pinned theorem alone gives an easy check
through $e-1$ errors when it certifies $e$ at dimension $k$. At any
agreed site $z$, divide $f(X)-f(z)$ by $X-z$, componentwise. On the other
sites the transformed received word is fixed, and the missing coordinate
can be filled arbitrarily. This yields at most $L$ possibilities per
site by the dimension-$k$ list bound. Each original candidate is counted
at least $n-e+1$ times. Thus $L_+\le\lfloor nL/(n-e+1)\rfloor$ at
$e-1$. This gives 136, 136, 137 and 137 bits in rate order.

There is room for larger lists. Double the pinned $m,W,V$, take
$c=\lfloor W/3\rfloor$ after doubling and set the dimension to $k+1$.
For the [order-three rank](../../../ArkLib/Research/ProximityGap/Frontier/TriangularThree.lean)
$R$, source monomial count $Z$ and sum $T$ of their total degrees,
choose $A=\lfloor(nR+kT)/(mZ)\rfloor+1$. Then $mAZ-kT>nR$, and all
column heights are positive. Apply the
[pinned criterion](../../../ArkLib/Research/ProximityGap/Frontier/PinnedCappedList.lean)
with the ceiling of its recursive price. The probe checks this arithmetic,
the characteristic guard and the rank sum. These four new profiles have
no end-to-end Lean certificate. Each resulting cap exceeds the prize
budget $\lfloor q/2^{128}\rfloor$ but is below $2^{131}$.

| Input rate | $m,W,V$ | Hits $A$ | Errors | Extra errors over pinned inputs | Affine bits |
|---|---|---:|---:|---:|---:|
| 1/2 | 660,388,886 | 725,916,134 | 347,825,690 | 562,907 | 132 |
| 1/4 | 614,496,1092 | 478,987,124 | 594,754,700 | 678,844 | 133 |
| 1/8 | 572,568,1348 | 316,663,184 | 757,078,640 | 632,322 | 134 |
| 1/16 | 534,642,1668 | 210,462,451 | 863,279,373 | 534,000 | 136 |

## What other protocols can use

* [ListFold, Definition 9 and Theorem 1](https://opencryptology.org/2026/3188.pdf#page=12)
  require the chosen codeword and the full response lines. The scalar
  exact-support argument provides those identities. Its 1+2 schedule
  requires an extra round. Four simultaneous evaluations also work
  under the bounds above. Folding to another length and batching the
  claims into sumcheck need their own proof.
* [Ligero-IOP, Theorems 22 and 25](https://opencryptology.org/2026/2681.pdf#page=28)
  use a generator on many rows. Independent random coefficients fit
  this projection theorem in a check enforcing all sample replies.
  The unfiltered MCA premise and the separate terms proportional to the
  list size remain in the original protocol.
* [ReedWeave, Lemma 2 and Theorem 3](https://opencryptology.org/2026/2147.pdf#page=16)
  use powers of one challenge in the initial fold. These do not give
  an independent input vector. A two-word step can use the scalar result
  with fresh samples if the code at that layer meets the list bound.
  The changing lengths, fixed evaluation claim and unique extraction
  still need separate treatment.

## Why new samples must be fresh

After seeing three univariate sample points, choose $k-4$ grid sites
including all sampled grid sites. Call this set $Z$ and let $f$ be its
monic locator times the three linear sample factors, allowing repetitions.
This has degree $k-1$ and is nonzero at every grid site outside $Z$.
Partition those remaining sites into three nearly equal classes. On
$Z$ take $u=v=0$. On class $i$ set $(u,v)$ so that $u+av$ interpolates
the two points other than label $i$ among $(0,0),(1,0),(2,f)$.
All three classes have at least four sites, and each size is at most the
pinned $e$.

Every label agrees off its omitted class. These are genuine nonjoint
supports. On $Z$ and one included class a pair of degree below $k$
is forced by interpolation, and it disagrees on the other included class.
Zero replies pass at all three old samples. The triple difference is
$\pm f$, so its conditional probability of vanishing at the reused
samples is **one**. This refutes reuse of the fresh-triple estimate
when a later pair can depend on those samples. It makes no claim of
a large total bad-label fraction. The probe also builds the words and
checks the supports at length 32 over eight fields, with repeated,
on-grid and mixed sample tuples.

## Reproduce

Run from the repository root. The first command recalculates the large
rank and source sums. Omitting <code>--recount</code> uses their cached
integers. The second command uses a warm Lean checkout.

~~~sh
python3 -B scripts/probes/probe_deep_batch_directions.py --recount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepBatchDirection.lean
~~~
