# Folded windows with a common pattern of changes

## What was the polynomial centre doing?

The [rotation argument](list-rotation-boundary.md) cancels two
residuals coming from a rational description of the received word.
That description can fail even for lists containing billions of
messages. There is another way to keep the same information. Near
an endpoint of an interval of hits, the next offset may be a miss
for almost every message. We can omit it from the window for
**everyone**. The question is what price to charge for that omission.

Suppose we have a reference set $R$ of sites. It need not come from a
polynomial. In every window meeting $R$, ask for just the offsets
belonging to $R$. In a window disjoint from $R$, ask for every offset.
The extra windows in which a message can now succeed pay for the
rows of the evaluation matrix that we have omitted. What costs
something is the change, along the window, of the **difference**
between the message's hit indicator and the reference indicator.

There is a second obstacle on the prize grid. A long interval of
physical sites can lie on an orbit whose length is much smaller than
the message degree. For example, at eighth rate the order $2^{23}$
fits sixteen times into the degree budget. A rotation cannot tell
the powers $1,X^{2^{23}},\ldots$ apart. We must still charge for
each new leading degree in the same residue class.

The following proof assigns a weight to each leading degree. The
lowest occupied degree of a residue class gives the strongest bound
on how often an equation can disappear. Its weight pays for every
higher occurrence of that residue. This combines the common
omissions with a degree count at short rotation orders.

The use of consecutive rotations and determinants has a substantial
history in folded Reed–Solomon decoding. See
[Srivastava](https://arxiv.org/abs/2410.09031) and the
[exposition of the list size bounds](https://eccc.weizmann.ac.il/report/2025/015/).
The points I develop here are the common omissions for changes of
hits and the weights for repeated leading residues. No claim of
historical priority is intended.

## 1. A consequence for arbitrary received words

Fix any eligible prime and any smooth coset of size $n=2^{30}$.
The rates and target hit counts below are the four proposed
thresholds in the [grand list study](grand-list-experiments.md).
Use any positive interleaving width and **any** received word.
Put $B=\lfloor p/2^{128}\rfloor$, at least
$154095187621958656428822154526901524485$.
For a set $H$ and a rotation $\sigma$ define
$$
  \partial_\sigma H(x)=1_H(\sigma x)-1_H(x),\qquad
  d_\sigma(H,R)=\tfrac12\sum_x|\partial_\sigma H(x)-\partial_\sigma R(x)|.
$$
This is a pseudometric. It can vanish on distinct sets.

| Rate | Hits $t$ | Minimum order $h_0$ | Window length $s$ | Distance $b$ | Count below | Separated members at least |
|---|---:|---:|---:|---:|---:|---:|
| $1/2$ | 549453858 | $2^{24}$ | 83 | 75507 | $2^{93}$ | 24442601100 |
| $1/4$ | 278921216 | $2^{24}$ | 152 | 34584 | $2^{82}$ | 34468794284580 |
| $1/8$ | 142606336 | $2^{23}$ | 223 | 18893 | $2^{98}$ | 567157193 |
| $1/16$ | 71303168 | $2^{22}$ | 482 | 4387 | $2^{115}$ | 4460 |

**Counting theorem.** Fix one arbitrary reference set per inverse
pair of rotations of order at least $h_0$. Count a message if it
can mark at least $t$ of its joint hits as $H$ and choose one such
rotation with $d_\sigma(H,R_\sigma)\le b$. Count each message
once, even if it qualifies in several ways. This total is strictly
below the sixth column. The references
may depend on the received word and even on the list. Each must
be common to all members using that inverse pair.

**Packing theorem.** If the list exceeds $B$, fix any one marking
of at least $t$ hits per message. A sublist of at least the size
in the last column then satisfies
$$
    d_\sigma(H_i,H_j)>b \qquad
    (i\ne j,\quad \operatorname{ord}(\sigma)\ge h_0).
$$
The representatives may depend on the initial marking. There is
no assumption of low loss, rationality of the word, or concentration
into fibres for this necessary condition.

The counts do not bound the size of the part of the list which
is far from all the references. In particular the last column
is a lower bound on the number of separated representatives needed
for an overflow. It is not an upper bound on list size.

## 2. One rotation and the exact cost of the omissions

Use a scalar code of dimension $k$ on $n$ distinct sites permuted
by multiplication by $\sigma$ of order $h$. Work over any field
containing these sites and the multiplier. The interleaved case
reduces exactly by mapping the word and messages through one
linear form with algebraically independent coefficients. This
preserves all equalities, inequalities and leading degree bounds.

Let $2\le s\le h$. For each initial site $x$ consider the window of
offsets $j=0,\ldots,s-1$. Define $p_x=\max_j1_R(\sigma^jx)$,
and ask only for the offsets for which the value equals $p_x$.
For any **fixed** offset the number of omitted rows is
$$
               E=\sum_x p_x-|R|,
$$
since $\sigma^j$ is a permutation. A successful message agrees
with the word at every requested offset. Use $u_x$ for its
success indicator.

For a choice of marked hits $H$, set $v_j=1_H(\sigma^j x)-
1_R(\sigma^j x)$. At some requested offset $i$,
$v_i\le u_x-p_x$. For a failure choose a missed requested
offset, and for a success any requested offset suffices. Thus
$$
  1_H(x)+p_x-1_R(x)
       \le u_x+\sum_{j=0}^{s-2}(v_j-v_{j+1})_+ .
$$
On summing over $x$ each positive drop sum equals
$d_\sigma(H,R)$, since the signed drops sum to zero. Therefore
each counted message succeeds in at least
$$
            T+E\quad\text{windows},\qquad T=t-(s-1)b .       \tag{1}
$$
This argument permits extra hits anywhere. In the rest of the
proof we may assume a nonempty list, so $T+E\le n$.

## 3. A bound on how many residues can occur

Assume
$$
            k-1<T\le n,\qquad s(T-k+1)>n-T.                 \tag{2}
$$
For a nonempty sublist $S$ write $V(S)$ for the linear span of
the differences from any one of its members. Put $V(\varnothing)=0$.
The pivot set of a polynomial subspace $V$ is
$$
       D(V)=\{\deg f:0\ne f\in V\}.
$$
Its size is the dimension, by taking one polynomial per degree
and eliminating the leading term successively. Pivots of a
subspace form a subset, even in every degree prefix.

Take $a\le s$ polynomials $P_i$ with leading degrees $d_i$ in
distinct residue classes modulo $h$. Their consecutive-rotation
determinant on the first $a$ offsets,
$$
                 \det(P_i(\sigma^j X))_{0\le j<a,\,1\le i\le a},
$$
has degree $\sum d_i$. Its top coefficient is the product of the
leading coefficients times a Vandermonde determinant at distinct
$\sigma^{d_i}$. At a site where a polynomial matrix has nullity
$q$, its determinant vanishes to order at least $q$. To see this,
make an invertible constant column transformation putting a basis
of the kernel in the last $q$ columns. Each of those columns is
divisible by $X-x$.

Suppose $D(V(S))$ represents at least $s$ residues. Choose $s$
polynomials as above. By multilinearity of their nonzero determinant,
there must be $s$ actual differences from the same base message with
nonzero determinant. At a site $x$ let $u$ of these $s+1$ messages
succeed on the requested offsets. The restricted matrix has nullity
at least $u-1$, since differences among those $u$ messages vanish
on the requested offsets and are independent as combinations of
the chosen columns. Restoring omitted rows reduces nullity by at
most the number restored. Thus the sum of the vanishing orders of
the determinant is at least
$$
            (s+1)(T+E)-n-sE>s(k-1).
$$
This contradicts the degree. Hence **at most $s-1$ residues occur**
in the difference space of the list or of any sublist.

## 4. Paying for all occurrences of one residue

Suppose $h<k$, $h\mid k$ and $h\le n-T$. Write $K=k/h$.
Use degree blocks $[(j-1)h,jh-1]$ with upper endpoints
$a_j=jh-1$ for $1\le j\le K$. The bound is
$$
 \boxed{\quad L\le 1+(s-1)\left(
       \prod_{j=1}^K\frac{n-a_j}{T-a_j}-1\right).\quad}     \tag{3}
$$
Choose nonnegative weights from the top block down by
$$
         (T-a_j)w_j=(n-T)\left(1+\sum_{i>j}w_i\right).
$$
They decrease with the degree, since
$w_j/w_{j+1}=(n-a_{j+1})/(T-a_j)\ge1$. This is where
$h\le n-T$ is used. Adding one block multiplies one plus the
tail sum by $(n-a_j)/(T-a_j)$. The product in (3) is exactly
$1+\sum_j w_j$.

Write $w(d)$ for the weight of the block containing $d$. For
each sublist define
$$
              C(S)=1+\sum_{d\in D(V(S))}w(d).
$$
In particular the empty list costs one. We prove that $|S|\le C(S)$
for every sublist. Each residue can occupy at most one degree per
block, so §3 then implies (3).

Let $S_x$ be the members of $S$ that succeed at $x$. For each
residue occurring in $D(V(S))$ take a polynomial representative
of its **lowest** pivot degree $d$. In each degree prefix $[0,a_j]$
the number of pivots lost on passing from $S$ to $S_x$ is at
least the rank of evaluation on the requested offsets of the
prefix of $V(S)$. Indeed the corresponding prefix of $V(S_x)$
lies in its kernel.

Retain only the representatives in this prefix, say $a$ of them.
Use their determinant from §3 on the first $a$ offsets. The sum
of its evaluation ranks over $x$ is at least $an-\sum d$ by
the nullity argument. The omitted rows among those offsets cost
at most $aE$ in total. This proves that the sum of prefix losses
is at least $\sum_{\rm reps}(n-E-d)$ over those representatives.

Multiply the prefix bounds by $w_j-w_{j+1}$, with $w_{K+1}=0$,
and sum. Each degree enters exactly the prefixes from its own block
onward. Thus
$$
       \sum_x(C(S)-C(S_x))
          \ge \sum_{\rm reps} w(d)(n-E-d).
$$
Put $q=n-T-E\ge0$. If a representative lies in block $j$, its
contribution satisfies
$$
  w_j(n-E-d)\ge q w_j+(n-T)\left(1+\sum_{i>j}w_i\right)
       \ge q\left(1+\sum_{\text{pivots of this residue}} w(d')\right).
$$
A nonsingleton has at least one residue. Adding yields
$$
                     \sum_x C(S_x)\le(T+E)C(S).             \tag{4}
$$

If some sublist has $|S|/C(S)>1$, choose one of maximal ratio
$\rho$ and of smallest size at that ratio. It is a nonsingleton.
At least one $S_x$ is proper. Indeed two distinct polynomials
cannot agree on all $n-E\ge T>k-1$ sites where offset zero is
requested. Every proper sublist, including an empty one, has
strictly smaller ratio. Hence
$$
       (T+E)|S|\le\sum_x |S_x|<\rho\sum_x C(S_x)
                         \le (T+E)|S|,
$$
which proves the claim.

## 5. When the degree fits in one orbit

If $h\ge k$, all pivots have distinct residues. Here we can use
the simpler bound
$$
                        L\le1+\frac{n-T}{T-k+1}.             \tag{5}
$$
Use the affine flag argument of Chen and Zhang, as in
[Lemma 5.2 of the exposition](https://eccc.weizmann.ac.il/report/2025/015/download/).
For every sublist of size $M$ one has
$$
        \sum_x (|S_x|-1)_+\le(M-1)(k-1+E)
$$
when $M\ge1$. Prove this by induction, starting with a singleton.
Take an affine basis of the sublist. Partition its members by the
first affine span of successive initial segments of that basis
which contains them. This gives $a+1$ proper nonempty parts,
where $a=\dim V(S)\le s-1$. Choosing one point from each of any
collection of different parts gives affinely independent points.

At $x$ let $u_x$ parts contain a successful message. The excess
$(|S_x|-1)_+$ is the sum of the excesses in the parts plus
$(u_x-1)_+$. The latter is at most the nullity on $V(S)$ of
evaluation on the requested offsets, by the independence just
proved. The determinant calculation on all $a$ pivots bounds the
sum of these nullities by $a(k-1+E)$. This and the induction bounds
on the parts give the claimed inequality. Hence
$$
        M(T+E)\le n+(M-1)(k-1+E),
$$
which implies (5).

## 6. From one rotation to all of them

Take the window lengths and distances in §1. The exact effective
thresholds and the positive margins in (2) are as follows.

| Rate | $T$ | $s(T-k+1)-(n-T)$ | Upper bound $U$ after summing |
|---|---:|---:|---:|
| $1/2$ | 543262284 | 4419 | 6304369448947146673302274048 |
| $1/4$ | 273699032 | 20912 | 4470570869109202572279808 |
| $1/8$ | 138412090 | 13215 | 271697493267656669905071112192 |
| $1/16$ | 69193021 | 15353 | 34556751162111560001704147142311936 |

For every eligible order $h=2^a$, there are $h/4$ inverse pairs.
The two directions have identical distance by reindexing. For
each order multiply the floor of (3) or (5) by $h/4$ and sum
over $h_0\le h\le n$. When $h<k$ the divisibility and monotonicity
hypotheses hold in every term. There are no independence assumptions
between the terms.

To obtain the packing result, take any one of the remaining
messages as the next representative. Use its chosen marking as
the reference for all rotations. Remove it and every message
within distance $b$ under any of the rotations. At most $U$ are
removed. Starting above the minimum budget $B_0$, at least
$\lfloor B_0/U\rfloor+1$ steps are necessary. Each new representative
is far from every earlier one simultaneously for all rotations
in the range. This gives the last column of §1.

For zero reference the distance is the number of exits from the
marked set. Taking the same reference at all rotations is not
required. The argument works in particular for a fixed but completely
arbitrary pattern of common changes. Every order-$h$ rotation has
$h$ sites per orbit, and the price in (3) has $k/h$ factors. This
explains the main limitation. For the eighth-rate threshold, the
first order in the table gives 16 factors. The next smaller order
would give 32, and the present estimate at that order alone already
exceeds the budget.

## 7. How much information did we keep?

At eighth rate the representative count is above half a billion.
A family can be *much* larger while passing every one of the
separation tests. The [separated marks construction](list-separated-marks.md)
has over $2^{128}$ members at the proposed threshold and satisfies
the two-message distance condition. Even though one hit fewer per
member gives an actual list of this size, no common received word
can realize the extended pattern. So a proof that uses the new
packing statement must also retain some information about the
compatibility of the values at the marked sites.

### Verification

[The window module](../../../ArkLib/Research/ProximityGap/Frontier/ListWindowMasks.lean)
proves the variation identity, the pointwise payment, the equal
omission counts and (1) in indicator form.
[The weights module](../../../ArkLib/Research/ProximityGap/Frontier/ListFoldedWeights.lean)
checks the rank cutoff arithmetic, block pricing, summation of
weighted prefix losses, the sum over residue classes and the
strict density contradiction. The polynomial rank arguments and
their assembly with these lemmas are written proofs.

The [replay](../../../scripts/probes/probe_list_window_masks.py)
recomputes the four rows using exact fractions. On eight sites
over $\mathbb F_{17}$ with dimension four it checks the erasure
identity and window payment for every pair of binary masks at
five order and length choices. It enumerates the 5221 centres
up to translation by the code and nonzero scaling, interpolates
qualifying messages and tests every reference and submarking
at effective threshold five. These experiments only test the
finite examples.
