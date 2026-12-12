# Distinguishing MCA labels by a pole derivative

For the **BLS12-381 scalar field**, the first failing half-rate MCA
error count at tolerance $2^{-128}$ is at most **520,091,245**.
This is a written proof with an exact integer certificate. It applies to
every smooth coset of length $2^{30}$ and every positive interleaving
width. The lower bound on the first failure remains separate.

The [two-pole witness](mca-pole.md) selects many different polynomials
and distinguishes them by evaluation at a point away from the grid.
Here we can afford fewer polynomials. We give one polynomial **many**
different bad labels. First use one pole fibre for the labels. Then
place the common zeros away from both poles, so either pole can supply
the extra agreements for a label.
This requires an evaluation on the grid itself. At a cancelled pole the
evaluation encodes a logarithmic derivative, which need not be injective.
There are two possible losses. The derivative sums can coincide formally,
and distinct sums can become equal in the field. The first loss is
controlled by an exact count on a binary tree, the second by excluding
short vectors in one lattice. Both are needed for this particular prime.

## Reusing a word with several labels

Write $m=2^{22}$, $n=256m$, $k=128m$ and $B=\lfloor p/2^{128}\rfloor$.
Normalize the smooth grid to the subgroup and set $Y=X^m$. Each element
of $V=\mu_{256}$ has $m$ preimages. For each 131-subset
$T\subset V\setminus\{1,-1\}$ write $L_T$ for its monic locator.

Suppose a family of these locators has common values at $0,1,-1$.
With any one locator $R$ in the family let
\[
 D(Y)=Y(Y^2-1),\qquad f_T=(R-L_T)/D .
\]
The degree is at most 127 by cancellation of the leading term and the
three shared values. At the cancelled pole,
\[
 f_T(1)=\bigg(R'(1)-L_T(1)\sum_{a\in T}(1-a)^{-1}\bigg)/2 .
\]
Let $A$ consist of $M$ distinct such values, one witness per value.
Suppose $rg\le m$, $rM>B$ and $(r-1)M^2<p$, with $g>0$.
Choose $r$ disjoint translates $A+s_i$ in the field. This is possible
greedily because each earlier translate forbids at most $M^2$ shifts.

Choose $m-1$ common zeros over $-1$, with monic locator $H(X)$. Assign
$g$ disjoint sites over $1$ to each shift. Use one pair of rows on the
entire grid, writing $y=x^m$.

| Site | $U(x)$ | $W(x)$ |
|---|---|---|
| $y\ne\pm1$ | $H(x)R(y)/D(y)$ | $0$ |
| Assigned to shift $i$ over $1$ | $-s_iH(x)$ | $H(x)$ |
| Elsewhere | $0$ | $0$ |

For $\lambda=f_T(1)+s_i$ the polynomial $H(X)f_T(X^m)$ has degree at
most $128m-1$. It agrees with $U+\lambda W$ over all of $T$, on the
common zeros and at the sites of shift $i$. A degree-below-$k$
representative of $W$ on that support would vanish at $131m$ ordinary
sites and be nonzero at an assigned site, which is impossible. Thus the
same pair gives $rM$ distinct bad labels at $124m+1-g$ errors.
Dilation preserves degrees, and repeating the pair in every column
preserves the obstruction by projection to the first column.

## Phases and derivatives

Use the inverse-pair tree of the [two-pole calculation](mca-pole.md),
with generator $z$ of $V$, root 64 and children $b=j/2$ and $c=128-b$
at an even node $j$. Write $e_j$ for the occupancy of $\{z^j,z^{-j}\}$.
The orientation $d_j$ is $+1$ for the positive singleton, $-1$ for the
negative singleton and zero for the other two choices.

The root is a singleton. At every fork the two children have equal
occupancy, forming a block. Every root-to-leaf path has occupancy sum
seven. Among the 63 blocks we allow at most six empty blocks, with two
more full blocks than empty ones. This makes the total size
$1+2(63+2)=131$.

Define $J=\sum_j j d_j$, $K=\sum_j d_j$. The phase
$(J\bmod512,K\bmod4)$ has at most 512 values, since $J$ is even
by sibling parity and $K$ is odd. It fixes all three required locator
values. Here are the sign details. First take $z=\exp(2\pi i/256)$ and
$w=\exp(\pi i/256)$. Then $L_T(0)=-z^J$. The positive magnitudes at
$1,-1$ are fixed by the path product identity in the two-pole proof.
Negation preserves all occupancies because the siblings have equal
occupancy. For $1\le j\le127$,
\[
 1-z^{\pm j}=\mp 2i w^{\pm j}\sin(\pi j/256),\qquad
 -1-z^{\pm j}=-2 w^{\pm j}\cos(\pi j/256).
\]
The two phase factors are $(-i)^K w^J$ and $(-1)^{131}w^J$.
These equalities of locator values persist under every reduction
sending $z$ to an element of order 256. Indeed the differences are
integral polynomials in $z$ divisible by $X^{128}+1$, which is
irreducible by Eisenstein at two after translation by one.

Represent the odd indices by the standard basis $v_j$ of $\mathbb Q^{64}$
in increasing order. Recursively define $v_j=(v_b-v_c)/2$ at internal
nodes and write $S(d)=\sum_j d_j v_j$. In the field map the odd basis
vectors to $C_j=(1+z^j)/(1-z^j)$ and extend over dyadic rationals.
This sends every $v_j$ to $C_j$ by $2C_j=C_b-C_c$. Termwise summation
gives
\[
 2L'_T(1)/L_T(1)=131+\operatorname{ev}(S(d)).
\]
As $L_T(1)\ne0$, distinct evaluations in one phase give distinct
$f_T(1)$.

## Exact count before reduction

Several masks can have the same orientation vector. Count a vector
once if any mask realizes it. For each subtree of blocks, its state is
the **set** of attainable triples $(h,a,b)$ of common path excess above
one per level, empty count and full count. Start with $\{(0,0,0)\}$
below the tree. Combine two states by taking all pairs of triples with
equal excess $h$, adding their two counts, and choosing the current
block. Two nonzero signs use excess increment zero and have four
orientations. Two zeros allow either increment $-1$ or $+1$, advancing
the corresponding empty or full count. Both possibilities go into a
single state for that same pair of zeros. Discard empty counts above
six and full counts above eight. After six levels accept states
containing some $(0,a,a+2)$, then give the root either sign.

The program merges interchangeable states from the top down. It
checks that every retained class transition contains the full Cartesian
product of the two child classes and that merging preserves the number
of accepted vectors. Thus a transition between classes can be used on
every pair of child states it represents.

For the collision count take two such trees. With incoming carry $w$
and local difference $\delta=d_j-d'_j$, require $w+\delta=0$ at a leaf.
At an internal node send $u=(w+\delta)/2$ to the left child and $-u$
to the right. Start with zero at the root. This is exactly expansion
of $S(d)-S(d')$ in the odd basis. All successful carries are integers
by induction from the leaves, so odd numerators can be discarded.

Accumulate the two differences in phase divided by two, modulo 256
and 2. Each internal node adds $((64+j/2)u,u)$. Indeed $\delta=2u-w$
with $u=0$ at leaves. Collecting the coefficient of $u$ in the weighted
sum gives $2j-b+c=128+j$ and in the unweighted sum gives 2. Both
residues must be zero at the top. Reversing both sign strings negates
the carries. Swapping the two words and reversing signs preserves
their differences. These symmetries reduce the number of tables.

The program convolves the two residue tables at each fork. For dense
tables it multiplies two polynomials modulo $X^{256}-1$ for each of
the two parity channels using base $2^{160}$. Strictly below the root
there are at most 31 blocks per tree and five orientations per block.
Thus each output coefficient is bounded by $5^{62}<2^{160}-1$.
At the root only the residues cancelling the root contribution are used.

| Quantity | Exact count |
|---|---:|
| Accepted orientation vectors $N$ | 43156326767723319114320871306207166464 |
| Ordered pairs $E$ equal in phase and formal vector | 43382460675366503413305297578164748288 |
| Lower bound $D_0=(3N-E)/2$ on distinct pairs of phase and vector | 43043259813901726964828658170228375552 |

The bound follows by charging each duplicate to an unordered
off-diagonal pair. It applies before reduction to any field.

## Excluding modular collisions at BLS

Take $p$ to be the BLS12-381 scalar prime and $z=7^{(p-1)/256}$.
The verifier checks $z^{128}=-1$. The needed collision test has
only 64 integer coordinates.

Let $H_0=\sum_j\mathbb Z v_j$. Siblings of equal occupancy contribute
zero or $\pm v_b\pm v_c$, all in $2H_0$ since $v_b-v_c=2v_j$.
The root contributes $\pm v_{64}$, so every $S$ is in
$v_{64}+2H_0$. If two different vectors of squared norm at most 128
have the same evaluation, their half-difference is a nonzero element of
$H_0$ in the evaluation kernel, also of squared norm at most 128.

Set $\Lambda=64H_0\subset\mathbb Z^{64}$. For each fork $j$ at depth
$\ell$ (the root has depth zero) take the leftmost odd leaf of each
child subtree. Require the two coordinates to sum to zero modulo
$2^{\ell+1}$. Each generator $64v_i$ satisfies these congruences.
An ancestor or the fork itself contributes opposite values at the
two leaves. A proper descendant contributes multiples of $2^{\ell+1}$.
The congruences have combined index
\[
 \prod_{\ell=0}^5 2^{(\ell+1)2^\ell}=2^{321}.
\]
Indeed start with the leftmost coordinate free. At each fork the
right child's leftmost coordinate is a fresh variable prescribed
modulo this fork's modulus, using the already chosen left one.
Conversely, $64v_{64}$ and $64v_b$ for the left child of each fork
generate $\Lambda$ by the relation for $v_c$. Ordered with ancestors
first, the rightmost leaf of each generator's subtree gives a distinct
pivot with all later generators zero there. The absolute pivots are
1 at the root and $2^{\ell+1}$ for the $2^\ell$ chosen children of
depth-$\ell$ forks. Their product is the same index. This proves
sufficiency of the congruences.

The kernel of dotting with the odd $C_j$ modulo $p$ on $\Lambda$
has index $p$, since $64v_1$ maps to a nonzero field element.
For the supplied integer matrix $V_0$, the program checks each row
against the congruences and this dot product, and checks
\[
 \det G=(p\,2^{321})^2,\qquad G=V_0 V_0^{\mathsf T}.
\]
Hence its rows span the entire kernel in $\Lambda$.

To certify the shortest-vector bound, construct an integer upper
triangular matrix $U$ with positive diagonal. The formula used to
choose $U$ is untrusted. The verifier proves $2^{36}G-U^{\mathsf T}U$
positive definite by exact positive leading minors, using fraction-free
elimination with every division checked. A candidate with coefficient
vector $x$ would satisfy
\[
 \|Ux\|^2\le 2^{36} x^{\mathsf T} G x\le 128\cdot2^{48}.
\]
Enumerate the last coordinate first, subtracting the squared row
contribution from the remaining budget. At each row start at the
integer truncation of the real minimizer, then test consecutive
integers on both sides until their contributions exceed the remaining
budget. Each side is monotone after its first step. If all later
coordinates vanish, keep only the nonnegative side by sign symmetry.
The search visits **29,748,996** nodes and reaches only zero. Every
trial coefficient is checked to have magnitude at most $10^6$
before multiplication. Matrix entries have magnitude below $2^{30}$,
and an entry of $Ux$ is squared only when its magnitude is at most
$2\cdot10^9$. These checks give signed 64-bit arithmetic throughout.

### How many vectors are inside?

An upper bound on the number lost can count masks with repetitions,
even including masks with more than six empty blocks. Charge a leaf
with integer coordinate $a$ in $64S$ the integer $\lceil a^2/256\rceil$.
Total charge at most $16\cdot128$ implies $\|S\|^2\le128$.

At depth $\ell$, an incoming integer $c$ and sign $d_j$ give
$t=c+2^\ell d_j$. Send $t,-t$ to the children, or take $a=t$ at a leaf.
Count by subtree size and total charge, also recording the occupancy
of the current node and the remaining path target. At each fork sum
over a common child occupancy and multiply the two child counts,
subtracting the parent occupancy from the path target. Reversing all
signs exchanges incoming values $t$ and $-t$ without altering charge
or size. The current node contributes its occupancy to the size.
Initialize with root occupancy one, sum seven and incoming zero.
Extract size 131. The charge variable is evaluated at $2^{128}$ and
the digit sum is compared with a separate evaluation at one. Any
carry would strictly decrease the digit sum.

This counts 45676856203697653225156028504558348032 masks, with
$T_0=255556469576164972033678296527056$ above the charge limit.
Removing at most this many pairs from the $D_0$ lower bound and
choosing one phase gives at least
\[
 M=\left\lceil(D_0-T_0)/512\right\rceil
  =84068367690297169530969969710804392
\]
distinct pole evaluations. Take $r=1833$ and $g=2288$.
Then $rg=4193904\le2^{22}$, $(r-1)M^2<p$, and $rM-B$ is
2130354356055321445799953002926051. This gives **520,091,409** from one
pole at BLS.

## Using both pole fibres at BLS

The common zeros cost almost an entire fibre. Moving them to an ordinary
fibre excludes masks using that fibre, so there is a loss in the number
of distinct labels at each pole. This is worthwhile if the two poles
together recover that loss. We can average their *sum* before choosing
the phase. We keep the previous basis, radius and charge bound.

### A common place for the zeros

Use the notation of the one-pole proof, with $m=2^{22}$, $Y=X^m$,
$z=7^{(p-1)/256}$ and $D(Y)=Y(Y^2-1)$. We will put all $m-1$ zeros
of $H$ over $z^{32}$, leaving both pole fibres free. Require
$z^{32}\notin T$. Keep the singleton root, equal sibling occupancies,
path sum seven and size 131. Now allow at most seven empty blocks,
with two more full blocks than empty ones. At the top block $(32,96)$
the allowed orientations are
\[
 (0,0)\quad\text{from an empty block},\qquad (-1,1),\qquad(-1,-1).
\]
All other blocks have the usual choices. A vector with a zero top
block counts once if it has any realization with that block empty.
We count only feasible
orientations after this restriction.

Write $\phi(T)=(J\bmod512,K\bmod4)$. The phase still fixes
$L_T(0),L_T(1),L_T(-1)$, since the proof uses the path sums,
sibling equality and size. For each occupied phase choose one
locator $R$ there and form $f_T=(R-L_T)/D$ in that phase. Write
$A_\epsilon(\phi)$ for the set of distinct $f_T(\epsilon)$ with
$\phi(T)=\phi$ for $\epsilon=1,-1$. Give empty phases empty sets.

For the second pole take $T^*=\{-a^{-1}:a\in T\}$. This is an
involution. It fixes the root pair and swaps the members of every
sibling block while preserving the singleton signs. More precisely,
$d^*_{128-j}=d_j$. Thus the occupancies stay fixed at every node,
the exclusion becomes $z^{96}\notin T^*$, and
\[
 (J^*,K^*)=(128K-J,K)
\]
is an invertible change of phase. In the same odd basis and with
the same evaluation map as above,
\[
 \frac{2L'_T(1)}{L_T(1)}=131+\operatorname{ev}S(d),\qquad
 \frac{2L'_T(-1)}{L_T(-1)}=-131+\operatorname{ev}S(d^*).
\]
Indeed $2/(1+a^{-1})=2-2/(1+a)$, so the logarithmic derivative
at $1$ for $T^*$ equals that at $-1$ for $T$ plus 131. Both
$D'(1)$ and $D'(-1)$ equal 2, and both locator values are nonzero.
At either pole the value of $f_T$ is therefore an affine function
of the indicated evaluation with nonzero slope fixed within the phase.

### Counting both restrictions

Use the orientation recurrence above with bounds seven and nine
on empty and full counts. At the last block only, omit the full
increment and use two singleton orientations in place of four.
For the ordered collision count, at index 32 delete the positive
sign from the singleton choices of **both** words. Repeat with this
deletion at 96 instead of 32 for the transformed family. Keep the
three root carries $-1,0,1$ separately with multiplicities $1,2,1$.
All tables strictly below the two top nodes are shared. Sign reversal
and word exchange for reducing those tables only act where the signs
are unrestricted.

| Quantity | Exact count for each exclusion |
|---|---:|
| Feasible orientations $N_7$ | 23125839625857636375866681264198123520 |
| Ordered equal-phase, equal-vector pairs $E_7$ | 23224916803846013329711220740532994048 |
| Lower bound $D_7=N_7-(E_7-N_7)/2$ | 23076301036863447898944411526030688256 |

As before, a class of size $q$ costs $q-1\le\binom q2$ duplicates,
which gives the last line. The certificate for $\|S\|^2\le128$
used only the singleton root and sibling condition for its common
lattice coset. The charge calculation
counted **all** size-131 masks with those conditions and path sum
seven. For either exclusion, each distinct pair of phase and formal
vector with squared norm above 128 costs at least one such mask
above the charge bound. Hence for each pole separately
\[
 \sum_\phi |A_\epsilon(\phi)|\ \ge\ D_7-T_0,
 \qquad T_0=255556469576164972033678296527056.
\]
For the negative pole the sum is reindexed by the phase involution.
Each pole may discard its own masks above the charge bound.
Averaging the **sum** over the 512 phase slots gives a single
phase with combined cardinality at least
\[
 M_2=\left\lceil\frac{2(D_7-T_0)}{512}\right\rceil
 =90140802657788561460829600967711568.
\]
The two sets may overlap and their sizes may differ. Retain subsets
whose sizes sum to $M_2$, keeping one witness per value per pole.
Use the original $R$ for this phase throughout.

### A single received pair

Take $r=1710$ and $g=2452$. With $B=\lfloor p/2^{128}\rfloor$,
\[
 rg=4192920\le m,\qquad (2r-1)M_2^2<p,\qquad
 rM_2-B=45584922859783669196463127885256795>0.
\]
For each pole take $r$ translates of its retained set. Choose the
$2r$ shifts $s_{\epsilon,i}$ successively so that all translated
sets are mutually disjoint. Each earlier translated set forbids at
most $M_2^2$ shifts by taking differences. In the fibre over each
$\epsilon$ give each of its $r$ shifts a disjoint group of $g$ sites.

Take $H$ monic with $m-1$ distinct roots over $z^{32}$. At $y=x^m$
use the following two rows.

| Site | $U(x)$ | $W(x)$ |
|---|---|---|
| $y\ne\pm1$ | $H(x)R(y)/D(y)$ | $0$ |
| Assigned to $(\epsilon,i)$ | $-s_{\epsilon,i}H(x)$ | $H(x)$ |
| Other pole sites | $0$ | $0$ |

For each translated label $\lambda=f_T(\epsilon)+s_{\epsilon,i}$,
the polynomial $H(X)f_T(X^m)$ has degree at most $128m-1$ and
agrees with $U+\lambda W$ over $T$, at the zeros of $H$, and on
that one assigned group. These sets are disjoint by the exclusion.
A polynomial of degree below $128m$ representing $W$ there would
vanish on $131m$ ordinary sites and be nonzero on the assigned group.
Thus all $rM_2$ labels are bad at
\[
 256m-(131m+m-1+g)=124m+1-g=520091245
\]
errors. Dilation and column repetition give the claimed domain and
width extensions. This is a written upper bound on first failure.
The gain here is specific to BLS.

## A separate result for primes with a bounded exceptional set

Suppose $2^{254}\le p<2^{256}$ and $2^{30}\mid p-1$. The following
bounds use the same formal count and a different reduction argument.
Each row has its own exceptional set. No claim about the number of
primes in these ranges is needed.

| Range | Shifts | Extra sites | First failure by | Exceptional primes fewer than |
|---|---:|---:|---:|---:|
| Full | 4,048 | 1,036 | 520,092,661 | $2^{123}$ |
| Full | 4,052 | 1,035 | 520,092,662 | $2^{119}$ |
| $p\le 2^{255}$ | 2,024 | 2,072 | 520,091,625 | $2^{123}$ |

Set $M=\lfloor D_0/512\rfloor$ and choose that many different formal
vectors in one phase. Work first over the cyclotomic integers. For
$a=z^j$ of order $h$,
\[
 C_j=\sum_{t=1}^{h/2-1} a^t .
\]
The verifier expands these sums in the integral power basis modulo
$X^{128}+1$. Write $P$ for the matrix whose rows are the 127 expansions.
Positive leading minors certify that the Gram matrix of the 64 odd
rows is positive definite and that $500I-PP^{\mathsf T}$ is positive
definite. Thus the odd elements are rationally independent.

For each pair of distinct formal vectors let $\alpha$ be the evaluation
of their half-difference over the complex numbers. It is nonzero by
independence and integral by the shared coset of $2H_0$. There is at
least one empty block, since without one, a full block would force a
path sum above seven. Thus there are at least four nonsingleton blocks
and each orientation vector has at most 119 nonzero entries. Their
half-difference has squared norm at most 119. Multiplication by $P$
bounds the squared power-basis norm of $\alpha$ by $119\cdot500$.
The columns of its multiplication matrix are signed cyclic shifts of
this power-basis vector. Hadamard's inequality gives
\[
 0<|\operatorname{Norm}(\alpha)|<(119\cdot500)^{64}<2^{4\cdot254}.
\]
Every primitive root at which $\alpha$ reduces to zero contributes
at least one to the valuation of the norm at that prime. Indeed the
multiplication matrix reduces to a diagonal operator in the 128
evaluation coordinates. Nullity $s$ modulo $p$ implies $p^s$ divides
the determinant by integer row reduction or Smith normal form.
Vanishing roots come in inverse pairs because $C_j$ changes sign.
Consequently there are at most two incidents in total per pair of
vectors, counting both prime and root.

A prime can fail this construction only if every one of the 128
generators gives at most $\lfloor B_*/r\rfloor$ distinct evaluations,
where $B_*=2^{128}$ or $2^{127}$ as appropriate. Each such generator
costs at least $M-\lfloor B_*/r\rfloor$ colliding pairs. The number
of exceptional primes is therefore at most
\[
 \left\lfloor\frac{M(M-1)}{128(M-\lfloor B_*/r\rfloor)}\right\rfloor .
\]
For a successful generator the shift argument applies to the surviving
evaluations, since $(r-1)M^2<2^{254}$. Changing the generator only
reorders the quotient group and works for every given coset.

## Reproduction

The [verifier](../../../scripts/probes/sponsor_ceilings/pole_derivative.py)
reads the [integer basis](../../../scripts/probes/sponsor_ceilings/pole_derivative_basis.json)
and supplies the checked triangular matrix to the
[enumerator](../../../scripts/probes/sponsor_ceilings/pole_derivative.cpp).
From the repository root run

```sh
base=scripts/probes/sponsor_ceilings/pole_derivative
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined \
  -fno-sanitize-recover=all "$base.cpp" -o "$work/kernel"
python3 -B "$base.py" "$work/kernel"
```

The certificate is written mathematics with integer computations. It
does not provide an exact threshold or an end-to-end Lean proof.
