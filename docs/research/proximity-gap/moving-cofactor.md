# Moving cofactor certificates and a two-jet obstruction

This written proof uses the exact BLS lattice checks in [quotient-escape.md](quotient-escape.md), sections “Residuals and profile rigidity” and “Pole and opposite values”. The new integer comparison below uses only the Python standard library. The probe reuses those conclusions. It does not rerun the lattice searches. The estimate concerns moving constructions with a repeated grid pole. No claim is made for arbitrary denominators or arbitrary centres.

## The bound

Let $p$ be the BLS scalar prime and $a\in\mu_{256}$. Fix two values $v\ne0,w$, and a support size $t$. Among all $t$-subsets $T\subseteq\mu_{256}$ omitting $a$, the number of locators satisfying
$$L_T(a)=v,\qquad L_T'(a)=w$$
is at most $C=30252919288735134282110333181724$. There is no prescribed path target, no product restriction and no prescribed anchor at $-a$.

Apply this to the corrected products $A_T L_T$ of [#4784](https://github.com/SlopDotCash/proximityprize/issues/4784) whenever $(Y-a)^2\mid D$ and $A_T(a)\ne0$. For each fixed cofactor polynomial its two jets force the two locator jets by the product rule, since $A_T(a)L_T(a)=R(a)$ and $A_T'(a)L_T(a)+A_T(a)L_T'(a)=R'(a)$. More generally the two cofactor jets alone suffice to bound supports. For a given support and residue there is at most one admissible cofactor, because $L_T$ is a unit modulo $D$ and $\ell<\deg D$. Thus **5,093,564 distinct cofactor jet pairs** still give at most $B=154095187621958656428822154526901524485$ distinct corrected products. This counts every support before merging duplicates and therefore also bounds the merged answer. The argument applies over extensions with the same BLS grid and numerical budget. Any forced locator jets outside the base field give no supports.

Three consequences at the first target $t=131,N=256$ follow.

* For $\ell=1$ and $Y(Y-a)^2\mid D$, the constant term forces $A_T=Y-\beta/L_T(0)$ with $\beta=-R(0)$. There are at most 256 such cofactors. All genuinely moving solutions together give at most **7744747337916194376220245294521344**, less than $B/19000$. This includes off-grid roots with arbitrary scaling, arbitrary remaining linear factor in $D$ and all characteristic-specific coincidences at this prime permitted by the two established lattice exclusions. If $R(a)=0$, every cofactor is $Y-a$ and the cofactor is common, outside the moving case.
* For $\ell=2$ and $(Y-a)^2\mid D$, if both cofactor roots are drawn with repetition from one prescribed shifted or scaled alphabet of 256 values and avoid $a$, there are at most $\binom{257}{2}=32896$ polynomials. Even this moving family contributes at most **995200032922230977344301520345992704**, below $B$. No $Y\mid D$ is necessary here. One may take a wholly off-grid alphabet to guarantee injectivity of corrected products.
* For $\ell=3$ under the same repeated-pole and alphabet hypotheses there are at most $\binom{258}3=2829056$ polynomials. The resulting cap is **85587202831311864051609930749755372544**, again below $B$.

These obstructions also exclude attaining $2^{128}$ corrected products on BLS for a uniform witness in these classes. They say nothing about achieving the corresponding count on another prime. At the second target of 68 roots on 512 sites, with $D=Y(Y^2-a^2)^2$, $\ell=1$ and $R(a)R(-a)\ne0$, a BLS overflow needs a support with **four through 24 antipodal pairs**. Both ends are charged in a single sum below.

## Proof

Rotate the support by $a^{-1}$ so the pole is at 1, adjusting the prescribed jets by the fixed powers of $a$. Split according to the presence of $-1$ and divide its factor out when present, adjusting the prescribed value and derivative again. The remaining ordinary support has fixed size in each part, and both jets at 1 are fixed, with nonzero value.

Fix the generator $z$ used in the BLS lattice checks. Index the 127 inverse pairs by $j=1,\ldots,127$ and let $x_j\in\{0,1,2\}$ denote the occupancy. The binary tree has root 64 and children $b,128-b$ at node $2b$. Let $T_0$ denote the $64\times127$ matrix of leaf paths as in the referenced note. A profile is $T_0 x$. The mask weight $w(x)=\|x-\mathbf1\|_2^2$ counts the nonsingleton pairs. The matrix has full row rank because the leaf columns form the identity.

**First input.** Equality at 1 gives the same primitive chord logarithm modulo $(p-1)/256$ for every profile in this class. The cited exact BLS exclusion states that every nonzero integral profile difference $u$ in this logarithm kernel has $u^\top(T_0T_0^\top)^{-1}u>135$. This is a statement about the kernel, not just the constant path profile used in its original application. Let $P=T_0^\top(T_0T_0^\top)^{-1}T_0$, an orthogonal projection of rank 64. Then the points $P(x-\mathbf1)$ depend only on the profiles, and distinct profiles have squared distance greater than 135. Their squared radii are at most $w(x)$.

**Second input.** In any one mask the fixed derivative and value permit at most 64 orientations by the derivative-lattice calculation in the referenced note. In detail, at a singleton put $\epsilon_j=\pm1$ for its orientation and put zero elsewhere. For the odd leaves take $v_j$ the coordinate vectors and define $v_{2b}=(v_b-v_{128-b})/2$. The sum $S=\sum\epsilon_j v_j$ records the variable part of twice the logarithmic derivative. Two orientations on the same mask give distinct $S$ by taking the shallowest differing node and clearing the denominator on a descendant leaf. Then $(S-S')/2$ is a nonzero lattice vector in the evaluation kernel. The existing squared-radius-128 exclusion gives $\|S-S'\|^2>512$. Each $\|S\|^2\le127^2/64$ by a geometric series along each leaf. For $q$ orientations summing over pairs gives $256q(q-1)<q^2 127^2/64$ if $q\ge2$, hence $q\le64$.

### Count profiles within weight bands

Partition masks by integer weight bands $l\le w(x)\le R$. For each distinct profile represented in a band take a single projected point. Lift it by one extra real coordinate $\sqrt{R-\|P(x-\mathbf1)\|^2}$ and divide by $\sqrt R$. These are unit vectors in real dimension 65, with pairwise inner products smaller than $\alpha=1-135/(2R)$.

Here is the exact polynomial bound used in the code. Take $n_0=65$ and let $Q_i$ be the normalized zonal spherical polynomials with $Q_i(1)=1$. The recurrence is
$$Q_0=1,\quad Q_1=t,\quad (i+n_0-2)Q_{i+1}=(2i+n_0-2)tQ_i-iQ_{i-1}.$$
By the standard spherical harmonics addition formula, the kernels $Q_i(x\cdot y)$ are positive semidefinite and orthogonal as functions of $y$ with respect to uniform probability on the sphere, with squared norms $1/H_i$, where $H_i=\binom{n_0+i-1}i-\binom{n_0+i-3}{i-2}$. In particular $g^2$ for $g(t)=\sum_{i=0}^q H_i Q_i(b)Q_i(t)$ is a positive semidefinite kernel if $Q_i(b)$ is positive on those indices, by entrywise products. Its constant term is $W=\sum H_i Q_i(b)^2$. The kernel $g^2-W$ is still positive semidefinite. For an explicit verification, represent $g$ as a finite feature-vector inner product. Then $g^2$ is the inner product of the tensor-square features. Their average has inner product $W$ with every feature of that square, by orthogonality. Subtracting the mean gives the claimed kernel.

Choose $b>\alpha$ with $Q_0(b),\ldots,Q_q(b)>0$ and $Q_{q+1}(b)\le0$. From the recurrence and $H_i(i+n_0-2)/(2i+n_0-2)=H_{i+1}(i+1)/(2i+n_0)$, the expansion of $(t-b)g$ has only the last two terms and equals
$$\frac{H_q(q+n_0-2)}{2q+n_0-2}\big[Q_q(b)Q_{q+1}(t)-Q_{q+1}(b)Q_q(t)\big].$$
This too is positive semidefinite. Hence $(t-\alpha)g^2-(b-\alpha)W$ is positive semidefinite, being the sum of $[(t-b)g]g$ and $(b-\alpha)(g^2-W)$. Sum over all ordered pairs of the lifted vectors, including diagonal pairs, and use nonpositivity of $(t-\alpha)g^2$ off the diagonal. The number of profiles is at most the integer part of
$$\frac{(1-\alpha)g(1)^2}{(b-\alpha)W}.$$

### Weighted count within one profile

For $z\ge1$ weight each mask by $z^{w(x)}$. For a constant path target $a$ on a depth-$j$ tree of inverse pairs, the weighted count is
$$F_0(a)=[a=0],\qquad F_j(a)=zF_{j-1}(a)^2+F_{j-1}(a-1)^2+zF_{j-1}(a-2)^2.$$
For an arbitrary prescribed vector of leaf targets, the weighted count is at most the geometric mean of $F_j$ over its leaves. Induct by fixing the root occupancy. The two child bounds multiply to the geometric mean of the squared child counts on all leaves. Multiply by the root weight inside the geometric mean. Summing over the possible root occupancies and applying Hölder over the leaves gives the claimed bound. At level one this is the explicit root formula. Thus a profile has at most $\lfloor\max_a F_7(a)/z^l\rfloor$ masks of weight at least $l$.

Multiply these two bounds separately in each band before summing. The sum is $33005217941479444053661277937900$. Multiplication by 64 orientations and two opposite-site choices gives the weaker cap $4224667896509368838868643576051200$. Forgetting the fixed cardinality or counting a profile once in more than one band only increases this bound.

### Charge only the lightest mask of each profile

Write $C_R$ for the profile bound through weight $R$. For $R\le67$ take
$\lfloor135/(135-2R)\rfloor$, since the sum of squared distances of $q$
points in the ball is at most $q^2 R$. For $68\le R\le127$ use the
spherical bound above with the rational parameters in the probe.
The resulting sequence is nondecreasing.

There is a useful strengthening of the orientation argument. At height
$d$ above the leaves the vectors $v_j$ have disjoint supports and squared
norm $2^{-d}$. Thus the operator mapping the coefficients at that level
to their leaf sum has squared norm $2^{-d}$. Summing the levels by
Cauchy–Schwarz gives
$$
 \|S\|^2\le (1+1/2+\cdots+1/64)\sum_j\epsilon_j^2
          = (127/64)(127-w).
$$
For $w\ge63$ this is at most 127. Two orientations would have squared
distance at most 508, contradicting the derivative exclusion. Use one
orientation throughout that range.

For each profile let $R$ be its least represented weight. All its masks
have weight at least $R$. Multiply the weighted mask bound at $l=R$ by
the orientation bound at $R$ and take the running minimum $P_R$ of
these prices. This bounds the entire contribution of that profile, since
every earlier weight threshold applies to it. If $a_R$ profiles start at
$R$, then $\sum_{j\le R} a_j\le C_R$. Put $C_{-1}=0$. Summation by parts
against the decreasing prices gives
$$
  2\sum_R a_RP_R\le 2\sum_R(C_R-C_{R-1})P_R
  =30252919288735134282110333181724 .
$$
The factor two restores the possible opposite point. The second sum uses
only exact rational arithmetic. It need not enumerate any profiles.

### Opposite double poles and no antipodal pairs

There is also an obstruction at the other extreme. At order 512 let
$D=Y(Y^2-a^2)^2$, $a\in\mu_{512}$, and $\ell=1$, with
$R(a)R(-a)\ne0$. The supports with **all 68 roots unpaired** contribute
at most **55701457712207167842538145510392014336** corrected products
at BLS. Rotate so that $a=1$. For each of the at most 512 cofactors the
two jets at each of $1,-1$ are fixed. Since
$$
 L_T(Y)L_T(-Y)=G(Y^2),\qquad G(W)=\prod_{u\in T}(W-u^2),
$$
the jets of $G$ at 1 are fixed. Here 68 is even and $G$ has simple
roots by the unpaired hypothesis. It remains to count both the possible
squared supports and their lifts to order 512.

Fix a generator of order 512 whose square is the generator $z$ used
in the two lattice inputs. Given the squared support, first choose the
signs above its odd exponents. Every even exponent has both lifts in
$\mu_{256}$. If there are more than 33 even exponents, choose signs for
all but 33 of them. **The remaining signs are then forced.** Indeed,
divide out all factors whose signs have been fixed and compare two
choices on the remaining at most 33 sites. The value and derivative at
1 of the resulting products still agree. Their inverse-pair occupancies
differ in squared norm by at most $4\cdot33<135$. Each switch transfers
one unit to an opposite sibling. At most two transfers concern any one
sibling pair, so the squared norm cost of two parallel transfers is eight.
The self-opposite node 64 has zero change, and neither $1$ nor $-1$ is
allowed. Their profiles therefore agree by the first BLS input.

A difference antisymmetric on siblings is determined by its profile.
Indeed each difference of sibling columns of the path matrix is $+1$
on one child subtree and $-1$ on the other. Such vectors are nonzero
and pairwise orthogonal by nesting or disjointness. Thus the masks agree.
There are at most 33 singleton orientations left in this comparison, so
the derivative determines them by the second BLS input and the norm
estimate above. If $o$ odd exponents occur, the number of lifts is at most
$2^{o+\max(0,68-o-33)}\le 2^o+2^{35}$.

To count $G$, separate the optional root $-1$, leaving $k=68$ or 67
roots. For each possible number $b$ of doubly occupied inverse pairs
the projected squared radius about $P((k/127)\mathbf1)$ is at most
$k+2b-k^2/127$. Use its ceiling in the profile bound. For a given mask
there are at most $2^{\max(0,k-2b-64)}$ orientations, by fixing enough
singletons to leave at most 64. The remaining differences have squared
norm at most $4\cdot64\cdot127/64<512$.

Finally sum the two lift prices by the same tree inequality. For
positive $u,v$ the three weights are $1,u,u^2v$ at internal nodes and
$1,cu,c^2u^2v$ at leaves. With $c=2$ the weight per mask is
$u^k v^b2^o$, since the leaves are precisely the odd exponents and
the optional opposite point has even exponent. With $c=1$ it is
$u^k v^b$. Divide by $u^k v^b$ and take the best of the verified prices
for each term independently. The [exact finite sum](../../../scripts/probes/probe_opposite_jet_split.py)
over $b$ gives $82281636715085503103525828871418030$ without $-1$ and
$26510272879069121588931486578566373$ with it, per cofactor. These
counts cover the fully unpaired supports only.

### The 512-site target with at most twelve unpaired roots

Take 68 ordinary roots in $\mu_{512}$, a repeated pole $a\in\mu_{512}$
and one fixed pair of cofactor jets with nonzero value at $a$. The
locator value and derivative at $a$ are fixed. Suppose $j\le12$ roots
lack their opposite in the support. Choose them in at most
$\binom{256}j2^j$ ways and divide out these factors. The remainder has
the form $G(Y^2)$ where $G$ has $t=(68-j)/2$ distinct roots in
$\mu_{256}$. Its jets at $a^2$ are determined since $2a\ne0$.
The case $-a$ among the singletons is included. No new collision
assumption at order 512 is used.

After rotating and splitting off the optional opposite point at order
256, the occupancy sum is at most $t$. Centre the projected points at
$P((t/127)\mathbf1)$. Since $x_j^2\le2x_j$ their squared radii are at
most $R_t=2t-t^2/127<135/2$. The distance bound gives at most
$\lfloor135/(135-2R_t)\rfloor$ profiles. At most 34 pairs can be
singletons here, giving a unique orientation per mask. To count masks
replace the three weights in the tree recurrence by $1,z,z^2$ for
$z=1/2$, calling the resulting functions $G_d(b)$. Each eligible mask
weighs at least $z^t$, so its profile has at most
$\lfloor z^{-t}\max_b G_7(b)\rfloor$ masks. The same Hölder proof applies.

Multiplying the profile and mask counts by twice the singleton choices
and summing over even $0\le j\le12$ gives at most
$276016907177766524332060268085306540$ supports per cofactor jet pair.
For $\ell=1$, $Y(Y-a)^2\mid D$ and $R(a)\ne0$, at most 512 monic
linear cofactors are possible. The total is at most
**141320656475016460458014857259676948480**, below $B$. Therefore
a BLS overflow at this second target would need supports with at least
14 unpaired roots. This leaves those supports and other divisor types open.

### A joint count extends the 512-site bound to fourteen unpaired roots

Keep the same hypotheses on the 68 ordinary roots, repeated pole and
nonzero cofactor value. In the preceding reduction, fix the unpaired
roots, the cofactor jets and the choice of whether to include the
opposite point at order 256. The remaining cardinality is fixed at
$t$ or $t-1$. Hence the logarithmic derivative fixes the evaluation of
the formal vector $S$ **across all masks** in this part.

For distinct such vectors $S,S'$ the difference $S-S'$ lies in the
derivative lattice kernel. The [derivative exclusion](quotient-escape.md#pole-and-opposite-values)
gives $\|S-S'\|^2>128$. The stronger separation of 512 used within
one mask required division of the difference by two, which need
not be allowed here. There are at most $t$ singletons at order 256.
For $27\le t\le32$ the level estimate above gives
$\|S\|^2\le127t/64<64$. Summing squared distances as for the profiles
bounds the number of distinct formal vectors by
$$
 D_t=\left\lfloor\frac{128}{128-2\cdot127t/64}\right\rfloor .
$$

Count assignments with **both** a fixed occupancy profile and a fixed
formal vector. Give the root sign $+1$ and propagate a node's sign
unchanged to the first child and negated to the second. Write these signs
as $\sigma_v$. For a leaf $u$ the two targets are
$$
 (T_0x)_u=\sum_{v\text{ on path}} x_v,\qquad
 64\sigma_u S_u=\sum_{v\text{ on path}}2^{d(v)}\sigma_v\epsilon_v ,
$$
where depth $d(v)$ starts at zero. The second identity follows from the
signed halves in the recursion for the vectors $v_j$. Every digit
$(x_v,\sigma_v\epsilon_v)$ is one of $(0,0),(1,1),(1,-1),(2,0)$.
It specifies the occupancy and orientation uniquely.

Use weight $z^{\sum x_v}$ with $z=2/3$. For constant leaf targets
$(a,b)$ on a tree of $d$ levels let $H_d(a,b)$ be the total weight.
Start with $H_0(0,0)=1$ and zero elsewhere. For each of the four
root digits $(i,k)$ add
$$
 z^i H_d(a,b)^2 \quad\text{to}\quad H_{d+1}(a+i,2b+k)
$$
for every child target $(a,b)$. For arbitrary targets the total
weight is at most the geometric mean of the corresponding constant
target weights. Indeed, after choosing a root digit, each leaf target
$(A,B)$ becomes $(A-i,(B-k)/2)$ in its child tree, with a nonintegral
target contributing zero. Apply the two child bounds and then Hölder
over the leaves in the sum over root digits, as in the mask argument.
Consequently each joint target permits at most
$J_t=\lfloor z^{-t}\max_{a,b} H_7(a,b)\rfloor$ assignments.

Let $C_t=\lfloor135/(135-2R_t)\rfloor$ as in the previous section.
The first two rows below retain the earlier mask bound with one
orientation per mask. There the factor 1 is not a count of distinct
vectors across masks.

| Unpaired $j$ | $t$ | $C_t$ | Vector factor | Assignments per target |
|---:|---:|---:|---:|---:|
| 0 | 34 | 7 | 1 | 5637797635450 |
| 2 | 33 | 6 | 1 | 2818898817725 |
| 4 | 32 | 5 | 128 | 6430241 |
| 6 | 31 | 5 | 25 | 4286827 |
| 8 | 30 | 4 | 14 | 2857885 |
| 10 | 29 | 4 | 9 | 1905256 |
| 12 | 28 | 3 | 7 | 1270171 |
| 14 | 27 | 3 | 6 | 846780 |

Multiply the last three columns by $2\binom{256}j2^j$ and sum. This
gives at most **20742555651999903933982717386134700** supports per
cofactor jet pair. With $\ell=1$, $Y(Y-a)^2\mid D$ and $R(a)\ne0$,
the 512 possible monic linear cofactors therefore contribute at most
**10620188493823950814199151301700966400** corrected products.
This is below $B$. Any overflow in that class needs a support with
at least **sixteen** unpaired roots.

**Refinement at sixteen unpaired roots.** Now $j=16$ and $t=26$.
Fix those unpaired roots and one cofactor jet pair, still requiring
$R(a)\ne0$. Rotate the degree-26 locator $G$ at order 256 to put
the pole at 1. Its value there is nonzero. Compare the two choices
for the optional root $-1$ together. Before its removal,
$$
  2G'(1)/G(1)=26+\operatorname{ev}(S)
$$
holds for either choice since the cotangent of $-1$ is zero.
Thus all formal vectors have the same evaluation. Moreover, $S$
determines whether $-1$ is present. Summing the second path identity
over leaves gives
$$
 \sum_u b_u/64=\sum_v\sigma_v\epsilon_v
 \equiv\sum_v x_v\pmod 2,\qquad b_u=64\sigma_u S_u.
$$
The two possible occupancies are 26 and 25, of opposite parity.
Accordingly, within a fixed $S$, both masks have removed the same
factor, either 1 or $Y+1$, leaving equal nonzero values at 1.
The first lattice input applies directly to their profile difference.
In fact
$$
 \|P(x-x')\|^2\le\|x-x'\|^2\le 2\sum_v(x_v+x'_v)\le104<135
$$
so every $S$ has at most one profile. This uses equality of the actual
values without dividing a congruence in the logarithm group.

There are at most $D_{26}=5$ distinct vectors. If more than one occurs,
every vector has squared norm greater than 16. Otherwise its distance
to any other is at most $4+\sqrt{127\cdot26/64}<4+29/4<\sqrt{128}$.
At $z=13/20$ write $H_*=\max H_7(a,b)$. A finite check from the same
four digits gives, for every constant target,
$$
 2^{\lfloor b^2/256\rfloor} H_7(a,b)\le H_*.
$$
For a target with $\|S\|^2>16$ the average of these exponents over
the 64 leaves is at least $\|S\|^2/4-1>3$. The geometric mean estimate
therefore gives at most $H_*/8$ in weight for each such target.
Since $5<8$, even their sum is at most $H_*$. A single vector also
has weight at most $H_*$ by uniqueness of its profile. This proves
a total cap of $\lfloor H_*z^{-26}\rfloor=550186$ assignments for
the chosen unpaired roots and cofactor jets, including both choices
of the opposite point.

For the linear cofactor case with $Y(Y-a)^2\mid D$, we can count
cofactors **after** choosing the unpaired roots for every $j\le16$.
If $U$ is the monic product of those roots then
$A_T(0)U(0)G(0)=R(0)$ before rotation. Since $U(0)G(0)\ne0$, fixing
$U$ and $G(0)$ determines the constant term of the monic linear
cofactor. There are at most 256 possible
cofactors because $G(0)\in\mu_{256}$. This remains true if $R(0)=0$,
and $R(a)\ne0$ ensures the value at the repeated pole never vanishes.
Combining the preceding table and the new contribution gives
$$
 256\left(20742555651999903933982717386134700+
     \binom{256}{16}2^{16}\cdot550186\right)
 =98342911568553463826869720464804326400<B.
$$
As a separate consequence, for $D=Y(Y^2-a^2)^2$ with $R(a)R(-a)\ne0$,
adding the fully unpaired cap proved above gives
**154044369280760631669407865975196340736**, still below $B$.
This combined estimate covers $j\le16$ and $j=68$.

Run `python3 -B scripts/probes/probe_joint_jet_profiles.py` for the
[exact verifier](../../../scripts/probes/probe_joint_jet_profiles.py).
It checks the signed path identity, exhausts all assignments through
three levels, and replays the table with rational arithmetic. For
$j=16$ it also recomputes every constant target backwards with integer
weights, clearing $20^2$ per vertex. It uses the same two order-256
lattice exclusions as the simpler argument. The fully unpaired cap
is a separate input to the last sum.

### An initial restriction to four through 25 pairs at opposite double poles

Keep $D=Y(Y^2-a^2)^2$, $R(a)R(-a)\ne0$ and the linear cofactor.
At order 512 the combined cost of **all** supports with at most three
antipodal pairs or at least 26 antipodal pairs is at most
**142076354482493503690358772167367739392**. Here is the accounting
for [the exact replay](../../../scripts/probes/probe_opposite_jet_split.py).
The remaining interval is a necessary condition for a member of an
overflowing family. It does not force all members into that interval.

**At most three pairs.** Choose the $(68-j)/2$ antipodal pairs among
255 available positions, with $j=68,66,64,62$, then divide out their
factors at both poles. Apply the unpaired argument to the other $j$
sites. The squared support after the opposite-point split has $k=j$
or $j-1$ sites. Let $b$ count its doubly occupied inverse pairs and
$h=k-2b$ its singletons. Write $C_b$ for the profile bound at radius
squared $\lceil k+2b-k^2/127\rceil$. The lift price now uses
$2^o+2^{j-33}$ in place of $2^o+2^{35}$. The following refinements
to the unpaired proof matter.

* For $b\le b_0$ there are at most $C_{b_0}$ profiles for the entire
  band. Use the weighted mask count with $v\le1$ and divide by
  $u^k v^{b_0}$. This pays for one orientation per mask. Add the cost
  of at most $2^{\max(0,h-64)}-1$ extra orientations at each individual
  $b$ using the previous mask price. In descending order of $k$ from
  68 through 61 the cutoffs are $6,6,6,6,6,5,5,4$.
* For larger $b$ take the smaller of two upper bounds on the whole
  class. The first counts masks and orientations separately. The second
  uses the simultaneous recurrence above with root weights $1,u,u,u^2v$
  at internal nodes and $1,cu,cu,c^2u^2v$ at leaves for $c=1,2$.
  Constant targets again bound arbitrary targets by Hölder. Divide by
  $u^k v^b$ as before. Here the formal vectors have squared radius
  $127h/64$ and squared separation greater than 128. For $h\le32$
  use the distance sum. Otherwise multiply the vectors by
  $\sqrt{135/128}$ and use the spherical estimate with rounded-up
  squared radius.
* For one formal vector we may replace $C_b$ by $\min(C_b,2^{h+1})$.
  In the signed tree recursion, parity of the second target determines
  whether the root is a singleton. If so, choose its sign. Subtract
  that digit and halve the targets in the children. Thus at most $2^h$
  specifications of all signed singletons are possible. With these
  fixed the remaining occupancy is twice a binary vector of weight
  $b$. The primitive logarithms of these binary profiles have the same
  double in a cyclic group. This leaves at most two values, including
  when its order is even. Two with the same logarithm must have the
  same binary profile by the first lattice input, since the unprojected
  squared distance is at most $2b\le68$. This proves the replacement
  without dividing an equality in an even-order group.

The resulting bounds per fixed paired part and cofactor are

| $j$ | Upper bound |
|---:|---:|
| 68 | 27204781225662218974602647154681 |
| 66 | 4168212497951023143395840736720 |
| 64 | 602000085648519384391696504450 |
| 62 | 85260018643787625479353231341 |

Multiplying each by $512\binom{255}{(68-j)/2}$ and adding gives
$129762556293443271627580938654788385792$.

**At least 26 pairs.** For $j\le14$ retain the one-pole cap
$10620188493823950814199151301700966400$. For $j=16$ choose the 16
squared singleton positions, fixing signs only above odd exponents.
This costs at most $\sum_o\binom{128}o\binom{127}{16-o}2^o$ choices.
The 256 possible cofactor constants still suffice, since changing
a lift sign multiplies the product by $-1\in\mu_{256}$. At both poles
multiply the evaluations as before. Dividing by the known squared
singleton polynomial leaves the square of the paired factor on the
order-256 grid, with both jets prescribed at 1. There are at most two
possible nonzero values of the paired factor there, each determining
its derivative. Use the 550186 bound per pair of jets at $t=26$
from the joint calculation above. Once the paired factor is chosen,
the remaining even signs are unique by the 33-site argument. This adds
$1693609695226281248578682210878387200$, giving the stated sum.

### Tracking cardinality restricts an overflow to four through 24 pairs

Keep the opposite double poles and the linear cofactor. Every
overflowing family must contain a support with **four through 24
antipodal pairs**. We retain the preceding estimate for zero to three
pairs and extend the other end to $j=18$ unpaired roots, or 25 pairs.

**Counting assignments through size 25.** In the signed tree calculation
let each leaf $u$ carry its own integer target $(A_u,B_u)$ for the two
path sums. For any seven-level target vector, at most **24116**
assignments have total occupancy at most 25. This is the exact maximum
for these formal targets. It is attained by setting every leaf to
$(3,1)$, independently of any field or prescribed jets.

Here is the full recurrence for verifying the maximum. Use polynomials
in $X$ through degree 25, with one term $X^n$ for each assignment of
total occupancy $n$. Query a finite set of offsets $Q$ simultaneously.
A state consists of the count polynomials for adding each
$(a,b)\in Q$ to **all** leaves of one target vector. The target vector
is arbitrary but common to the queries. Translating the entire set of
offsets leaves the possible states unchanged, so normalize by
subtracting the lexicographically first offset.

* At zero levels the only possible path sum is $(0,0)$. Thus use the
  unit vectors indexed by $Q$. An all-zero state can always be dropped.
* At positive depth the $B_u$ have a common parity $p$ whenever any
  query is realizable, since the root digit determines the parity of
  every shifted second target. Try both parities. For each offset
  $(a,b)$ and root digit $(i,k)$ with $p+b-k$ even, request the child
  offset
  $$
    q'=(a-i,(p+b-k)/2).
  $$
  These offsets translate the base targets $(A_u,(B_u-p)/2)$ on
  the appropriate child. Recurse once on the set of all such queries.
  Take any two child states $L,R$ returned for this set, with repetition,
  and assign the parent entry at $(a,b)$ the polynomial
  $$
     \sum_{(i,k):\,p+b-k\ {\rm even}} X^i L_{q'} R_{q'} .
  $$
  Each child uses the same base targets across the two terms. The two
  child target vectors are independent, and their roles are symmetric.
* Drop a state if another has at least as many assignments through
  **every** threshold from 0 to 25 in every query. This order survives
  multiplication by any nonnegative polynomial, since cumulative
  coefficients of a product are nonnegative combinations of shifted
  cumulative coefficients. Apply it to one child at a time and add
  over the digits. This justifies pruning for all ancestors.

With $Q=\{(0,0)\}$ at the root only two states remain after pruning.
The [exact verifier](../../../scripts/probes/probe_joint_jet_profiles.py)
encodes each coefficient in 32 bits. For each stage it checks that
twice the square of the largest child count through 25 is below
$2^{31}$, bounding every sum of the two child products. The spare
high bit in each entry prevents borrows between entries in the dominance
comparison. Independent ordinary integer convolution at the constant
target $(3,1)$ gives 24116, and literal enumeration checks all retained
cumulative counts for depths one to three.

**Recovering the paired factor.** For each even $0\le j\le18$ fix the
squared singleton positions, only their odd-exponent lift signs, and
the cofactor, as in the preceding sixteen-root estimate. This costs
at most
$$
 N_j=256\sum_{o=0}^j \binom{128}o\binom{127}{j-o}2^o .
$$
Both jets of the square of the paired factor $G$ at 1 are fixed,
with nonzero value. Thus $G'(1)/G(1)$ is fixed, and the two possible
values of $G(1)$ differ by an element of $\{1,-1\}\subset\mu_{256}$.
The chord logarithms consequently agree modulo $(p_{\rm BLS}-1)/256$
even when these signs differ. No factor two is needed for this square
root in any of the tree bounds. In particular the optional root $-1$
in $G$ is still fixed by a formal vector $S$. The remaining even lift
signs at order 512 are unique by the earlier 33-site comparison.

At $j=18$ we have $t=25$. Each $S$ again determines a single profile
by $4t<135$. The squared norm estimate and the distance sum give at
most $D_{25}=4$ vectors. At most one can have squared norm at most 32,
as two would have squared distance at most 128. Charge that vector
24116 by the just-proved cumulative bound. For all other vectors the
average exponent in the $z=13/20$ penalty exceeds $32/4-1=7$.
Each costs at most $\lfloor H_*z^{-25}/128\rfloor=2793$. The total
per choice in $N_{18}$ is at most $24116+3\cdot2793=32495$.

For $j\le14$ multiply $2N_j$ by the last three entries of the earlier
joint table, keeping its factor two for the optional opposite point.
Add $550186N_{16}$ to get $934426781058517269564826215274442240$.
The $j=18$ contribution is $32495N_{18}=20670154533308595014577613106356832000$.
Adding the previous cost for $j=62,64,66,68$ gives the combined bound
**151367137607810383911723377976419660032** below $B$.
The [opposite-pole verifier](../../../scripts/probes/probe_opposite_jet_split.py)
supplies the first end of the interval and the joint verifier checks
the remaining counts and the combined sum.

## Further scope and checks

The [residue-line census](pp26-stability.md) limits a single genuine pole centre to three effective proportional presentations. Its off-grid bound is $597023446880436643228323750468672908$ messages at the earlier agreement threshold. Those presentations have an external multiplier $(s+Y)V$ on the **whole difference**, 129 ordinary sites, a constant path target and two matched values at $0,1$ for $D=Y(Y-1)$. In this problem a varying $A_T$ lies **inside** the difference $R-A_TL_T$. There are 131 sites, the divisor can have repeated or nonsplit roots, and the uncorrected locator values and profiles may vary. There is no automatic decomposition into such presentations. If all corrected products share a fixed multiplier $G\mid D$, divide $R$, the products and $D$ by $G$ whenever possible before claiming a new family. If a common cofactor $G$ is coprime to $D$, it instead gives a fixed residue for the uncorrected products by multiplication by $G^{-1}$ modulo $D$.

For a separate characteristic-zero design filter at $\ell=1$, suppose $Y\mid D$, two different labels $u_T=L_T(0)^{-1}$ occur and $a$ is a grid pole of $D$. Then $\beta=-R(0)$ is forced by any such pair using the formula in the issue. Its denominator cannot vanish, for equality of the numerators would imply $u_T=u_S$ by $L_T(a)\ne0$. It belongs to the dyadic cyclotomic field. Conjugation of $L_T(a)$ gives $a^{-t}u_T L_T(a)$. Conjugating the equality of corrected values shows $(a^{-1}u_T-\bar\beta)L_T(a)=(a^{-1}u_S-\bar\beta)L_S(a)$. Together with $(a-\beta u_T)L_T(a)=(a-\beta u_S)L_S(a)$ the determinant gives $(1-\beta\bar\beta)(u_T-u_S)=0$. Thus $\beta\bar\beta=1$. Every embedding also has absolute value one. An integral $\beta$ must therefore belong to $\mu_N$ by Kronecker and the roots of unity in the dyadic cyclotomic field. The unique prime above 2 is conjugation-fixed, so it cannot contribute a valuation. Genuine off-grid $\beta$ require an odd denominator ideal. More precisely, for $x=a/u_T$, all $x-\beta$ at one pole have equal valuations outside 2, because their ratios are quotients of products of differences of dyadic roots multiplied by roots of unity. Distinct $x$ differ by a unit at each such prime. Consequently each such valuation equals $\min(0,\operatorname{ord}\beta)$. This argument is separate from the finite-field proof above.

## Lift and finite checks

Let $n=Nh=2^{30}$ and $k=mh$. Use an injective grid with $h$ sites above each quotient point under $X\mapsto Y=X^h$. A nonzero scalar coset is covered by scaling the quotient points, transforming each polynomial $P$ to $c^{\deg P}P(Y/c)$ with the common quotient scale $c$, and using the transformed divisor. Choose one reserved point, $t=m+d$ other points per support, and require $D$ monic of degree $d+\ell$ with no pole on those supports. Write $P_T=A_TL_T$ and let $R$ be any common monic lift of degree $m+d+\ell$ of their residue. The quotient $(R-P_T)/D$ has degree below $m$. Multiply its pullback by a degree-$(h-1)$ polynomial $H$ vanishing at $h-1$ distinct sites above the reserve. The word $H R/D$, zero at poles, gives at least $(m+d)h+h-1$ hits. Different $P_T$ give different evaluated messages by evaluating at a single surviving site above each quotient point. Appending zero coordinates works at all positive widths. The two targets would give 520093697 and 929038337 errors respectively. There is no new production witness here.

The exact BLS threshold for overflow is $B+1=154095187621958656428822154526901524486$, while a uniform witness needs $2^{128}$ messages. For a single residue on 131-subsets of the same 255 nonreserved sites, uniqueness of the cofactor per support allows one to select distinct supports for distinct products. The verifier checks
$$
 2^{128}\sum_{i=0}^{15}\binom{131}i\binom{124}i>\binom{255}{131}.
$$
Hence a uniform-size candidate must contain a pair at distance at most 30 replacements by disjoint-ball packing. The small-exchange tests below are controls only.

The [probe](../../../scripts/probes/probe_moving_cofactor.py) also checks the Al Kindi class count $\binom{255}{33}/256$ and the [negative-doubling cubic](new-quotient.md) count before phase selection, $780065740149614783437684101026995903093214576$, with 512 phases. It reproduces, at 65537, P1, P2 and BLS, the unordered disjoint-quartet histogram of monic differences of degree three on $\mu_{16}$.

~~~text
multiplicity     1       2    3    4   5   6  22  44
cubics           440912 2432 832  96  96  96   8   8
~~~

For a primitive $\zeta$, the divisors $Y(Y^2-\zeta)$ and $Y(Y^2-1)$ have 44 and 22 exchanges, with largest unrestricted quartet classes 2 and 7. Both drop to an allowed peak of 2 after removing supports through poles. Four descriptions of the same product are checked by adjoining the omitted fourth root to a triple in a fixed quartet.

For the finite search fix the slice $D=Y^\ell(Y^3-1)$ with reserve 1. For each support off the reserve take the unique monic cofactor with $A_T L_T\equiv 2\bmod Y^\ell$ when $\ell>0$. This is an affine slice of the incidence problem. Group by the remaining cubic residue, then count distinct corrected products within each group. The table gives the maximum support count followed by the maximum distinct count. The two maxima may occur at different residues.

| Prime | $N$ | $t$ | $\ell=0$ | $\ell=1$ | $\ell=2$ | $\ell=3$ |
|---|---|---|---|---|---|---|
| 17 | 16 | 7 | 5 / 5 | 17 / 4 | 37 / 5 | 120 / 5 |
| 97 | 16 | 7 | 2 / 2 | 2 / 2 | 8 / 2 | 8 / 2 |
| 65537 | 16 | 7 | 2 / 2 | 2 / 2 | 1 / 1 | 8 / 1 |
| BLS | 16 | 7 | 2 / 2 | 2 / 2 | 1 / 1 | 1 / 1 |
| 97 | 32 | 5 | 5 / 5 | 4 / 4 | 18 / 5 | 27 / 4 |
| 65537 | 32 | 5 | 2 / 2 | 12 / 2 | 6 / 1 | 6 / 1 |
| BLS | 32 | 5 | 2 / 2 | 2 / 2 | 1 / 1 | 1 / 1 |

No merged maximum improves on degree zero in this slice. For example, at 97 with 16 sites, $t=7$ and $\ell=1$, the probe obtains two distinct products with different cofactors. In ascending coefficient order take $D=(0,96,0,0,1)$ and $R=(2,8,0,96,72,8,75,17,1)$. The centre $R/D$ with zero assigned at $1$, in order of powers of $5^6\bmod97$, is $(0,0,0,33,0,64,3,0,59,0,84,0,0,72,34,35)$. The code verifies the divisibility, degree and agreement counts of the winning class at every cell.

## Reproduction

~~~sh
python3 -B scripts/probes/probe_moving_cofactor.py
python3 -B scripts/probes/probe_opposite_jet_split.py
python3 -B scripts/probes/probe_joint_jet_profiles.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MovingCofactorLift.lean
~~~

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/MovingCofactorLift.lean) proves the general conditional lift, degree and agreement claims, injectivity, the scalar two-jet cancellation, the cumulative summation inequality, budget implications and target arithmetic. The spherical and weighted estimates are written proofs with exact rational comparisons in the probe. They depend on the two previously checked lattice exclusions.


To verify both imported BLS exclusions separately, run the full
[quotient replay](quotient-escape.md#verification). Its BLS profile
and derivative searches visited 5,426,738 and 29,748,996 nodes respectively
in this replay.
