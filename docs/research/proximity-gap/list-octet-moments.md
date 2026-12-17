# Why the 512 labels can be counted in halves

## A second scale at eighth rate

The [reserved-fibre construction](list-uniform-anchor.md) occupies
33 fibres of size $2^{22}$ and almost one further fibre. Divide each
of those fibres in two. Now there are 512 labels and the target is
68 fibres of size $r=2^{21}$. The obvious attempt at a more flexible
construction is to prescribe the leading coefficients of a monic
polynomial on those labels, then vary the set of 68 roots. Does the
freedom to break up the old fibres pay for the extra agreement?

Here is a uniform negative answer for **four prescribed power sums**.
It extends to a class of words where different messages may miss
different sites in every one of the 68 fibres. The proof never has
to list those error locations.

Write $\mu_m$ for the $m$th roots of unity in the prime field.
Assume $512\mid p-1$ and $p>2^{254}$. For any $0\le l\le68$
and prescribed $P_1,P_2,P_3,P_4$, the number of sets
$T\subseteq\mu_{512}$ of size $l$ with
$\sum_{y\in T}y^j=P_j$ for $1\le j\le4$ is at most
$$
 M=\left\lfloor 2\cdot\frac{11}{10}\cdot 5^{34}
       \left(\frac{17}{10}\right)^{32}\left(\frac{626}{625}\right)^{64}
       \right\rfloor
  =33589576464484983603386903718583.                     \tag{1}
$$
A refinement below gives
$M'=16794788232242491803203531620447$ in place of $M$.
Even **$2^{23}$ different tuples**, each with one specified size,
give fewer than $0.915B$ sets at every eligible prize prime,
where $B=\lfloor p/2^{128}\rfloor$. This last numerical comparison
uses $p\ge p_{\mathrm{BLS}}$, so
$B\ge154095187621958656428822154526901524485$.

The crucial distinction is between recovering the whole set from
the four sums and recovering it after seeing just one of two halves.
A congruence on the full grid can be very weak. After halving the
grid the same prime has twice the exponent in the lower bound on
a squared length. This is enough to determine one half from the
other with at most two choices, once we separate out full cosets
of order eight. Either half works. So we can charge the geometric
mean of the two counts. There is still a large loss if we count
the two halves without any condition. The fourth powers tell us
exactly what to condition on.

The norm estimate itself is familiar in this project. See
[low-degree centres](low-degree-center-list-rigidity.md) and
[power descent](list-power-descent.md). The step developed here
is to use the same fourth moment twice, first to constrain each
conditional reconstruction and then to price the shared data in
the two counts. No historical priority is asserted.

## 1. A congruence buys separation

Let $D$ be a power of two, $\zeta$ have order $2D$, and $v$ be a
nonzero integer vector of length $D$. If $V=\sum_i v_i X^i$
vanishes modulo $p$ at $s$ distinct odd powers of $\zeta$, then
$$
                     \|v\|^2\ge p^{2s/D}.                   \tag{2}
$$
Indeed multiplication by $V$ modulo $X^D+1$ has nonzero integer
determinant by irreducibility over the rationals. The reduction
modulo $p$ has nullity at least $s$ by evaluation at distinct
roots. Thus $p^s$ divides the determinant, for instance by Smith
normal form. All columns are signed permutations of $v$, giving
(2) by Hadamard's inequality.

For $(D,s)=(128,2),(64,1),(32,1)$ this gives squared separation
greater than 244 for distinct vectors with common evaluations,
since $244^{32}<2^{254}$. If $m$ such vectors have squared norms
at most $R$, summing pairwise distances gives
$$
      244m(m-1)\le 2m\sum_i\|v_i\|^2-2\|\sum_i v_i\|^2
                   \le 2m^2 R .
$$
In particular $R=68$ permits at most two, $R=120$ at most 61,
and $R=60$ at most one.

## 2. What can be lost on one half?

Remove all complete cosets of $\mu_8$ in $T$. Call them octets.
Each contributes zero to all four sums. If $j$ octets are removed,
the remaining set has size $m=l-8j$. Split it between the two
cosets of $\mu_{256}$. Each octet lies entirely on one side.

**Claim.** Given either remaining half, there are at most two
possibilities for the other, with no need to know its size.

Scale the unknown half to $\mu_{256}$, scaling the prescribed
remaining moments accordingly. In each antipodal pair record
the difference of the two membership bits, choosing the first
128 consecutive powers of a generator as representatives.
Moments one and three are evaluations of this signed vector at
the generator and its cube. Its squared norm is at most 68.
Section 1 gives at most two vectors.

Fix one. All singletons and their orientations are now known.
The other selected points are pairs $\{x,-x\}$. Subtract the
singletons and divide the second and fourth sums by two. This
prescribes the first two sums of the corresponding subset of
$\mu_{128}$ under squaring. There are at most 34 such labels.
Its signed vector on 64 antipodal pairs is unique by (2), since
two vectors of squared norm at most 34 have squared distance at
most 136. Repeat once more. At most 17 labels on $\mu_{64}$
remain with prescribed first sum, again giving a unique signed
vector. Any further complete pair would be a complete octet in
the original set. Those have already been removed. This proves
the claim.

## 3. The common information in the two counts

Fix a primitive 512th root $\xi$. For $0\le i<64$ take the
octet $\xi^i\mu_8$. Its fourth powers are $\xi^{4i}$ and
$-\xi^{4i}$, four times each. Let $b_i$ be the difference
of the two selected populations. Removing full octets left
$b$ unchanged. Hence
$$
 |b_i|\le4,\qquad \sum_i|b_i|\le68,\qquad
 \sum_i b_i(\xi^4)^i=P_4 .
$$
Distinct possible $b$ have squared separation greater than 244
by (2). Write
$$
 F_j(z)=\sum_{\substack{0\le u,v\le4\\ u-v=j}}
                   \binom4u\binom4v z^{u+v}.
$$
For fixed $b$ let $A_i$ count unrestricted subsets of the first
half of size $i$ with the prescribed block differences there.
Let $C_i$ be the corresponding counts on the other half. These
counts may include full octets. The claim in §2 applies to the
actual remaining sets, so there are at most
$2\min(A_i,C_{m-i})\le2\sqrt{A_i C_{m-i}}$ of them at that split.
For $z>0$ Cauchy–Schwarz gives
$$
 \sum_{i=0}^m 2\sqrt{A_i C_{m-i}}
 \le 2z^{-m/2}\sqrt{\Big(\sum_i A_i z^i\Big)
                             \Big(\sum_i C_i z^i\Big)}
 = 2z^{-m/2}\prod_{i=0}^{63} F_{b_i}(z)^{1/2},
$$
where both sums on the right include all sizes.

At $z=1/5$, put $q=81/100$. Directly,
$$
 F_j(z)\le\frac{17}{10}q^{2j^2}.
$$
For $j=0,1,2,3,4$ the five values have numerators
$663526,390520,103900,13000,625$ over $390625$, and $F_{-j}=F_j$.
Thus it remains to bound a single sum of positive weights.

## 4. Paying for the fourth moment

We show that over distinct possible vectors,
$$
                       \sum_b q^{\|b\|^2}<11/10.             \tag{3}
$$
The vectors of energy at most 120 contribute at most $1+61q^{61}$
by §1. For the others, delete coordinates in order of decreasing
absolute value, breaking ties by index, until the remaining energy
is at most 120. Record the deleted coordinates and their signed
values. For any fixed record the remaining vectors are still
separated and have at most 61 possibilities.

At most ten deletions are needed. After ten the largest remaining
magnitude $a$ bounds the remaining energy by $a(68-10a)\le120$.
At every deletion the largest magnitude must be at least two,
since the remaining energy exceeds 120 and the absolute sum is
at most 68. If a fifth deletion is needed, the remaining absolute
sum just before it is at most 60, forcing magnitude at least three.
The same applies at later steps. Hence for a record of length
$u\ge5$ **all** deleted magnitudes were at least three.

Immediately before the last deletion the energy was at least 121.
The weight is therefore at most $q^{121}$ times the weights of all
deleted coordinates except the last. For summing records of given
support we may instead omit any one fixed coordinate of that
support. The last deletion has smallest magnitude, hence largest
weight, so this replacement only raises the bound. This avoids
a factor for the choice of the last coordinate.

For $1\le u\le4$ the omitted value has at most six choices and
each other coordinate contributes at most
$2(q^4+q^9+q^{16})<5/4$. For $5\le u\le10$ use four choices and
$2(q^9+q^{16})<37/100$. The resulting record count with weights is
$$
 \sum_{u=1}^4\binom{64}u 6(5/4)^{u-1}
 +\sum_{u=5}^{10}\binom{64}u 4(37/100)^{u-1}<160000000.
$$
Now $1+61(q^{61}+160000000 q^{121})<11/10$, proving (3).

Finally the $j$ removed octets have at most $\binom{64}j$ choices.
Summing the factor $z^{-m/2}=z^{-l/2}z^{4j}$ gives at most
$5^{34}(1+5^{-4})^{64}$. Together with (3) and §3 this gives (1).

### The two-fold ambiguity is confined to one end of the count

If each remaining half has at most 61 elements, the two possible
first signed vectors in §2 would have squared distance at most
$4\cdot61=244$. So both conditional reconstructions are unique.
We can remove the factor two from the calculation for these splits.
In any other split the larger half has at least 62 elements, so
no octet was removed and the smaller half has size at most six.
Choose its side and its members, then use at most two completions.
This gives the stronger bound
$$
     M'=\lfloor M/2\rfloor+4\sum_{i=0}^6\binom{256}i
       =16794788232242491803203531620447 .
$$
The exact product $2^{23}M'=140884894923295224680287570979534667776$
is less than $0.915$ times the minimum prize budget.

## 5. A rotation of the received word can expose the four sums

Now assume $2^{30}\mid p-1$. Use length $512r=2^{30}$, dimension $64r$,
target $68r$ and $Y=X^r$. Normalize the smooth coset to the group.
For each message fix any one witnessing set of 68 labels of $Y$.
Suppose that on those fibres it has at most $s$ joint disagreements
with the received word in total. The locations of
these sites and the labels may depend on the message.

Here is a sufficient hypothesis on the word. At positive width
let $w$ be one fixed scalar coordinate or linear combination of
the received coordinates. Suppose that for $L\ge1$ rotations
$\zeta_j\in\mu_r$, polynomials $C_j$ of degree at most $c$,
and some monic $A$ of degree $68r+c$, one has
$$
             \sum_{j=1}^L C_j(x)w(\zeta_j x)=A(x)
$$
outside at most $e$ sites of the domain. Assume
$$
                      c+Ls+e<r.                            \tag{4}
$$
Then **at most $M'$ distinct messages** can have the stated selectors.
This bound does not require any compensating hits outside them.
One may take the union over $2^{23}$ such tests for the same word
and still stay below the smallest sponsor budget. The selectors can
overlap in arbitrary ways.

With $L=1$, this includes rational words with numerator of degree
$68r+c$ and denominator of degree at most $c$, allowing corrupted
sites. With $c=e=0$ and $L=2$ the word may be the sum of a monic
even polynomial of degree $68r$ and a completely arbitrary odd
function on the grid. Averaging opposite rotations allows up to
$1048575$ selected misses per message. The word need not have
a low-degree interpolant. At larger width the rest of the received
coordinates are unrestricted.

### Comparing two error patterns

Use $f$ also for the corresponding scalar projection of a message,
and set
$$
   D_f=A-\sum_j C_j(X) f(\zeta_j X),\qquad a=Ls+e .
$$
Every $D_f$ is monic of degree $68r+c$. Two of them differ by a
polynomial of degree below $64r+c$. On the selected fibres $S_f$
all but $a_f\le a$ physical sites are zeros of $D_f$, because
each rotation preserves each fibre. Write
$$
 D_f=L_{S_f}(Y)U_f/V_f,\qquad L_S(Y)=\prod_{y\in S}(Y-y).
$$
Here $V_f$ is the monic vanisher of the $a_f$ exceptions and
$U_f$ is monic of degree $c+a_f$. We may use all sites where
$D_f$ is nonzero within these fibres as the exceptions.

For two messages abbreviate $P=L_{S_f}(Y)$, $Q=L_{S_g}(Y)$,
$u=U_fV_g$, $v=U_gV_f$, and $m=c+a_f+a_g<2r$.
Then
$$
         E=uP-vQ=(D_f-D_g)V_f V_g,\qquad \deg E<64r+m .
$$
For any rotation $\sigma:X\mapsto\zeta X$ with $\zeta^r=1$,
both $P,Q$ stay fixed. Thus
$$
      (u^\sigma v-u v^\sigma)P= E^\sigma v-E v^\sigma .
$$
The right side has degree below $64r+2m\le68r$. The left side
is divisible by a polynomial of degree $68r$. It vanishes.
This proves invariance of $u/v$, hence of $D_f/D_g$, under
every rotation. This comparison is why the exceptional locations
do not incur a factor counting their choices.

### The part that survives every rotation

Extract every complete physical fibre from $D_f$ and write
$$
                D_f=H_f(X)L_{T_f}(Y).
$$
Beyond the guaranteed $68r-a_f$ distinct zeros in the selector
there are only $c+a_f<r$ further roots, counting multiplicity
over the algebraic closure. This precludes repeated complete
fibres, any complete fibre outside the selector, and a zero at
the origin of order at least $r$. Thus $T_f\subseteq S_f$,
and $H_f$ has no complete nonzero orbit of roots, even over the
algebraic closure.

The ratio $H_f/H_g$ is invariant under the same rotations.
After cancellation, any nonzero finite zero or pole would force
a complete orbit. An order at zero must be a multiple of $r$ by
invariance of the leading Laurent term. Its absolute value is
below $r$. The ratio is constant and monicity gives $H_f=H_g$.
So all $T_f$ have the same size $l\le68$. If two of their monic
locators differ in degree $i$ at the top of the difference, then
$$
              (68-l)r+c+ir <64r+c,\qquad i+4<l .
$$
The first four coefficients below the leading term therefore
coincide. Newton's identities fix the four power sums. For $l\le4$
the locators must already be equal.

Finally equal locators give equal $D_f$. A common $D_f$ would
vanish on at least $r|S_f\cup S_g|-2a$ physical sites. Hence
$r|S_f\cup S_g|\le68r+c+2a<70r$ and the selectors share at
least 67 labels. The original messages agree jointly on at least
$67r-2s>64r$ sites and are identical by interpolation. This final
argument also proves injectivity when the scalar projection alone
would merge messages. Applying the refinement of (1) proves the assertion.

In fact the global identity was only a sufficient condition.
For a fixed choice of $A,C_j,\zeta_j$ the argument works whenever
$c+a_f<r$ for every message, counting the actual nonzeros of $D_f$
on the selector, and the original numbers $s_f$ of joint misses
satisfy $2s_f<3r$. Then $c+a_f+a_g<2r$ and
$67r-s_f-s_g>64r$ as needed. This can capture cancellations and
words that have been changed off all the selected fibres.

Another consequence uses no rotation identity at all. For any
word, two distinct messages cannot use the *same* selector with
at most $2r$ misses each, since that would give at least $64r$
common hits. Thus if more than $B$ messages admit such selectors,
**every** choice of them takes more than $2^{23}$ distinct values
of the four sums on the selected labels. This conclusion is
about the original selectors, even if they have no complete fibres.

## 6. What remains

This is a bound on a family at the proposed eighth-rate threshold.
It does not assume the selectors come from unions of 33 pairs of
labels. It does assume a rotation identity and concentrated hits.
Here is an obstruction even with perfect selectors. Put
$W_0(Y)=(Y^4-1)Y^{64}$ and choose $\beta\in\mu_8\setminus\mu_4$.
Change $W_0$ by adding one on the fibre $Y=\beta$. For each
eight-element subset $J\subseteq\mu_{64}\setminus\{1\}$ use
$$
        f_J=(Y^4-1)\left(Y^{64}-\prod_{u\in J}(Y^8-u)\right).
$$
The degree is at most $60r$ by leading cancellation. The four
labels in $\mu_4$ and the 64 with $Y^8\in J$ are unchanged hits.
This gives $\binom{63}{8}=3872894697$ distinct messages.

No global identity of §5 satisfying (4) is possible on this word.
All the allowed rotations preserve it, so for $C=\sum C_j$ we
would have $A=C W_0$ at $511r-e>68r+c$ sites and hence identically.
Monicity forces $C\ne0$. On the changed fibre $C$ must then have
at least $r-e>c$ roots. This contradiction persists for any
nonzero scalar projection, by rescaling $C$. The more local
criterion above still applies to this example, since the change
avoided the selectors. It refutes only the inference to a **global**
identity from the existence of many complete selectors.

Also, $68r$ arbitrary hits do not imply that a selector of 68
fibres misses fewer than $r$ sites. A uniform bound would need
to handle lists avoiding these tests. A [comparison under a single
rotation](list-rotation-boundary.md) also covers some messages
whose best 68 fibres miss more than $2r$ sites.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListOctetMoments.lean)
checks separation from the dyadic determinant bound, the centroid
inequality, the two-sided sum inequality, the deletion thresholds,
the local prices, the $2^{22}M$ comparison and the $2^{23}$ budget
cut using a coarse upper bound on the exceptional splits. It also
checks the polynomial identity forcing rotation invariance and the
last two degree comparisons.
The combinatorial decomposition, reconstruction on a half,
weighted record argument, exact refinement to $M'$, common factor
extraction and assembly
into the list theorem are written proofs.

The [exact replay](../../../scripts/probes/probe_list_octet_moments.py)
enumerates all 256 subsets of an octet, checks the bounds using
rational arithmetic, and exhausts both possible halves of a 32-label
grid at the BLS scalar prime. On 512 labels it checks 512 sampled
decompositions, including inserted complete octets, and the four
Newton identities. The finite examples do not exhaust the production
sets or primes.
