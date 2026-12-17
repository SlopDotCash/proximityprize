# Why a cyclic set of poles forces a tree

## Two different kinds of information at a pole

The [quarter-rate list](new-quotient.md) has a surprising feature. Its
messages come from subsets of a circle, but the rule for choosing the
subsets is a binary tree. One root can be exchanged for two. Repeating
the exchange preserves three values of a polynomial, up to a phase.
An enormous list comes from making many of these choices simultaneously.

There is an inverse question. If we could prescribe the three values
directly, how many trees could we pool? And why should the answer have
anything to do with binary branching? The [cubic inverse](cubic-inverse.md)
answers the first question in characteristic zero. I looked for the
structure that would remain if all three were replaced by an arbitrary
cycle of poles.

Here is the rule. **Follow the powers of two on the poles until the
first return up to inversion. The length of that orbit determines the
branching.** For example, orders 3, 5, 7 and 9 give signed branch factors
$-2,-4,+8,-8$. Even if one allows all possible exchanges and all path
vectors at the start, equality on the full cycle singles out one vector.
Allowing repeated values at a nontrivial odd-order pole is even more
restrictive. Its logarithmic derivative recovers the whole set at fixed size.

The change of viewpoint was to look at the two circles simultaneously.
Every factor on the grid can be pulled back to the outermost dyadic
layer, at the cost of moving the sample on the other circle. The orbit
length measures exactly how many layers can still be distinguished after
this pullback. This converts a decoding question into a classical
independence problem for roots of unity. At a derivative the pullback
becomes a sum of permutations, and reduction modulo two gives a short
independent proof.

The contribution relative to the earlier notes is the arbitrary-order
converse, its compatibility with additional coefficients, and the
application of a residue-field calculation to repeated poles. The
underlying cyclotomic identities and independence theorems are classical.
I make no claim of historical priority. These are written proofs over
characteristic zero. Section 6 gives both a prime-field consequence and
a counterexample to an unconditional transfer. No first-failure integer
for the grand list problem follows from this classification.

## 1. The exact inverse for an odd cycle

Let $N=2^d$, $d\ge1$, let $\zeta$ have order $N$, and put
$L_T(Y)=\prod_{j\in T}(Y-\zeta^j)$ for a set of nonzero residues modulo
$N$. Use the complex numbers for absolute values. Fix an odd integer
$m>1$ and put
$$
 r=\min\{i>0:2^i\equiv\pm1\bmod m\},\qquad
 b=2^r,\qquad b\equiv\epsilon\bmod m,\quad\epsilon\in\{1,-1\}.
$$
For integer weights $w(j)$ on the nonzero residues define
$$
 f(j)=\epsilon b j\bmod N,\qquad
 V(j)=w(j)+V(f(j)),\qquad V(0)=0.
$$
Each step strictly increases the 2-adic valuation until reaching zero.
The leaves are the residues of valuation below $r$. If $r\ge d$ every
node is a leaf.

**Theorem 1.** The following conditions are equivalent.

1. For every $Y\in\mu_m$, the product
   $\prod_{j\ne0}|Y-\zeta^j|^{w(j)}$ equals one.
2. $V(j)=0$ on all leaves.

This works for general signed divisors, without fixing a cardinality.

**Expansion.** Every internal vertex $j$ has $b$ children. Their factors
multiply to $Y^b-\zeta^{\epsilon j}$. At the samples this equals
$Y-\zeta^j$ for positive sign, and $-(Y-\zeta^j)/(Y\zeta^j)$ for
negative sign. Expanding each internal node, starting at the roots,
leaves the exponents $V$ on the leaves. This proves sufficiency.

**Lifting.** For necessity, let $0\le a<\min(r,d)$ and choose
$e_a=2^{-a}\bmod m$. If $u$ is odd, then at our samples
$$
 Y-\zeta^{2^a u}=
 \prod_{v\equiv u\bmod N/2^a}(Y^{e_a}-\zeta^v),
$$
where $v$ ranges modulo $N$. All such $v$ are odd. Set
$W_{a,v}=V(2^a v)$ on these layers and all odd $v$. Define
$$
 P(z,Y)=\prod_{a,v}|1-z^vY^{-e_a}|^{W_{a,v}}
 \quad (z,Y)\in\mu_N\times\mu_m,\quad (z,Y)\ne(1,1).
$$
All factors are nonzero by coprimality. We have $P(\zeta,Y)=1$ for
every $Y$. Square the identity to make it algebraic. By the Chinese
remainder theorem, the cyclotomic automorphisms can send $\zeta$ to any
primitive $N$th root while fixing $\mu_m$. They commute with complex
conjugation, so $P(z,Y)=1$ at every such $z$.

**Completing the samples.** The odd exponents give
$$
 P(z,Y)P(-z,Y)=P(z^2,Y^2)
$$
whenever all three expressions are defined. At any dyadic order at
least four, the two signs have the same order. Squaring permutes
$\mu_m$, so descent proves the equality at every $z\ne1$. In particular
$P(-1,1)=2^{\sum W}=1$ and the total weight is zero.

The omitted line $z=1$ matters. For $Y\ne1$, put $H(Y)=P(1,Y)$.
The same identity now says $H(Y)=H(Y^2)$. Multiplying over the first
$r$ powers of squaring gives
$$
 H(Y)^r=\prod_{a,v}
 \left(\prod_{i=0}^{r-1}|1-Y^{-e_a2^i}|\right)^{W_{a,v}}=1.
$$
The inner product is independent of $a$ because a shift through $r$
positions only changes exponents by a possible sign. This argument works
also at nonprimitive $Y$. Positivity gives $H(Y)=1$.

**Independence.** Take $\eta$ of order $Nm$ with $\eta^m=\zeta$ and
write $\omega=\eta^N$. Place the weight $W_{a,v}$ at each of the two
residues
$$
 \pm(mv-Ne_a)\pmod{Nm}.
$$
All are units. Different pairs $(a,v)$ give disjoint sign pairs. Indeed,
reduction modulo $m$ first identifies $a$ by minimality of $r$, then
fixes the sign since $m>2$ is odd. Reduction modulo $N$ identifies $v$.
Put zero at the remaining units. These integers $c_j$ are symmetric,
sum to zero and satisfy, for every nontrivial $Nm$th root $\xi=\eta^t$,
$$
 \prod_j(1-\xi^j)^{c_j}
 =P(\zeta^t,\omega^t)^2=1.
$$
The [Franz independence lemma, Theorem 3.2 in Jiajun Wang's paper](https://msp.org/agt/2006/6-3/agt-v6-n3-p19-s.pdf#page=8)
gives $c_j=0$ for every unit. Thus every leaf weight is zero. This is
why checking only primitive roots in the independence step would leave
a gap.

## 2. Phases, constant coefficients and maximal cycles

For equal-size $T,U$ use $w=1_T-1_U$. Put
$D=\sum_{j\ \mathrm{internal}}V(j)$ and
$S=\sum_{j\ \mathrm{internal}}jV(j)$ modulo $N$ for the second sum.
When all leaf weights vanish, summing $w=V-V\circ f$ gives
$0=(1-b)D$. The expansion has ratio one for positive sign and
$(-Y)^D\zeta^S$ for negative sign. Thus **equality modulo $Y^m-1$ is
equivalent to equality of path counts and, for negative sign, equality
of phases**.

Furthermore, the child indices of $j$ sum to $\epsilon j+N/2$ modulo
$N$. Consequently $\sum j w(j)=(1-\epsilon)S-(N/2)D$ modulo $N$.
The two constant terms agree automatically. The very same expansion
therefore proves equality modulo
$$
 Y(Y^{b-\epsilon}-1).
$$
For a denominator whose period is only a proper divisor of
$b-\epsilon$, the rest of that maximal cycle comes for free. These
last implications from a fixed signature are polynomial identities
that also work over split prime fields. For example, one may work in
the quotient by $Y^{b-\epsilon}-1$ and expand the two locators separately,
using only the units $Y$ and $\zeta$ in the phase calculation.


## 3. What an even part and extra coefficients buy

Let $q$ be a power of two dividing $N$. Assume the sets avoid $\mu_q$
and their locators agree on $\mu_{qm}$. If $q\ge2$, apply Theorem 1 at
$Y$ and $-Y$ for $Y\in\mu_m$. Both $w$ and the shift $w'(j)=w(j+N/2)$
have vanishing leaf sums. Here we extend $w$ by zero at zero, and
$w(N/2)=0$ as well.

The function $g=w-w'$ is antisymmetric across antipodes. Its path sums
vanish on the leaves. Any two antipodes other than the pair containing
zero have the same valuation and the same parent. Whenever their two
path sums vanish, we get $g(j)=g(j+N/2)$, hence both are zero and
their parent's path sum also vanishes. Process successive valuations
from the leaves upward. Every internal node has children at a smaller
valuation and those children come in antipodal pairs. This proves
$g=0$, including the already known exceptional pair. Thus $w$ is
constant on antipodal pairs. The ratio of locators descends to a rational
function in $Y^2$ with the same property on $\mu_{qm/2}$ and grid of
order $N/2$. Iteration gives invariance under $\mu_q$.

Now assume equality modulo $Y^s(Y^{qm}-1)$, $s\ge0$, and also equality
of the first $\ell$ coefficients below the monic term at fixed size
$t$. Put $D$ equal to the smallest power of two strictly greater than
$\max(\ell,s-1)$ and $Q=\max(q,D)$. By Newton's identities the first
$\ell$ positive moments agree. When $s>0$, apply the same argument to
the normalized reciprocals to obtain equality of the first $s-1$
negative moments. In characteristic zero either type gives both by
complex conjugation. For each $2^i<D$ in the moment range, Galois
conjugation kills the Fourier coefficients at every frequency of
valuation $i$. Hence the difference is invariant under $\mu_D$, or
is identically zero if $D\ge N$ since its mean vanishes. The two
invariances together give invariance under $\mu_Q$ when $Q<N$.

Within a common class remove the intersection $C$ of all sets. On a
$Q$-fibre, any change in membership forces a switch from empty to full
or conversely. Thus every member has the form
$$
 T=C\ \sqcup\ \{x\in\mu_N:x^Q\in T'\},
 \qquad T'\subset\mu_{N/Q}\setminus\{1\}.
$$
The exceptional fibre contains forbidden sites, so it cannot be full.
Cancelling $L_C$ at the samples and using surjectivity of the $Q$th
power map from $\mu_{qm}$ onto $\mu_m$ proves that the locators of
$T'$ agree on $\mu_m$. Theorem 1 applies on this smaller grid.

**Consequence for the four rates.** Consider the familiar lift with
$Nh=n=2^{30}$, common factor of degree $h-1$, and the degree allowance
$t\le k/h+qm+s+\ell$. Count only the guaranteed $th+h-1$ hits.
Write $h'=Qh$, $N'=N/Q$ and $t'=|T'|$. Since $s\le Q$ and
$\ell\le Q-1$,
$$
 t'\le k/h'+m+2-1/Q,\qquad
 th+h-1\le k+(m+2)h'-1 .
$$
If $b\ge N'$ the remaining path choice is unique. For $N'/b\le128$
the internal-node antichain bound is at most $\binom{127}{63}$.
Otherwise $N'\ge256b$, so $k/h'$ is an integer at all four rates.
Consequently $t'\le k/h'+m+1\le k/h'+b+2$. Since $m\le b+1$, the
[three counts for a single path vector](new-quotient-limits.md#sponsor-arithmetic)
exclude a strict improvement at the BLS budget over the respective
surpluses $3\cdot2^{22}-1$, $5\cdot2^{21}-1$, $2^{23}-1$ and
$2^{22}-1$. The reduction here allows many initial path vectors,
a dyadic part in the period, and simultaneous extra leading and
trailing coefficients. It applies to identities obtained in
characteristic zero. Accidental modular agreements and extra physical
hits are separate issues.

## 4. A derivative reads binary digits

Fix $\omega$ of odd order $m>1$. Suppose equal-size sets have equal
logarithmic derivatives at $\omega$. Then the sets coincide. In
particular a repeated nontrivial odd-order pole forbids any exchange.
The restriction to sets matters.

Write $c_y(x)=(y+x)/(y-x)$. The hypothesis gives
$\sum_j w(j)c_\omega(\zeta^j)=0$ by subtracting the sizes.
Summing $c_y$ over the $b$ children of an internal node gives
$\epsilon b\,c_y(\zeta^j)$ at $y=\omega$, by logarithmically
differentiating the child product **before** evaluation.
Thus a leaf $i$ now reads
$$
 D(i)=\sum_{a\ge0,\ f^a(i)\ne0}(\epsilon/b)^a w(f^a(i)).
$$
Lift $\zeta^{2^a u}$ to all its $2^a$ preimages as in Section 1.
The same sum formula replaces its $c$-value by the average of
$c_{\omega^{e_a}}(\zeta^v)$ over those odd lifts. These final
quantities are a common nonzero scalar times cotangents at
$\pi(mv-Ne_a)/(Nm)$, with compatible primitive roots of unity.
All the indices are units, distinct up to sign. They are linearly
independent over the rationals by
[Okada's theorem for order zero derivatives, stated as Theorem 19](https://arxiv.org/pdf/2212.00366#page=6).
One can complete the subset of indices to a set of representatives.
Therefore every $D(i)$ is zero. Multiply by the largest power of $b$
in its denominator and reduce modulo $b$. The last digit must vanish
since it lies in $\{-1,0,1\}$. Repeating gives every digit, and every
node lies on at least one path.

### An elementary substitute on one layer

For the cubic case only one layer occurs. Here is a direct proof for
arbitrary odd $m>1$ of the independence of the values
$c_\omega(\zeta^j)$ with $j$ odd. It also illustrates what a proof
using one reduction has to retain.

Assume an integral relation with coefficients $a_j$. For $N\ge4$,
subtract its conjugate under $\zeta\mapsto-\zeta$, fixing $\omega$.
Expand the rational functions using the finite geometric series with
denominator $1-\omega^{-N}$. After removing a common nonzero scalar,
$$
 \sum_{u\ \mathrm{odd}\bmod N}\omega^{-u}
 \sum_{j\ \mathrm{odd}\bmod N}a_j\zeta^{uj}=0,
 \qquad 1\le u<N .
$$
The powers $1,\zeta,\ldots,\zeta^{N/2-1}$ are a basis over
$\mathbb Q(\omega)$ by coprimality of the conductors. On the odd part
take the vector $a_j-a_{j+N/2}$ for $1\le j<N/2$ odd.
Multiplication of the indices by $u$ acts by commuting signed
permutation matrices $T_u$ of order dividing $N$. Its annihilating
matrix is $\sum_u\omega^{-u}T_u$.

Reduce the **matrix** at any prime over two. The reduced $\omega$
still has order $m$ because the $m$th roots remain distinct in
characteristic two, as seen from the derivative of $X^m-1$. Raising
the matrix to the $N$th power gives the scalar
$(\sum_u\omega^{-u})^N$ times the identity. The geometric sum is
nonzero. Hence the determinant is nonzero before reduction as well.
We conclude $a_j=a_{j+N/2}$. Pair the two equal terms, replace
$(\zeta,\omega)$ by $(\zeta^2,\omega^2)$, and induct on $N$, ending
with the single nonzero value $c_\omega(-1)$. For several lifted
layers the evaluation points differ and the cited independence
theorem handles them jointly.

## 5. Removing just one pole

At $m=7$, take $N=32$ and indices $j=2^a v$ with $0\le a<3$ and
$v$ odd. Separate these into two sets according to
$v\bmod8\in\{\pm1\}$ or $\{\pm3\}$. Each has fourteen elements. The
locators, up to interchanging them, are
$$
 \prod_{j=1,2,4}(Y^{4j}\pm\sqrt2\,Y^{2j}+1).
$$
Indeed, on each layer the two primitive eighth roots are inverse to
one another. The two products have constant one and agree at every
primitive seventh root. To see this, divide each factor by $Y^{2j}$.
The three traces $Y^{2j}+Y^{-2j}$ are the roots of
$X^3+X^2-2X-1$, by summing the seven powers of $Y$. This polynomial
takes the same value at $\sqrt2$ and $-\sqrt2$. At one the products
are $(2\pm\sqrt2)^3$ and differ. The path vectors differ already on
the leaves. Omitting one sample really can permit pooling.


## 6. Reduction at a single prime

For an elementary positive result let $p\equiv1\bmod N$ and
$|T|=|U|=t$. Suppose that the constant terms and the remainders
modulo $Y^m-1$ agree over the prime field. The conclusions in Section 2
hold if $N\ge4$ and $p>2^{(t+1)N/4}$. Indeed a nonzero coefficient
difference over the integers of the cyclotomic field has absolute norm
at most $2^{(t+1)N/2}$ by bounding each product by its coefficient
one-norm. The identity for the inverse set is
$L_{-T}(Y)=Y^t L_T(1/Y)/L_T(0)$. Thus each coefficient difference
vanishes at two different reduced dyadic generators, related by
inversion. Its norm is divisible by $p^2$, since multiplication on the
integral power basis has at least two zero rows after diagonalization
modulo $p$. The size inequality forces equality before reduction.

Here is a counterexample without the size inequality. Work over
$\mathbb F_{97}$ with $N=32$, $\zeta=28$, $m=5$ and
$$
 T=\{1,2,7,11,17,20,22\},\qquad
 U=\{10,12,15,21,25,30,31\}.
$$
Both locators have constant one and remainder
$51+85Y+51Y^2+62Y^3+62Y^4$ modulo $Y^5-1$.
Their path vectors differ for $f(j)=-4j$. The one-prime test has
lost information supplied by the other conjugates.

This pushed the investigation toward a different principle. A prime
may lose some relations, but can one show that it loses none whose
**cost in selected sites** is small? At the BLS prime that principle
works on a 256-point quotient, with a different set of poles. See the
[prime-field result and its exact scope](list-bls-chords.md).

## Verification

The [integer probe](../../../scripts/probes/probe_list_cyclic_inverse.py)
compares the two partitions by exact cyclic remainder and by signature
at every period below $N$ with nontrivial odd part, for $N=4,8,16$.
It tests all subsets avoiding the common roots. It checks 283,080
subset-period pairs and both directions of the classification including
the constant term. The encoding evaluates at $B=2^{N+3}$ modulo
$B^{N/2}+1$. After reducing in the power basis, the coefficient
one-norm of each difference is at most $2^{N+1}$. This makes its
integer value strictly smaller in absolute value than the modulus,
and successively reading modulo $B$ detects every nonzero digit.
The same script checks the punctured seventh-root example and the
prime-field failure above. The probe is a finite test of the argument.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListDyadicSample.lean)
checks the dyadic operator identity, its injectivity consequence and
the geometric weight calculation in Section 4. The Franz and Okada
arguments, the Fourier step and the whole inverse theorem are written
proofs. They have not been formalized here.
