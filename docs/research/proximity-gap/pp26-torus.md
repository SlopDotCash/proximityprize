# Intersection dimensions along finite linear orbits

The dyadic ratio bound has a purely algebraic proof, with the stronger conclusion
\[
 \sum_{a=0}^{M-1}\dim_{\mathbb Q}(\zeta^a U\cap V)\le 2uw,
 \qquad u=\dim_{\mathbb Q}U,\quad w=\dim_{\mathbb Q}V.       \tag{1}
\]
Here \(M=2^v\ge4\), \(\zeta\) has order \(M\), and \(U,V\) are finite-dimensional
rational subspaces of **any** characteristic-zero field containing \(\zeta\).
In particular the number of nonzero intersections is at most \(2uw\), as in
[the dyadic gradient argument](dyadic-gradient.md#a-bound-on-ratios-of-two-rational-spaces).
There is no positivity, embedding, row scaling, or norm estimate in this proof.

The argument also gives an exact criterion for a fixed subspace to satisfy the
same normalized bound in a split representation. This criterion applies to
Reed–Solomon spaces over both named prime fields and BLS. Conversely the
unqualified constant 2 fails in finite characteristic, even in an irreducible
representation: two planes over \(\mathbb F_3\) inside \(\mathbb F_{81}\) meet under
**every** one of 16 multipliers. The correct representation-dimension bound is
sharp on this example and an infinite family containing it.

The general supermodular maximum principle, the invariant balance criterion
in both directions, and the irreducible and minimum-dimension orbit bounds are
**kernel-checked** in
[PrizeTorus.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeTorus.lean).
Their axiom sets are contained in `propext`, `Classical.choice`, `Quot.sound`.
The cyclotomic specializations, counterexample family and coding application
below are **written mathematical arguments**. The
[standalone probe](../../../scripts/probes/probe_pp26_torus.py) supplies exact
regression evidence. It does not turn its finite censuses into field-uniform
claims. No operational first-failure integer is changed.

## An algebraic maximum principle

Let a finite group \(G\) of order \(N\) act linearly on a nonzero
finite-dimensional vector space \(E\) over an arbitrary field \(F\).
There is **no restriction on the characteristic**, including whether it divides
\(N\). For a fixed subspace \(V\), define
\[
 f(U)=\sum_{g\in G}\dim_F(U\cap gV).
\]
Then
\[
 \boxed{\quad
 \max_{U\ne0}\frac{f(U)}{\dim U}
 =N\max_{\substack{W\ne0\\gW=W\ (g\in G)}}
       \frac{\dim(W\cap V)}{\dim W}.
 \quad}                                                     \tag{2}
\]
Both maxima exist. The zero ambient space has the corresponding zero inequality.

**Proof.** For any subspaces \(U,T,A\),
\[
 \dim(U\cap A)+\dim(T\cap A)
 \le \dim((U+T)\cap A)+\dim((U\cap T)\cap A).
\]
Indeed \((U\cap A)+(T\cap A)\subseteq(U+T)\cap A\), and the
intersection of the two summands is \((U\cap T)\cap A\). Thus \(f\) is
supermodular. Also \(f(gU)=f(U)\), by applying \(g^{-1}\) and reindexing
the group sum, and \(f(0)=0\).

There are only finitely many possible ratios \(f(U)/\dim U\): the numerator
is an integer in \([0,N\dim V]\) and the denominator in \([1,\dim E]\).
Choose a maximizer \(W\) of the ratio \(c\), of largest dimension among
all such maximizers. For every \(g\), supermodularity and the dimension formula
give
\[
\begin{aligned}
 c(\dim W+\dim gW)
 &=f(W)+f(gW)\\
 &\le f(W+gW)+f(W\cap gW)\\
 &\le c\bigl(\dim(W+gW)+\dim(W\cap gW)\bigr)\\
 &=c(\dim W+\dim gW).
\end{aligned}
\]
The bound for a zero intersection uses \(f(0)=0\). Equality forces
\(W+gW\) to be a maximizer, so its dimension cannot exceed \(\dim W\).
Hence \(gW\subseteq W\), and equality of dimensions gives \(gW=W\).
For invariant \(W\), each summand of \(f(W)\) is \(\dim(W\cap V)\).
This proves (2). In particular no semisimplicity theorem is needed. ∎

The Lean proof maximizes the bounded integer-valued excess
\(b f(U)-Na\dim U\), then chooses a maximizer of largest dimension.
It proves the equivalent exact test, for all nonnegative integers \(a,b\),
\[
 \begin{split}
 &b f(U)\le Na\dim U\quad\hbox{for every }U\\
 &\quad\Longleftrightarrow\quad
 b\dim(W\cap V)\le a\dim W\quad\hbox{for every invariant }W.   \tag{3}
 \end{split}
\]
This is `orbitMass_balance_iff`, not a supplied hypothesis about unknown ratios.

### Irreducible and minimum-dimension consequences

If \(E\) is irreducible of dimension \(D\), its only nonzero invariant subspace
is \(E\), so (2) gives
\[
                  \sum_g\dim(U\cap gV)\le\frac{Nuw}{D}.     \tag{4}
\]
More generally let \(d_0\) be any positive lower bound for the dimension of
every nonzero invariant subspace of \(E\). At the invariant maximizer,
\(\dim(W\cap V)\le w\) and \(\dim W\ge d_0\), so
\[
                  \sum_g\dim(U\cap gV)\le\frac{Nuw}{d_0}.   \tag{5}
\]
These are `orbitMass_irreducible` and `orbitMass_minimal_dimension`.
Consequently, for every integer \(r\ge1\), the number of \(g\) with
\(\dim(gU\cap V)\ge r\) is at most \(\lfloor Nuw/(d_0r)\rfloor\).
To match the orientation of (4), either exchange \(U,V\) or reindex by inverse.

## A second proof of the dyadic ratio bound

Put \(D=M/2\). The polynomial \(X^D+1\) is irreducible over \(\mathbb Q\):
its translate \((X+1)^D+1\) is Eisenstein at 2. All intermediate binomial
coefficients are even, as follows from \((X+1)^D=X^D+1\) in characteristic 2,
and its constant term is 2. Thus \(K=\mathbb Q(\zeta)\) has degree \(D\).

On \(K\), multiplication by \(\zeta\) is irreducible as a rational action
of the cyclic group of order \(M\). Indeed an invariant subspace containing
\(x\ne0\) contains all of \(xK=K\). Substituting \(N=M=2D\) in (4)
proves (1). This is a second self-contained proof of the original unweighted
inequality, with intersection multiplicities retained.

For the claimed arbitrary ambient extension, restrict to the finite-dimensional
rational space \(E=K(U+V)\). Every nonzero invariant subspace contains
\(xK\) for some \(x\ne0\), hence has dimension at least \(D\).
Apply (5). This also covers rational-function extensions without choosing
complex embeddings of their elements.

The constant 2 cannot be decreased uniformly. At \(M=32\), take
\[
 U=\langle1,\zeta,\zeta^2\rangle_{\mathbb Q},\qquad
 V=\langle1,\zeta^3,\zeta^6,\zeta^9\rangle_{\mathbb Q}.
\]
The twelve differences of the displayed exponent sets are distinct modulo 16.
Exactly 24 shifts have a nonzero intersection, each of dimension one.
More generally for subspaces spanned by power-basis monomials the total
intersection dimension is exactly \(2uw\), since each ordered pair of basis
indices has exactly two matching shifts modulo \(M\). For example at \(M=16\),
\(U=V=\mathbb Q(\zeta^2)\) has eight nonzero intersections of dimension four:
(1) gives the exact mass 32 whereas the original count bound only says at most 32.

**Precise gain over the prior proof.** The prior statement counts nonzero
intersections in \(K\) using positive diagonal scaling and complex projections.
The argument above replaces that analytic step, retains the full intersection
dimension, treats arbitrary ambient extensions, and identifies the exact
finite-characteristic replacement. It does not improve the universally sharp
constant 2 in the original count.

## Finite characteristic and the correct regular component

Let \(F=\mathbb F_q\), let \(\gcd(q,M)=1\), and put
\(d=\operatorname{ord}_M(q)\). The primitive component of the regular cyclic
representation is
\[
                         A=F[X]/(\Phi_M(X)).
\]
All irreducible factors of \(\Phi_M\) have degree \(d\). To see this, a
primitive root \(\xi\) has Frobenius orbit
\(\xi,\xi^q,\ldots\); the first return occurs exactly when \(q^d=1\pmod M\).
The roots are simple because the characteristic does not divide \(M\).
Thus \(A\) is a product of fields of degree \(d\), and its minimum nonzero
invariant-subspace dimension is \(d\). Equation (5) gives
\[
 \sum_{a\bmod M}\dim_F(X^aU\cap V)\le\frac{Muw}{d}.         \tag{6}
\]
The same inequality holds for finite-dimensional \(F\)-subspaces of any
field extension containing \(\xi\): each nonzero invariant subspace contains
\(xF(\xi)\). For \(F=\mathbb F_p\), use \(q=p\); changing the base field to
\(\mathbb F_{p^e}\) changes the denominator to \(\operatorname{ord}_M(p^e)\).

The **full** regular representation \(F[C_M]\) always has a one-dimensional
trivial submodule. Its minimum is 1, including in characteristic zero.
Replacing that minimum by a minimum among only nontrivial representations
would be invalid. The primitive component is essential to the rational proof.
For dyadic \(M\) in characteristic 2 the coprime hypothesis fails, so neither
the factor-degree calculation nor the field-root formulation applies.

### A sharp counterexample and an infinite family

Let
\[
 K=\mathbb F_3[z]/(z^4+z^2+2),\qquad E_0=\mathbb F_3(z^2).
\]
The factorization
\[
 (X^4+X^2+2)(X^4+2X^2+2)=X^8+1
\]
and \(\operatorname{ord}_{16}(3)=4\) prove that \(K\) is a field and \(z\)
has order 16. Also \(z^8=-1\), \(E_0=\mathbb F_9\), and
\(K=E_0\oplus zE_0\). Set
\[
                 U=\langle1,z\rangle_{\mathbb F_3},\qquad
                 V=E_0=\langle1,z^2\rangle_{\mathbb F_3}.
\]
For every even \(a\), one of \(z^a,z^{a+1}\) lies in \(E_0\) and the other
in \(zE_0\); for odd \(a\) their roles are exchanged. Hence
\(\dim(z^aU\cap V)=1\) for **all 16** exponents. The count and mass are 16,
against \(2uw=8\). The correct bound \(Muw/d=16\) is attained.

This is not a numerical extrapolation from a small field. The identity
\(v_2(3^{2^j}-1)=j+2\) for \(j\ge1\) follows from \(3^2=9\)
and repeated factorization of a difference of squares. It gives the orders
used next. For every
\(v\ge4\), put \(M=2^v\), \(d=2^{v-2}=\operatorname{ord}_M(3)\), and take
\(z\) of order \(M\) in \(\mathbb F_{3^d}\). Then
\(E_0=\mathbb F_3(z^2)=\mathbb F_{3^{d/2}}\),
\(U=\langle1,z\rangle_{\mathbb F_3}\), \(V=E_0\) give the identical parity
argument. The mass and count are \(M\), while \(2uw=2d=M/2\).
Equation (6) is again sharp. These are extension-field examples; no assertion
about the named prime fields is inferred from them.

## What survives at the explicit primes

The fields in this application are the two named benchmark fields and BLS:

| Field | Prime | \(v_2(p-1)\) | \(B=\lfloor p/2^{128}\rfloor\) |
|---|---:|---:|---:|
| P1 | 365375409332725729550921208179070755120141565953 | 36 | 1073741824 |
| P2 | 730750818665451459101842416358141509841924915201 | 30 | 2147483648 |
| BLS | 52435875175126190479447740508185965837690552500527637822603658699938581184513 | 32 | 154095187621958656428822154526901524485 |

The repository's established primality results are used; the probe separately
checks the displayed integer arithmetic and constructs elements of exact order
\(2^{30}\) by modular exponentiation. At every dyadic order \(4\le M\le2^{30}\)
the residue degree is **1** in all three fields. Equation (6) therefore gives
only the denominator 1. Enlarging the base field does not fix this.

There is a concrete obstruction even before specialization to a scalar field.
In the primitive regular algebra of dimension \(D=M/2\), choose a root
\(\xi\in\mathbb F_p\) of order \(M\) and the nonzero vector
\[
                  e_\xi(X)=\sum_{j=0}^{D-1}\xi^{-j}X^j.
\]
Since \(\xi^D=-1\), direct multiplication modulo \(X^D+1\) gives
\(Xe_\xi=\xi e_\xi\). The line \(U=V=\mathbb F_p e_\xi\) meets all its
\(M\) translates. In the scalar field itself, \(U=V=\mathbb F_p\) is an
even simpler counterexample. One cannot apply the rational constant 2 to
arbitrary reduced scalar spans at either named prime.

### A design of monomially modulated code spaces

The exact criterion (3) remains useful when the ambient representation splits.
Let \(p\) be any prime with \(n\mid p-1\), let \(\xi\) have order \(n\),
and let \(S\) be **any** \(t\)-subset of a multiplicative coset of \(\mu_n\).
Fix \(1\le k\le t\), nonzero coordinate weights \(\beta_x\), and the
\(k\)-dimensional generalized Reed–Solomon space
\[
 V=\{(\beta_x f(x))_{x\in S}:\deg f<k\}.
\]
Choose a representative \(c\) of the coset, and let the cyclic action be
\(D_a(y)_x=(x/c)^a y_x\). For **every** subspace \(U\subseteq F^S\) of
dimension \(u\), where \(F\) is any extension field of \(\mathbb F_p\),
\[
 \boxed{\quad
       \sum_{a=0}^{n-1}\dim_F(D_aU\cap V)\le\frac{nuk}{t}.
       \quad}                                                \tag{7}
\]
In particular at most \(\lfloor nuk/(tr)\rfloor\) exponents have
intersection dimension at least \(r\ge1\).

**Proof.** The generator has distinct eigenvalues \(x/c\), so every invariant
subspace is a coordinate subspace \(F^A\), \(A\subseteq S\). This follows
by applying the Lagrange interpolation projectors in the generator to any
invariant subspace. Vandermonde interpolation gives
\[
 \dim(V\cap F^A)=\max(0,k+|A|-t)\le \frac{k|A|}{t}.
\]
Apply (3) with \((a,b)=(k,t)\). Swapping the two subspaces in the group
sum gives the displayed orientation. ∎

At the three explicit primes, set \(n=t=2^{30}\) and
\(k=n/d\), \(d\in\{2,4,8,16\}\). For every two-dimensional received
subspace, the number of modulations that share a nonzero word with the code
is at most the following integers:

| Rate | Maximum number of such modulation exponents |
|---|---:|
| 1/2 | 1073741824 |
| 1/4 | 536870912 |
| 1/8 | 268435456 |
| 1/16 | 134217728 |

These bounds are sharp: for an unweighted full coset choose the evaluation
space of \(1,X^k\). Each of its two monomials enters the degree interval
\([0,k-1]\) for exactly \(k\) cyclic shifts, and the two sets of shifts
are disjoint. Nonzero coordinate weights commute with the action.
The length-16 versions are checked directly at all three primes. The same
proof applies on a fixed punctured support and after scalar extension, so
it can be used for simultaneous interpolation constraints packed in a
rational-function field.

This is a bound on intersections of specified code spaces along monomial
modulations. Those exponents are **not** the arbitrary bad labels or list
members in the prize definitions. Allowing a different agreement support
for each modulation is not covered by a single application of (7).
The table therefore does not imply safety at any new error radius or settle
an open budget cell. Its role is a usable finite-characteristic subspace
design despite the complete splitting of the cyclotomic representation.

### The finite gradient estimate at the named primes

Use the [short-relation constants](dyadic-gradient.md#short-relations-after-reduction)
\[
 R=(s+1)!\prod_{j=0}^s\binom sj,\quad A=4sR,\quad
 H=(2s)!A^{2s},\quad D=M/2.
\]
The hypotheses include \(s\ge2\), dyadic \(M\ge4\), \(p>H^D\) and
\(\eta=M(n-k-s-1)/n-2s^2>0\). For \(s\ge3\) positivity requires
\(M>18\), so \(D\ge16\). Already \(H(3)=720\cdot2592^6\)
satisfies \(H(3)^{16}>2^{256}\), and all its defining factors
are nondecreasing in \(s\).

For \(s=2\), the constants are \(R=12,A=96,H=2038431744\).
The power \(H^{16}\) exceeds \(2^{256}\), while \(M\le8\)
makes \(\eta\) negative. At \(M=16\), only BLS exceeds
\(H^8\), and \(\eta>0\) there only for rates \(1/4,1/8,1/16\).
For these three cases \(r=1,h=6\), so the second term in
[the estimate](dyadic-gradient.md#the-finite-estimate) divided
by \(P=\binom n{k+1}/n\) equals
\[
 \frac{384(n-k-1)(n-k-2)}{(k+1)(k+2)\eta^2}>1 .
\]
Here \(n=2^{30}\). The verifier checks these comparisons exactly.
Thus the existing finite estimate gives no saving against \(P\)
in any of the twelve cases. The orbit inequality on rational
subspaces alone leaves the large characteristic requirement in place.

## Verification and remaining gap

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeTorus.lean
python3 -B -O scripts/probes/probe_pp26_torus.py
```

The exact probe covers 96 rational pairs, sharp rational count and multiplicity
examples, every ordered pair of the 212 subspaces of \(\mathbb F_3^4\) for
both an irreducible order-16 action and the reducible primitive order-8 action
(**89,888 pairs altogether**), and 3,360 split-field RS/subspace pairs.
It checks the minimal cyclic dimensions by enumerating all nonzero vectors
in both four-dimensional modules. At each named field it checks exact-order
roots, the residue degrees and budgets, sharp order-16 modulation examples,
additional exact subspace comparisons, and a punctured weighted example.
The script uses only integer or rational arithmetic, and its checks remain
active under Python optimization.

The proof of (1) is complete as written. The core representation theorem is
kernel-checked; its dyadic-field and RS specializations are not formalized in
this file. The missing step for the arbitrary-center gradient argument at the
named primes is still a way to transfer its reduced scalar witness relations
into a representation with an appropriate invariant balance bound. The
one-dimensional split witnesses show why an unrestricted replacement is false.
No conjectural characteristic transfer, numerical sampling assumption, or
new axiom is used to claim a prize threshold.
