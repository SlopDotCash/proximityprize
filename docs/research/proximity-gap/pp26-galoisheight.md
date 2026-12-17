# Bounded-height projectivities on dyadic subgroups

There is a finite-field substitute for the two-coordinate short-relation
step in the gradient puncture argument. It uses rational reconstruction of
cross-ratios, followed by a determinant-factor test, instead of preserving
all short cyclotomic sums.

Let
\[
 R=216,\qquad A=2R^2=93312,\qquad D_0=2A^2=17414258688,
 \qquad C=D_0^2=303256405652583481344.
\]
Write \(Q_A\subset\mathbf P^1(\mathbb F_p)\) for the reductions of
\([a:b]\) with integers \(|a|,|b|\le A\), not both zero.

**Finite certificate.** At each of the two named primes
\[
 P_1=2^{30}(2^{128}+192)+1,\qquad
 P_2=2^{30}(2^{129}+13)+1,
\]
and at the BLS scalar prime
\[
 P_{\rm BLS}=
 52435875175126190479447740508185965837690552500527637822603658699938581184513,
\]
every projectivity over every extension of the prime field sends at most
**four** points of \(Q_A\) into \(\mu_{512}\). The same statement holds on
any multiplicative coset and every dyadic subgroup of order at most 512.
Four is attained already with coefficients of absolute value one.

This statement has an exhaustive exact certificate, with the mathematical
reduction proved below. It is **not kernel-checked**. The companion
[standalone verifier](../../../scripts/probes/probe_pp26_galoisheight.py)
checks 2,779,904 dihedral gap classes covering all 2,829,877,120 four-subsets,
separately for each actual prime. It makes no extrapolation from small fields.
The root orders are checked by modular exponentiation. Primality of the
three field moduli is an existing repository input; primality of the two
auxiliary divisors below is checked by exhaustive trial division.

There is also a **written uniform theorem**: for dyadic \(M\), at most the
explicit number \(E(M,b)\) in (7) primes \(p\ge2^b\), \(p\equiv1\pmod M\),
fail either this projectivity bound on \(\mu_M\) or preservation of the ranks
of all cubic locator rows. In particular,
\[
 E(2^{14},254)<2^{178},\qquad E(2^{19},254)<2^{206}.             \tag{1}
\]
These are bounds on the **number** of exceptional primes, not density claims
and not membership tests for a specified prime. The integer evaluations of
these bounds are independently replayed by the verifier.

## Previous bound, precise gain and limitation

Norm counts over exceptional primes already occur in the [two-anchor count](mca-dual-prime.md) and the [dyadic return determinant](dense-prime-power-periods.md). The new ingredients here are the bounded-determinant cross-ratio certificate, compression of the entire cubic locator-minor family, and their use together in the three-error gradient count.

The [dyadic puncture proof](dyadic-punctures.md) transfers locator ranks using
reciprocity and the norm cutoff \(p>R^{M/4}\). The stronger gradient argument
also asks for preservation of every signed cyclotomic sum of length at most
\[
 H=(2s)!\,(s!R^s)^{2s},\qquad
 R=(s+1)!\prod_{j=0}^s\binom sj,
\]
through \(p>H^{M/2}\). At \(s=3\), this last sufficient condition permits
**no** \(M\ge4\) at any of the three named primes.

The new projectivity certificate replaces that short-sum condition at
\(s=3\), permits \(M=512\) for the short-relation step, and reduces its
exclusion count from eight to the sharp value four. Keeping the separate
locator norm cutoff gives complete three-error gradient parameters at
\(M=64\) for \(P_1,P_2\) and \(M=128\) for BLS. The uniform exceptional-prime
theorem replaces **both** norm-size cutoffs, although it does not identify
whether a particular named prime is exceptional at a larger \(M\).

At length \(2^{30}\), half rate, and every prime \(p\ge2^{254}\) with
\(2^{30}\mid p-1\), outside a set of at most \(2^{206}\) primes, the resulting
written list bound is
\[
 L(k+2)<\frac{1}{2^{30}}\frac1n\binom n{k+1}.                \tag{2}
\]
The separate [involution count](finite-field-punctures.md#columns-and-averaging)
already gives a stronger production list estimate. The gain here concerns
the three-error gradient argument and its uniform exceptional-prime set.
It improves the elementary \(k\)-subset packing bound by a factor greater
than eight. This is not a cryptographic-budget safety theorem: at this length
the right side is still exponentially larger than
\(B=\lfloor p/2^{128}\rfloor\) for \(p<2^{256}\). No named first-failure
integer changes. No statement for arbitrary \(s\), or an asymptotic
replacement for the whole gradient theorem, is claimed.

## The finite-field four-point test

For distinct projective points use
\[
 [x_1,x_2;x_3,x_4]
   =\frac{(x_1-x_3)(x_2-x_4)}{(x_1-x_4)(x_2-x_3)},
 \qquad \mathcal H=\{-1,1/2,2\}.
\]
The determinant version includes infinity. Changing the ordering permutes
the six standard cross-ratio transforms; membership in \(\mathcal H\) is
invariant under all these changes.

**Determinant-factor criterion.** Suppose \(p>7\), \(2C^2<p\), and every
four-subset of a set \(T\subset\mathbf P^1(\mathbb F_p)\) passes this test:
choose one ordering and compute its cross-ratio \(x\). Either

1. \(x\in\mathcal H\); or
2. there is no reduced fraction \(u/v\), \(|u|\le C\), \(1\le v\le C\),
   reducing to \(x\); or
3. the unique such fraction has a numerator or denominator divisible by a
   certified prime greater than \(D_0\).

Then every projectivity over every extension sends at most four points of
\(Q_A\) into \(T\).

**Proof.** For four input points choose integral homogeneous representatives
bounded by \(A\). Each pair determinant has absolute value at most
\(2A^2=D_0\). The reduced cross-ratio has numerator and denominator at most
\(D_0^2=C\), each dividing a product of two integers of absolute value at
most \(D_0\). Thus cases 2 and 3 exclude these four inputs. This remains
valid for any chosen ordering and for projectivities over an extension,
because cross-ratios are preserved and the output points lie in the base
field.

Consequently every four-subset of the image is harmonic. If it had five
points, normalize three to infinity, zero and one. Each of the two remaining
points belongs to \(\{-1,1/2,2\}\). For the three possible pairs, their
quotients are \(-1/2,-2,4\), none of which is harmonic in characteristic
above seven. This contradicts harmonicity of the four-subset containing
infinity, zero and those two points.

The four-point cap is sharp: if \(i^2=-1\), the map
\([a:b]\mapsto(a+ib)/(a-ib)\) sends
\([1:0],[0:1],[1:1],[1:-1]\) to \(1,-1,i,-i\). ∎

### Reconstruction and complete coverage

There is at most one reduced \(u/v\) in the stated box: two candidates give
a nonzero multiple of \(p\) of absolute value at most \(2C^2<p\).
Extended Euclid computes it without scanning the box. A candidate satisfies
\(u=xv-hp\), so
\[
 \left|\frac xp-\frac hv\right|
   =\frac{|u|}{pv}<\frac1{2v^2}.
\]
Legendre's elementary continued-fraction criterion makes \(h/v\) a
convergent of \(x/p\). Extended Euclid lists the associated signed remainders
and denominator coefficients. Stop at the first remainder at most \(C\).
If its denominator magnitude exceeds \(C\), all later denominators do too;
otherwise it is the candidate. The verifier compares this procedure with
complete enumeration in 3,584 small-prime cases, including negative
numerators and zero. Those tests check the implementation, not the
production statement in place of its full census.

For \(T=\mu_M\), put its four sites in circular exponent order and record
the four positive gaps summing to \(M\). Rotation and inversion identify
gaps up to the dihedral group. The program enumerates exactly one least
representative of each gap orbit. An orbit of \(t\) different gap words
accounts for exactly \(Mt/4\) physical four-subsets. The sum of these weights
is checked against \(\binom M4\). Small independent enumerations also check
each orbit's weight. Odd Galois multipliers are **not** used to discard
finite-field tests: bounded rational height need not be preserved by them.

At \(M=512\), each field has 128 harmonic gap classes. The height test finds
no other candidates at \(P_2\) or BLS. At \(P_1\) it finds exactly these two:

| Circular gaps | Reduced numerator | Reduced denominator | Excluding prime divisor of numerator |
|---|---:|---:|---:|
| (66,132,136,178) | 114679623078023377633 | 144951809258872952752 | 1534191137513 |
| (113,121,114,164) | -249728847193371693578 | 194689403928729856701 | 379619301653 |

Both divisors exceed \(D_0=17414258688\). Their primality, divisibility and
all modular identities are independently checked. Thus the coarse height
criterion alone fails, already at order 256 for the first record, while
the determinant-factor criterion succeeds at order 512. This failure of
the coarse criterion is not a counterexample to the projectivity bound.

## Short relations without number-field lifting

For arbitrary \(X_1,X_2,Y_1,Y_2\) in any extension of one of the named
fields, the number of \(\tau\in\mu_{512}\) for which there are integers
\(|b_1|,|b_2|\le A\) satisfying
\[
 0\ne b_1X_1+b_2X_2,\qquad
 b_1Y_1+b_2Y_2=\tau(b_1X_1+b_2X_2)                         \tag{3}
\]
is at most four. If the two linear forms are independent, this is exactly
the projectivity certificate. If they are dependent, there is at most one
ratio. For one coordinate there is also at most one ratio; for zero
coordinates there are none.

The coefficient bound \(A=2R^2\) suffices when selecting three errors. If
an integer matrix with entries bounded by \(R\) has rational rank below
three, its first dependent column has at most two predecessors. Cramer's
rule on a nonsingular one- or two-row minor gives a relation whose every
coefficient, including the coefficient of the dependent column, is bounded
by \(2R^2\). A zero first column cannot support a nonzero first entry of a
row in its reduced row span. All nonzero multipliers survive reduction
since \(A<p\).

Therefore the usual greedy choice of three distinct errors can exclude
zero, one and four sites at its three successive stages. For a coset with
\(e\) errors it supplies at least \((e-4)_+^3\) ordered triples for which no
integer matrix bounded by \(R\), of rational rank below three, has both
rows \((\lambda_j)\) and \((\tau_j\lambda_j)\) in its reduced row span.
The argument holds for every choice of nonzero \(\lambda_j\) in every
extension. It does not require a Galois automorphism of \(\mathbb F_p\).

## A compressed exceptional-prime theorem

This section is a mathematical proof, not a computational extrapolation.
Let \(M\ge4\) be dyadic and \(b\) an integer with
\(2^b>\max(7,2C^2)\). Define \(\lambda(N)=\lceil\log_2N\rceil\).

First, rational cross-ratios of four distinct complex dyadic roots are
harmonic. Here is a short coefficient proof. In
\(\mathbb Z[\zeta_d]=\mathbb Z[X]/(X^{d/2}+1)\), a product of two differences
has four signed monomials. Three of their exponents can coincide modulo
\(d/2\) only when all four do. In that case the two differences are between
opposite roots and the product is a single coefficient of absolute value
four. In every other case each coefficient has absolute value at most two.
Thus every nonzero coefficient has absolute value in \(\{1,2,4\}\). If a
ratio of two such products is rational, comparison of any nonzero
coefficient makes it \(\pm2^j\), \(-2\le j\le2\). Its complement to one
has the same property. Excluding zero and one leaves precisely
\(-1,1/2,2\).

For integer \(|u|\le C\), \(1\le v\le C\), and four roots, form
\[
 Q=u(\zeta^{a_1}-\zeta^{a_4})(\zeta^{a_2}-\zeta^{a_3})
   -v(\zeta^{a_1}-\zeta^{a_3})(\zeta^{a_2}-\zeta^{a_4}).     \tag{4}
\]
If a nonharmonic finite-field cross-ratio equals \(u/v\), this is a nonzero
algebraic integer: the zero case would give a rational, hence harmonic,
complex cross-ratio. Every conjugate has modulus at most \(8C\).
Conjugation multiplies both products by the same root of unity. Hence a
vanishing reduction at \(\xi\) also vanishes at \(\xi^{-1}\), and
\(p^2\mid N(Q)\). The two evaluations are distinct and independent because
\(d>2\). Equivalently, the integer multiplication matrix of \(Q\) loses at
least two ranks modulo \(p\); its determinant is the norm.

Normalize a configuration of \(t\) labelled roots as follows. Translate
the first exponent to zero, descend to its smallest dyadic conductor
\(d\mid M\), choose one of the at most \(t-1\) odd remaining exponents,
and multiply exponents by its inverse modulo \(d\). One exponent is now
zero and one is one. There are at most
\[
                         (t-1)d^{t-2}                       \tag{5}
\]
normalized configurations at conductor \(d\). Remove the translation unit
**before** taking the norm in the minimal field \(\mathbb Q(\zeta_d)\).
Vanishing at both finite-field roots survives this removal and descent;
the norm in the original larger field is not being used. Within the minimal
field, further translation changes the expression by a root-of-unity unit
and odd multiplication is a Galois automorphism, preserving the absolute
norm. These symmetries are valid for counting exceptional rational primes
even though they were not valid for omitting finite-field height tests in
the census.

For (4), use \(t=4\), at most \((2C+1)C\) coefficient pairs, and
\(|N(Q)|\le(8C)^{d/2}\). The number of distinct primes at least \(2^b\)
whose **squares** divide any one nonzero norm is at most
\(\lfloor d\lambda(8C)/(4b)\rfloor\). Thus the number of primes at which
the coarse projectivity criterion fails is at most
\[
 E_{\rm cr}(M,b)=
 \sum_{\substack{d\mid M\\d\ge4}}
 3d^2(2C+1)C\left\lfloor\frac{d\lambda(8C)}{4b}\right\rfloor. \tag{6}
\]
The determinant-factor filter can only reduce this exceptional set.

For locator ranks, consider all rows of coefficients of monic cubics with
three distinct roots in \(\mu_M\). Distinct rows remain distinct after
reduction, so ranks zero, one and two cannot drop. A higher rank drop has
a witness on \(q=3\) or \(q=4\) rows and \(q\) columns. Inverting every
root reverses the four columns, up to a nonzero scaling of each row.
Therefore if these rows lose rank, **every** \(q\)-minor vanishes at both
\(\xi\) and \(\xi^{-1}\). Choose one nonzero complex minor. Its norm is
divisible by \(p^2\). The expansion length is at most \(R_3=54\) or
\(R_4=216\), respectively. Apply (5) with \(t=3q\) and count the
\(\binom4q\) column choices. We obtain
\[
 \begin{split}
 E_{\rm loc}(M,b)&=
 \sum_{q=3}^4\binom4q
 \sum_{\substack{d\mid M\\d\ge4}}
 (3q-1)d^{3q-2}
 \left\lfloor\frac{d\lambda(R_q)}{4b}\right\rfloor,\\
 E(M,b)&=E_{\rm cr}(M,b)+E_{\rm loc}(M,b).                  \tag{7}
 \end{split}
\]
Rank increase cannot occur, since a zero cyclotomic minor remains zero
under every reduction. Repetitions and different label choices only
make the count an overestimate. Smallest conductors below four cannot
contain three distinct dyadic roots. This proves the exceptional-prime
theorem for the whole family of locator matrices, not a selected sample. ∎

No prime-counting estimate is used in (7). In particular (1) does not,
by itself, prove that a specified bit interval contains a nonexceptional
prime in the progression modulo \(2^{30}\).

## Three errors: the rank and counting gain

Here is a self-contained finite consequence for the gradient argument.
Assume both the projectivity cap with coefficient bound \(A\) and the
locator-rank preservation just proved outside the exceptional set.
Alternatively, use the named-field projectivity certificate and the old
sufficient locator condition \(p>216^{M/4}\).

Let \(n\) be dyadic, \(M\mid n\), \(1\le k\), \(k+5\le n\), and
\[
 \eta=\frac{M(n-k-4)}n-4>0.
\]
On every size-\(n\) multiplicative coset over \(\mathbb F_p\), at every
positive interleaving width and for every received word,
\[
 L(k+2)\le
 \frac{\binom nk}{\binom{k+5}k}
 +\frac{30M(k+4)}{n(k+1)\eta^3}\binom n{k+4}.              \tag{8}
\]
All four prize rates are included; (8) does not require a particular rate.

For completeness, the ingredients that change the gradient count are as
follows. Use \(K=\mathbb Q(\zeta_M)\). For any finite set of rows
\(\mathcal E\subset K^3\), expand in the integral power basis. If their
rational row rank is at least two, the rows
\[
                  \mathcal E,\quad\sigma_3\mathcal E,
                  \quad\sigma_5\mathcal E                  \tag{9}
\]
have rank at least two over \(K\). Otherwise their common span is a line,
stable under both \(\sigma_3\) and \(\sigma_5\). These two automorphisms
generate the dyadic Galois group: 5 generates the subgroup congruent to
one modulo four, and 3 supplies the other coset. The cases \(M=4,8\)
are immediate. The line would then contain all conjugates. The embedding
matrix is invertible, so the rational expansion rank would be one, a
contradiction. This replaces the much weaker generic short-power estimate
in this dimension.

A column consists of a \((k+4)\)-set \(U\) and a coset of \(\mu_M\).
Pack the interleaving coordinates over \(\mathbb F_p(Z)\). The functional
\[
 \Phi_U(F)=\sum_{u\in U}\frac{y(u)F(u)}{L_U'(u)}
\]
is unchanged by subtracting a degree-below-\(k\) message when \(\deg F\le3\).
If the message has exactly three errors in \(U\), this functional is
nonzero and annihilates its cubic locator. Hence all the column's locator
rows have rank at most three. Choose a basis and pivot columns and adjoin
a variable locator. The pivot minors give multiaffine equations \(F\).
Rank preservation ensures they vanish at every lifted tuple. Their
logarithmic gradients have integral power-basis coefficients bounded by
216, from the signed expansion of a minor on at most four locator rows.

Mark \(k+2\) hits of each message. Choose three errors in one coset by
(3), with
\(\lambda(u)=u(y(u)-f(u))/L_{A_0}(u)\ne0\). Omitting a marked hit \(x\)
gives the derivative row \((-\lambda(u_j)(u_j-x))_j\). This row lies in
the reduced row span of the integral gradient expansion: the pivot minors
span the annihilator of the locator rows, and evaluation at \(\xi\)
is a linear combination of the power-basis rows.

If two omissions had expansion rank below two, stack their two integral
matrices. The stack has rational rank at most two, and its reduced span
contains both \((\lambda_j)\) and \((\tau_j\lambda_j)\). This contradicts
the greedy rule. Thus at least \(k+1\) omissions have expansion rank at
least two.

For a counted tuple, the equations \((\sigma_aF)(Z_1^a,Z_2^a,Z_3^a)\),
\(a=1,3,5\), vanish at its lift and have Jacobian rank at least two by
(9). Choose two independent columns, with a nonzero projection of an
original gradient. Fix the third coordinate. Over the infinite field
\(\mathbb C\), choose a generic linear combination of the original
equations and one of all the powered equations, keeping their gradients
independent at all finitely many points assigned to these columns.
Their bidegrees in the remaining variables are at most \((1,1)\) and
\((5,5)\). The intersection number on \(\mathbf P^1\times\mathbf P^1\)
is ten. Every counted point is an isolated transverse intersection;
common components elsewhere do not increase this count. There are three
choices of columns. If the column contains \(z_0\) coset sites, it therefore
contains at most \(30z_0\) counted ordered triples.

Messages with at least \(k+5\) hits give the first term of (8) by counting
\(k\)-subsets. Each remaining message has at least \(n-k-4\) errors.
Convexity of \((e-4)_+^3\), summed over \(n/M\) cosets, gives at least
\((n/M)\eta^3\) greedy triples per message, each with \(k+1\) counted
omissions. A column, its ordered errors, and the fixed marking recover the
message and omission. Conversely, for one coset the sum of \(z_0\) over
all \((k+4)\)-sets is
\(\binom n{k+4}M(k+4)/n\). Sum over cosets and cancel \(n/M\) to obtain
(8).

The two ratios of its terms to \(P=\binom n{k+1}/n\) are exactly
\[
 \frac{n(k+1)}{(n-k)\binom{k+5}{5}},\qquad
 \frac{30M(n-k-1)(n-k-2)(n-k-3)}
 {(k+1)(k+2)(k+3)\eta^3}.                                  \tag{10}
\]
At \(n=2^{30}, k=n/2, M=2^{19}\), their sum is less than \(2^{-30}\)
and less than one eighth of the elementary packing ratio
\(n(k+1)/((n-k)\binom{k+2}{2})\). These are exact rational comparisons in
the verifier. Equations (7) and (10) prove (2).

For any integer budget \(B\) at least the right side of (8) and below
\(P\), the existing product-class construction at \(k+1\) hits gives the
adjacent first failure \(n-k-1\). The 256-bit, length-\(2^{30}\),
128-bit-tolerance budgets do not meet this sufficient interval.

## Verification and remaining gap

Run from the repository root:

```text
python3 scripts/probes/probe_pp26_galoisheight.py --self-test --bounds
python3 scripts/probes/probe_pp26_galoisheight.py --census --order 512
```

All three full censuses pass. The output includes the primitive root,
coverage count, both first-prime height records, their excluding prime
divisors, and zero unresolved records. Self-tests also cover 295 rational
cyclotomic quadruples through order 32 using exact power-basis arithmetic;
these are regression checks for the coefficient proof, not its substitute.
No floating-point calculation, probable-prime claim, or sampled maximum is
used. There is no new Lean file and no kernel-checked claim in this note.

The unresolved steps are precise. The named-field certificate treats only
the two-coordinate short-relation problem. It does not preserve every
cubic locator rank at order 512. The union bound controls the number of
bad primes but does not remove a named prime from that set at order
\(2^{19}\). Higher-dimensional short relations, growing numbers of retained
errors, and list caps comparable to the actual cryptographic budget remain
open. In particular, neither (2) nor the finite certificate solves a prize
benchmark.
