# Bounded pencil chains exclude the dimension split (61,72)

Let
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A=524287869,\quad g=A-D=12583044,
\]
and let
\[
 B=154095187621958656428822154526901524485
   =\lfloor p_{\rm BLS}/2^{128}\rfloor.
\]

**Theorem (written mathematics).** Over every field of characteristic zero
or greater than \(n\), on every injective grid of length \(n\), consider
any finite list of distinct degree-at-most-\(D\) messages agreeing with one
received word on at least \(A\) sites. For every selection of exactly \(A\)
marked hits per message, let \(r,s\) be the affine dimensions of the messages
and their monic complementary locators. At every positive finite interleaving
width,
\[
 M>B\quad\Longrightarrow\quad (r,s)\ne(61,72).                 \tag{1}
\]
At every such width the stronger population bound for this dimension pair is
\[
 M\le C:=151410062016904477266512350206529623840<B.              \tag{2}
\]
The margin in (2) is \(2685125605054179162309804320371900645\).
This is a new sector exclusion, not a full prize solution or a bound on the
dimensions of arbitrary lists. In particular, combined dimension 133 is
not excluded.

The prior [secant projection argument](secant-rank.md) excludes combined
dimension at most 132. Keeping tensor degree in that argument gives, at
\((61,72)\), the high-degree ceiling
\(181778990272109850870029173440144714000>B\).
The new ingredients are a rank-one descent argument, a dimension-specific
small-degree cutoff, and a **global** choice between short pencils and
height-bounded chains. The two high-degree cases now have ceilings
\[
 134472980553324947653270347118912322850,\qquad
 144734603289704124075976236970478380415.                       \tag{3}
\]
The small-degree case, not either number in (3), controls (2).

## 1. Inputs and the small-degree alternatives

Translate by one message and write \(U=\langle f_i\rangle\),
\(V=\langle L_i\rangle\). Initially work in the scalar case, with
\(\dim U=61\), \(\dim V=m=73\). The degree bounds are \(D,e\).
The [shared-label identity](locator-product-rank.md#simultaneous-diagonal-conditions)
\(H(L_i)=f_iL_i\) gives
\[
 M\le\sum_{a\ge0} w_a(r,m),\qquad
 w_a(i,j)=\dim W_a(U_i,V_j),                                 \tag{4}
\]
where the two spaces are cut at independent generic points, and \(W_a\)
is symmetric in its \(a\) message variables and vanishes on each diagonal
with its locator variable. All generic parameters below are independent
indeterminates. Rank statements are not claims about every specialized cut.

The written generic-root lemma and Lüroth construction in
[secant-rank.md, Sections 1–3](secant-rank.md) give birational series degrees
\(d_U,d_V\), heights \(h_U,h_V\), and
\[
 d_Uh_U\le D,\quad d_Vh_V\le e,\quad
 h_U\le D/60<g,\quad h_V\le e/72<g.
\]
The [subspace separation inequality](shared-locator-rank.md#restriction-to-whole-subspaces)
therefore gives
\[
 M\le\binom{137}{72}/73\quad(d_U\le62),\qquad
 M\le\binom{138}{61}/62\quad(d_V\le76).                      \tag{5}
\]
The integer floors are respectively
\(135968739499340663635955500295788459350\) and \(C\).
The locator cutoff is one degree larger than the uniform cutoff used by
the earlier degree-resolved argument. Under \(M>C\) we can assume
\(d_U\ge63=r+2\), \(d_V\ge77=m+4\). Thus the generic product ranks obey
\[
 R(2,j)\ge j+\min(j,4),\qquad
 R(i,2)\ge i+\min(i,6).                                     \tag{6}
\]
Their positive integer increments are nonincreasing in each index.
The derivation of the generic-root lemma remains an input from the cited
written proof; finite-field regression tests do not replace it.

## 2. Excluding every growth-two rational pencil

For any coprime polynomials \(a,b\) with nonconstant \(t=a/b\), put
\(h=\max(\deg a,\deg b)\) and
\(\delta=\dim(aV+bV)-m\). This section allows coefficients in arbitrary
scalar extensions. Suppose \(\delta\le2\).
For
\[
 K_l=\{v\in V:v,tv,\ldots,t^lv\in V\}
\]
we have \(\dim K_l\ge m-l\delta\). In particular \(K_{36}\ne0\).
For nonzero \(v\in K_l\), coprimality gives \(b^l\mid v\) and
\(lh\le e\). Consequently
\[
 h\le\lfloor e/36\rfloor<2g<A.                              \tag{7}
\]
On each fibre \(F\) of \(t\), the restrictions of \(V\) have dimension
at most \(\delta\). For a finite fibre, \((a-\alpha b)V\) is an
\(m\)-dimensional subspace of \(aV+bV\) vanishing there, and \(b\)
is nowhere zero on that fibre. At infinity use \(a\) instead.
Every grid fibre contains at most \(h\) points.

Write \(u_i=y-f_i\) on the grid, \(T_i=\operatorname{supp}L_i\), and
\(P_i=\langle aL_i,bL_i\rangle\). By \(h<A\), each \(P_i\) is a plane.
Fix \(i\). A competitor \(j\) is bad if its overlap
\(Z_j=T_i\cap\operatorname{supp}u_j\), of size at least \(g\), lies
in one fibre. There are at most \(\lfloor A/g\rfloor=43\) such fibres.
Within one bad fibre, any two \(Z_j\)'s intersect by (7).
If two restrictions \(L_j|_F\) are nonzero, their common zero lies where
\(L_i\ne0\); in a space of dimension at most two this makes the two
restrictions proportional. Choose a point of \(Z_j\) for one nonzero
restriction. Every competitor in that bad group has locator zero there.
If all restrictions are zero, choose any point of any \(Z_j\).
In either case the coordinate vanishes on every \(P_j\) in the group,
is nonzero on \(P_i\), and is nonzero on some competitor \(u_j\).

Process the bad fibres. Competitors belonging to another bad fibre vanish
at all previously chosen sites, so every new coordinate cuts the current
error ambient space properly. Groups already killed may be skipped.
All cuts preserve \(u_i\). If there are \(c\le43\) cuts, multiply the
chosen coordinate forms. As in the [fibre argument](pp26-fiberrank.md),
discard all planes annihilated by the product. These include every bad
plane and the planes of all error rows outside the common kernel.
Ordinary subspace separation in the cut ambient
space prescribes every remaining degree-\(r-c\) form on \(P_i\), while
vanishing on all remaining competitors. The resulting degree-\(r\)
forms contain a subspace of dimension \(r+1-c\ge19\) on \(P_i\)
and vanish on every other \(P_j\). Summing these disjoint restrictions,
\[
 19M\le\binom{135}{61},\qquad
 M\le84337329427247882846520474345909378000<C.                 \tag{8}
\]
Thus \(M>C\) excludes \(\delta\le2\) for **every** nonconstant rational
pencil, including those of height at least \(g\). The fibre proof needs
both the rank-two restriction and \(h<2g\); neither can be dropped.

## 3. Rank-one descent and the sharp concavity profiles

First (6), concavity and positive growth give
\(R(3,3)\ge8\), \(R(3,4)\ge10\), exactly by the argument in
[secant-rank.md](secant-rank.md#two-applications-of-concavity).
Suppose \(R(3,3)=8\). Fix the generic \(U_3\), and let \(z_1,\ldots,z_{m-3}\)
be the independent points cutting \(V\) to \(V_3\).
The polynomial-vector syzygy space of \(U_3,V_3\) has dimension one.
Remove one cut. The syzygy space for \(U_3,V_4\) has dimension at most two
by \(R(3,4)\ge10\), and at least two because its kernel at the removed
generic point has dimension one and evaluation of any nonzero polynomial
vector there is nonzero. Evaluation therefore has rank one.
All two-by-two minors of a pair of syzygy vectors vanish, so their
projective direction over the rational function field is fixed before
the removed point is chosen.

The unique projective direction for \(V_3\) is thus independent of each
\(z_l\) separately. Normalize one nonzero coordinate. The intersection
of the rational function fields omitting each independent \(z_l\) is the
original coefficient field, with the polynomial variable adjoined.
Consequently the direction descends to a primitive polynomial vector
\(\phi=(\phi_1,\phi_2,\phi_3)\), independent of all locator cuts.
The full scalar multiplier space
\[
 Q=\{q:q\phi_l\in V\text{ for }l=1,2,3\}
\]
loses one dimension at each generic cut: the gcd-one condition makes
vanishing of \(q\phi\) equivalent to vanishing of \(q\). Its dimension
is therefore \((m-3)+1=m-2\).
At least two coordinates of \(\phi\) are linearly independent; otherwise
\(\sum u_l\phi_l=0\) contradicts independence of the basis of \(U_3\).
Their ratio supplies a nonconstant \(t\) with \(\dim(V+tV)\le m+2\),
contradicting (8). We have proved
\[
 R(3,3)=9.                                                   \tag{9}
\]
This proof uses the one-dimensional syzygy space. It does not assert a
corresponding descent for arbitrary higher-rank syzygy spaces.

Next \(R(4,3)\ge11\). Otherwise its increment after \(R(3,3)=9\)
is at most one, so column concavity gives \(R(r,3)\le r+6\).
But (6) and positive row growth give \(R(r,3)\ge r+7\).
Thus, in the original high-degree case, a simultaneous lower profile is
\[
\begin{array}{ll}
 R(1,j)=j,\ R(i,1)=i,&R(2,j)\ge j+\min(j,4),\\
 R(i,2)\ge i+\min(i,6),&R(3,j)\ge j+6\quad(j\ge3),\\
 &R(i,j)\ge i+j+4\quad(i\ge4,j\ge3).
\end{array}                                                  \tag{10}
\]
The displayed lower profile itself satisfies every concavity, growth,
axis and pencil inequality. It is therefore the **pointwise minimum**
of this integer rank relaxation, not merely a collection of independent
local estimates. Concavity alone cannot improve it.

If the first pencil bound in (6) strengthens from four to six, exchange
the two indices in the preceding argument to get \(R(3,4)\ge11\).
The minimum profile then has \(R(3,3)=9\) and
\(R(i,j)=i+j+4\) at every other cell with \(i,j\ge3\), together
with the two six-root pencil edges. The exact verifier independently
recovers both minima by sound integer interval propagation and then checks
that each resulting lower array is feasible. Feasibility is essential:
interval propagation alone is not a general integer-optimization solver.

## 4. The bounded-chain optimization and its equality condition

For any nonconstant \(t\), let \(k_a=\dim K_a\) and
\(d_a=k_{a-1}-k_a\). Multiplication by \(t\) injects
\(K_a/K_{a+1}\) into \(K_{a-1}/K_a\). Thus the nonnegative integer
\(d_a\)'s are nonincreasing. A nonzero stable space is impossible:
it would contain infinitely many independent powers of \(t\) times a
nonzero element. Also \(k_0=m\), \(d_1=\delta\), and \(k_a=0\)
when \(ah>e\). Equivalently there is a partition
\[
 m=\ell_1+\cdots+\ell_\delta,\quad
 k_a=\sum_{v=1}^{\delta}(\ell_v-a)_+,\quad
 \ell_v\le\lfloor e/h\rfloor+1.                              \tag{11}
\]
This is a partition of the dimension drops; no choice of an actual chain
basis or canonical-form theorem is needed.

Among partitions of \(m\) with at least \(d\) positive parts of size
at most \(L\), where \(d\le m\le dL\), the simultaneous maximum of
all \(k_a\)'s is obtained by starting with \(d\) ones and filling the
first part to \(L\), then the second, and so on. Its prefix sums dominate
those of every feasible partition: the first \(t\le d\) parts sum to
\(\min(tL,m-d+t)\), and later prefixes sum to \(m\).
For decreasing vectors, \(\sum(\ell_v-a)_+\) is the maximum over
prefix lengths of \(\sum_{v\le t}\ell_v-ta\), proving the claim.
Equality in **all degrees** holds precisely for this partition, since
successive differences recover the number of parts exceeding each length.
Equality at one degree need not determine the partition.

For a fixed generic pencil \(U_2=\langle u_0,u_1\rangle\), put
\(t=u_1/u_0\). The diagonal equations identify \(W_a(U_2,V)\)
with \(K_a\), without division by factorials. Cutting \(V\) at \(m-j\)
independent generic points imposes just the same scalar zeros on the
chain's initial coefficient. Hence
\[
 w_a(2,j)=(k_a-(m-j))_+.                                    \tag{12}
\]
The generic qualification is necessary in (12).

## 5. Keep the pencil alternative global

Height and product rank are constant for a generic \(U_2\), and all
\(U_2\)'s reached by the independent-cut recurrence have that generic
profile. Make the following case split once, before the recurrence.

* If \(h<g\), ordinary plane separation applies to this pencil. If
  \(\delta\le5\), it gives \(62M\le\binom{138}{61}\), contradicting
  \(M>C\). Thus \(\delta\ge6\). Equations (11)–(12) give
  \(w_a(2,j)\le(j-a-5)_+\) for \(a\ge1\), with extremal partition
  \((68,1,1,1,1,1)\). The rank profile has six-root bounds on both edges.
* If \(h\ge g\), then \(k_{42}=0\). We still have \(\delta\ge4\)
  from (6). The optimal partition is \((42,29,1,1)\). Therefore
  \[
  w_a(2,j)\le\left((42-a)_++(29-a)_++2(1-a)_+-(73-j)\right)_+.
                                                               \tag{13}
  \]
  Use profile (10).

Taking a degreewise maximum of these alternatives loses their common
origin. It gives the weaker high-degree ceiling
\(145726159256068920638002354530299589975\). Keeping the two complete
recurrences and taking their maximum only at the end gives (3).
The extremal partitions are sharp as abstract dimension-drop sequences.
They are not assertions that a full message/locator configuration realizes
all ranks and tensor dimensions simultaneously.

## 6. Recurrence, exact evaluation, and optimality boundary

In both cases use
\[
 w_0(i,j)=j,\quad w_1(i,j)=ij-R(i,j),\quad
 w_a(1,j)=0\ (a>0),\quad w_a(i,j)=0\ (a\ge j),
\]
and the degree-preserving contraction
\[
 w_a(i,j)\le w_a(i-1,j)+w_{a-1}(i,j-1).                     \tag{14}
\]
At degree one retain the exact lower rank profile; at \(i=2\) retain
(12) or (13). Dynamic programming gives the largest numerical array
allowed by these upper constraints. It is decreasing as the rank profile
increases, so the feasible minimum profiles of Section 3 certify the
maximum over the whole stated rank relaxation. The resulting arrays also
satisfy convexity in the locator-cut dimension, checked exactly. This is
optimality of the specified relaxation, not optimality among polynomial
spaces or actual lists.

There is an independent two-dimensional evaluation. Put
\[
 P(j)=j+\sum_{a\ge1}(k_a-(73-j))_+,\qquad Q(i)=2+(i-6)_+.
\]
Then the total recurrence is
\[
 F(2,j)=P(j),\quad F(i,2)=Q(i),\quad
 F(i,j)=F(i-1,j)+F(i,j-1)-\bigl(R(i,j)-R(i-1,j)-1\bigr).       \tag{15}
\]
The subtracted term is the extra saving retained at degree one.
For \(i\ge4,j\ge5\), the first-exit boundary contribution is
\[
 Z(i,j)=\sum_{y=3}^j\binom{i-3+j-y}{i-3}P(y)
       +\sum_{x=3}^i\binom{i-x+j-3}{j-3}Q(x).
\]
For the high-height case subtract
\[
 \binom{i+j-5}{i-2}+2\binom{i+j-6}{i-3};                    \tag{16}
\]
for the low-height case subtract
\[
 2\binom{i+j-6}{i-3}+2\binom{i+j-7}{i-3}
 +\binom{i+j-8}{i-3}+\binom{i+j-7}{i-4}.                    \tag{17}
\]
These are exactly the path weights of the nonzero defects in (15).
The verifier checks (14), (15) and these path sums throughout
\(2\le i\le61,2\le j\le73\), not just at the target cell.
Their values at \((61,73)\) are (3).

Assuming \(M>C\), (5), (8), and the two cases of Section 5 exhaust the
possibilities and all contradict (3). This proves (2). At finite positive
width pack the coordinates with independent powers of a transcendental.
Marked hits, distinctness and locator dimension survive. If the message
dimension stays 61, use (2). If it decreases, the combined dimension is
at most 132. The [degree-resolved estimate](pp26-sandwich.md) then gives
\(M\le 140457559935390841199589537827082032850<C\). This proves both
(1) and (2) for the original interleaved dimensions.

## 7. Audit findings and what would suffice next

The generic-point and scalar-extension qualifications are load-bearing.
Replacing generic cuts by arbitrary finite-field points is invalid. The
rank-one descent above fills in the required field-intersection and
multiplier-space steps; a claim about arbitrary higher-rank directions
would require a separate argument. Likewise the growth-two fibre proof
only groups restrictions because a rank-two space and pairwise intersecting
zero sets force proportionality.

The uniform small-degree cutoffs cannot be used at every dimension split
under the hypothesis \(M>B\). For example \(\binom{137}{66}/67>B\).
Consequently an optimistic balanced recurrence with the old four- and
five-root floors is not automatically an applicable list bound. Each
sector needs its own small-degree comparison.

At \((r,m)=(72,62)\), the justified five-root floors on both sides and
\(R(3,3)=9\) still give
\(164361978691936116576901131934167976950>B\).
One additional root in **either** pencil floor would suffice, with caps
\(136669840179188247373695935848401122250\) for floors \((5,6)\),
and \(139710158905128296029995804561717499275\) for \((6,5)\).
Those additional rank inputs have not been proved for arbitrary lists.
At the balanced cell \((66,68)\), within the symmetric family of pencil
floors, eight roots still give
\(163218875600624220358837457797017150900>B\), while nine give
\(153357834934928793418763043259638185244<B\).
This is an exact sufficient target, not a proof of those rank hypotheses
and not a combined-dimension-134 theorem.

## Verification and proof status

Run:

```sh
python3 -B scripts/probes/probe_pp26_curvature.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeCurvature.lean
```

The standalone Python verifier uses only integer arithmetic and exact
prime-field elimination. It checks 4,320 exhaustive partition/degree
maxima, both global rank minima and all contraction/path identities on the
production rectangle, and 95 actual polynomial diagonal nullities. The
latter include characteristics 2 and 3, three large primes including BLS,
Möbius changes of pencil basis, and concrete evaluation cuts. These are
regressions and computational evidence, not a proof of genericity or a
characteristic-transfer claim.

The mathematical application, fibre separation, generic rank-one descent,
and partition optimization are written proofs. The Lean file checks selected
rank inequalities and the numerical path-sum and budget certificates; its
scope is stated in that file. It does not formalize the map from actual
polynomial spaces to the complete recurrence. No new axioms or admissions
are introduced. The unrestricted prize threshold remains open.
