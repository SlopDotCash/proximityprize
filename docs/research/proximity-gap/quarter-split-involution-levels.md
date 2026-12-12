# A paired Frobenius test before labelling the three split fibers

At the first designated prime, write $n=2^{30}$, $D=n/4-2=268435454$ and
$m=D/2=134217727$. Consider an unlabelled candidate union $S\subseteq\mu_n$
of $3D$ sites for the [quarter-rate successor](quarter-successor-split-pencil.md).
Suppose $S$ consists of full two-point fibers of a rational involution quotient.
This includes antipodal unions and unions of pairs under $x\mapsto u/x$ with
no fixed sites. The [previous Frobenius square](quarter-split-trigonal.md)
holds automatically for these unions. Its additional derivative test assumed
that each individual label descends.

**A necessary condition for any labelling.** Two integers $A_+,A_-$ computed
from the unlabelled union and the involution must satisfy at least one row.

| Action of the involution on the three fibers | Required divisibility |
|---|---|
| Fixes each fiber | $m\mid A_+$ |
| Interchanges two fibers | $4m\mid A_-$ |
| Does not preserve the partition | $d_++d_-=2D$ for integers $m\le d_\pm\le3m$ with $d_->m$, $d_+\mid A_+$ and $d_-\mid A_-$ |

At the scaled dyadic parameters $n=64$, $D=14$, $p=257$ an explicit union
passes the square test and fails all three rows. This is a strict separation
on the same degree pattern. The proof below is written mathematics with
a [reproducible integer computation](../../../scripts/probes/probe_quarter_split_involution_levels.py).
It gives no decision for the full production search and makes no additional
assumption about the existence of the announced number-field proofs.

## The two integers

The proof works for any odd $m\ge1$, $D=2m$, and prime $p>3D$ congruent to
$2\bmod 3$. Let $S$ be the full simple preimage of a set $S_0$ of $3m$
rational sites under a separable degree-two rational map $R$ over $\mathbb F_p$.
Take coordinates with all marked sites finite. For $L_B(X)=\prod_{b\in B}(X-b)$
let $C,C_0$ be the smooth projective curves given by
$y^3=L_S(x)$ and $z^3=L_{S_0}(w)$. Write $R=P/Q$ in reduced form.
Since $L_{S_0}(R)=cL_S/Q^{3m}$ for a nonzero scalar $c$, the map
$\pi:C\to C_0$ given by $w=R(x)$, $z=c^{1/3}y/Q^m$ is defined over the prime
field and has degree two. Its deck involution $\sigma$ lifts the involution
of $R$. Indeed $C$ is the compositum over the $w$ line of the quadratic and
cubic extensions, which are linearly disjoint. The lift commutes with the
geometric order-three automorphism $\delta$ scaling the cubic coordinate.

Put $J=\operatorname{Jac}(C)$, $J_0=\operatorname{Jac}(C_0)$ and
$P_-=\operatorname{im}(1-\sigma)\subseteq J$. The identities
$\pi^*\pi_*=1+\sigma$ and $\pi_*\pi^*=[2]$ give an isogeny
$J\sim J_0\times P_-$ over $\mathbb F_p$. Denote the Frobenius polynomials
of $J_0,P_-$ by $G_+(T^2),G_-(T^2)$ respectively. They are even because
both curves have $p^j+1$ points over every odd-degree extension, and the
polynomial for $P_-$ is the quotient of the other two. The degrees of
$G_+,G_-$ are $3m-2$ and $3m$, both odd. Reciprocity therefore forces
$G_+(-p)=G_-(-p)=0$, explaining the automatic square upstairs. Set
$$
 A_+=G_+'(-p),\qquad A_-=G_-'(-p).
$$

We use the usual pushforward, pullback, duality and Frobenius properties of
Jacobians and abelian varieties, as in Milne's [Jacobian Varieties](https://www.jmilne.org/math/articles/1986c.pdf)
and [Abelian Varieties](https://www.jmilne.org/math/CourseNotes/av.html).

## A level test with prime powers

Let $E$ be the elliptic curve $v^3=u(u-1)$ with origin at infinity. Its
Frobenius polynomial is $T^2+p$ by the same count. Suppose an abelian
variety $B$ with Frobenius polynomial $G(T^2)$ admits a surjection to $E$
over $\mathbb F_p$ whose connected kernel component $K$ contains an
$\mathbb F_p$-defined copy of $E[b]$ for $b$ coprime to $p$. Then
$b\mid G'(-p)$.

In fact the Frobenius polynomial of $K$ is $W(T^2)$ with
$G(U)=(U+p)W(U)$, since finite component groups disappear on rational
Tate modules. Cayley–Hamilton on the Tate modules gives $W(\mathrm{Frob}^2)=0$ on the prime-to-$p$ torsion of $K$. On the embedded $E[b]$, Frobenius squared acts by $-p$. Thus $[W(-p)]$ kills $E[b]$, giving $b\mid W(-p)=G'(-p)$.

## The mixed-label case

A partition supporting a pencil gives a degree-$D$ equivariant map
$f:C\to E$ over $\mathbb F_p$ by the [minimum-degree construction](quarter-split-trigonal.md).
The $3D$ branch points of $C$ map to the three elements of
$\operatorname{Fix}(\delta|_E)$, a cyclic group of order three. Use these
elements as labels. Write $F=f_*$, with dual $F^\vee=f^*$ under the canonical
principal polarizations. Then $FF^\vee=[D]$. The involution on $J$ is
self-dual, so $F\sigma F^\vee=[t]$ for an integer $t$. This also follows
by expanding $(F+F\sigma)(F+F\sigma)^\vee$ as a degree and using that
$\operatorname{End}(E)$ is torsion-free and a rational scalar endomorphism
is integral.

Assume $\sigma$ does not preserve the partition. Both maps
$h_\pm=f\pm f\sigma:C\to E$ are equivariant and have nonconstant labels on
the branch points. Indeed constancy there would give a single permutation
of all three labels by translation or negated translation. Their induced
homomorphisms are $H_\pm=F(1\pm\sigma)$ and their degrees are
$$
  \deg h_\pm=2(D\pm t)=2d_\pm.
$$
Each equivariant nonconstant map has degree at least $D$, since the three
target fixed points must receive all $3D$ marked source points. The two
degrees sum to $4D$, so each lies in $[D,3D]$ and is less than $p$.

**Both $H_\pm$ have connected kernel.** For either sign, translate one
marked source image to zero and factor through the quotient by the
connected kernel, giving a curve map to $E'$ followed by an isogeny
$\theta:E'\to E$. The kernel is smooth since $H_\pm H_\pm^\vee=[2d_\pm]$ has invertible
differential. Equivariance induces an order-three automorphism
$\delta'$ on $E'$ fixing the origin. Its fixed group has order three,
since $(1-\delta')(1-\delta'^{-1})=[3]$ and the two factors are dual.
The first curve map is equivariant, so again has degree at least $D$.
Thus $\deg\theta\le3$. An invariant kernel of order two would have a
nonzero fixed point of order two, impossible. A kernel of order three
would be pointwise fixed since the automorphism group of a cyclic group
of order three has order two. It would then be the entire fixed group,
so $\theta$ would collapse all the marked labels. This contradicts their
nonconstancy. Hence $\theta$ is an isomorphism. In particular
$H_\pm^\vee$ are embeddings.

Now take the following maps, where $\iota_\pm$ have source $E$.
$$
\begin{array}{c|cc}
 B & \phi:B\to E & \iota:E\to B\\ \hline
 J_0 & F\pi^* & \pi_*F^\vee\\
 P_- & F|_{P_-} & (1-\sigma)F^\vee
\end{array}
$$
Both $\phi$ have connected kernel, since $H_\pm$ factor through them by
surjections and the kernels of $H_\pm$ are connected. Both $\iota$ are
embeddings, as composing with $\pi^*$ or the inclusion into $J$ gives
$H_\pm^\vee$. Their composites $\phi\iota$ are $[d_+]$ and $[d_-]$.
The level test gives both divisibilities. This step uses no principal
polarization on the anti-invariant factor.

The bound on $d_-$ can be sharpened. Each of the six unmarked fixed points of $\sigma$ maps to zero under $h_-$. If $d_-=m$, the total degree $2d_-=D$ would leave only the marked preimages above the three fixed labels. Hence $d_-\ge m+1$.

## When the involution permutes the labels

If all labels are fixed, the degree-$D$ rational pencil is invariant
under the involution of $R$, since the three labelled fibers determine the
map uniquely. It descends to a pencil of degree $m$ on $S_0$. The induced
elliptic quotient there is optimal by the same fixed-point capacity
argument, now at the minimum degree. The level test gives $m\mid A_+$.

If two labels are interchanged, the permutation is $e\mapsto b-e$ on the
fixed group for some fixed $b$. The maps $f\sigma$ and $b-f$ agree after
quotienting the target by $\delta$, again by uniqueness of the three
fibers. Hence they differ by a power of $\delta$. Both maps are defined
over $\mathbb F_p$, and no nonidentity power is rational over this field.
Thus $F\sigma=-F$. Then $F^\vee E\subseteq P_-$ because
$(1-\sigma)F^\vee=2F^\vee$. The map $F$ has connected kernel by optimality
at degree $D$, so $F^\vee$ embeds $E$. In fact $F|_{P_-}$ has connected kernel. Translate $f$ by a fixed point of $\delta$ so that $f\sigma=-f$. The six geometric fixed points of $\sigma$ lie over the two branch sites of $R$. They are unmarked, so their images are in $E[2]\setminus\{0\}$, since all the points above the origin are marked. The $\delta$-action cycles the three nonzero images. Differences of fixed points therefore yield $\sigma$-fixed divisor classes with every image in $E[2]$. If $(1-\sigma)y\in\ker(F|_{P_-})$, then $2F(y)=0$. Subtracting such a class from $y$ shows that $\ker(F|_{P_-})=(1-\sigma)\ker F$ on geometric points. This proves connectedness, and the level test on $F^\vee E[D]$ gives $D=2m\mid A_-$.

One can obtain another factor of two. Write $K=\ker(F|_{P_-})^0$. Inside $K[2]$ the subgroups $F^\vee E[2]$ and $\pi^*J_0[2]$ intersect trivially. Here $\pi^*$ is injective since the double cover ramifies (a nontrivial kernel element would give a degree-two étale factor), so $\ker\pi_*=P_-$ is connected by duality. The second subgroup lies in $P_-$ by $\pi_*\pi^*=[2]$ and in $\ker F$ since $F\pi^*=0$. To check independence, the fixed classes $y$ above can be adjusted to fixed two-torsion by subtracting $\pi^*z$ with $2z=\pi_*y$. Their images under $F$ are unchanged. For any such fixed two-torsion class $v$ we have $\pi^*\pi_*v=2v=0$, hence $\pi_*v=0$. By duality of Weil pairings, $\pi^*J_0[2]$ is orthogonal to all these classes, while each nonzero $F^\vee e$, $e\in E[2]$, pairs nontrivially with one of them.

The first subgroup contributes two dimensions to the kernel of $\mathrm{Frob}^2+p$ modulo two. The second contributes at least two more. Indeed $G_+(-p)=0$ gives a rational $2$-adic nullspace of dimension at least two since $T^2+p$ is separable and its two roots occur in the characteristic polynomial. Reduction of the saturated integral kernel preserves this lower bound. Thus $16\mid\det(\mathrm{Frob}^2+p\mid T_2K)=A_-^2$. Together with odd $m\mid A_-$ this gives $4m\mid A_-$.

## A strict separation at 64 sites

Take $p=257$, $n=64$, $D=n/4-2=14$ and $R(x)=x^2$. With
$\zeta=3^4=81\bmod257$ of order 64, let $S_0$ consist of $\zeta^{2i}$ for
$$
 i\in\{0,1,2,3,4,5,7,8,9,11,13,14,16,17,18,19,20,23,26,27,29\}.
$$
The 42 sites above these 21 values pass the automatic square test. The
[integer probe](../../../scripts/probes/probe_quarter_split_involution_levels.py)
gives
$$
\begin{aligned}
 A_+ &=132407927291692588642611615038518913672119395,\\
 A_- &=5232477932821683663474431931137744411902145474772 .
\end{aligned}
$$
The computation even relaxes $4m\mid A_-$ to $m\mid A_-$ and
allows $d_-=m$ in the mixed case. Both integers are 2 modulo 7. No $d\in[7,21]$ divides $A_+$ while $28-d$ divides
$A_-$. Thus this union cannot support a split pencil with **any** labelling.

Run the probe from the repository root with Python 3 and NumPy.

    python3 scripts/probes/probe_quarter_split_involution_levels.py

### How the exact computation works

Let $q=p^{2j}$, $L=L_{S_0}$, and let $\chi$ and $\eta$ be the cubic and
quadratic characters on $\mathbb F_q$, extended by zero. The sums
$$
 B_\epsilon(j)=\sum_{x\in\mathbb F_q^\times}\eta(x)^\epsilon\chi(L(x)),
 \qquad \epsilon\in\{0,1\},
$$
are rational integers. Frobenius conjugates the cubic character to its
inverse and permutes the terms. Every nonzero element of the ground field
is a cube. Both curves have three points each over zero and infinity
in this extension. Their counts are $q+5+2B_0$ and $q+5+2(B_0+B_1)$ by
the number of square roots of $x$. Hence the $j$-th power sums of the
roots of $G_+$ and $G_-$ are $-2-B_0$ and $-B_1$, respectively. The probe
independently enumerates both curves at $j=1$ using $w^2=3$ to obtain
67,014 and 67,818 points.

Let $g=\deg G_\pm$, either 19 or 21. We need only $1\le j\le\lfloor g/2\rfloor$
by Newton identities and reciprocity. The Weil bound $g p^j$ for the
absolute power sums is strictly below $p^{11}/2$. It suffices to recover
$B_\epsilon(j)$ modulo $p^{11}$ and take the centered representatives of
the power sums. Here is an elementary transfer calculation for this modulus.

Use the unramified extension of $\mathbb Z_p$ with residue field $\mathbb F_q$
and lift nonzero field elements to the $(q-1)$-st roots of unity. Scale $L$
by $1/L(0)$ over the prime field, which leaves the cubic characters unchanged,
and lift the coefficients to integers with constant coefficient 1 to get $f$.
For a lifted $x$, put
$$
 a=(2p-1)/3,\qquad b=(p-2)/3,\qquad
 Z=\prod_{i=0}^{2j-1}f(x^{p^i})^{a_i},\qquad
 (a_0,a_1,a_2,\ldots)=(a,b,a,\ldots).
$$
Since $a+pb=(p^2-1)/3$, reduction gives $Z\bmod p=L(x)^{(q-1)/3}$
with the arguments interpreted in the residue field. Choose the cubic
character corresponding to this power. Its lift modulo $p^{11}$ is
$$
 Z\sum_{i=0}^{10}{-1/3\choose i}(Z^3-1)^i
 = \sum_{k=0}^{10}w_k Z^{3k+1}.
$$
For a unit this is the truncated binomial series of the inverse cube root
of $Z^3$ congruent to one, so the product is the unique cubic root of unity
with the right residue. At a zero, $Z$ already vanishes to order at least
$\min(a,b)\ge11$. The quadratic character contributes exactly $x^{(q-1)/2}$
on the lifted roots of unity.

For $l=3k+1$ and $e=a,b$ form the matrix
$$
 M_e(r,s)=[X^{ps-r-\epsilon(p-1)/2}]\,f(X)^{el}.
$$
For $M_a$ the row and column indices are $\epsilon,\ldots,ml$ and
$\epsilon,\ldots,2ml$, respectively. Reverse those ranges for $M_b$.
The contribution before multiplication by $w_k$ is
$(q-1)\operatorname{tr}((M_a M_b)^j)$. Indeed, summation over the roots of
unity retains exactly the exponents divisible by $q-1$. If $u_i$ are
the chosen exponents from $f^{a_i l}$ plus $\epsilon(p-1)/2$, this means
$\sum_i p^i u_i$ is divisible by $q-1$. It is equivalent to unique cyclic
integer carries $p r_{i+1}-r_i=u_i$. Explicitly $r_0$ is that sum divided
by $q-1$, and each rotated sum also gives an integer by invertibility of
$p$ modulo $q-1$. Since $\deg f=3m$, the even carries lie between
$\epsilon/2$ and $ml+\epsilon/2$, and the odd carries between $\epsilon/2$
and $2ml+\epsilon/2$. This proves the stated integer ranges and the trace
formula.

For $f^e=\sum_n c_n X^n$, logarithmic differentiation gives
$n c_n=\sum_{k=1}^{\deg f}((e+1)k-n)f_k c_{n-k}$ with negative subscripts
zero. Starting with $11+v_p((e\deg f)!)$ digits pays for every division by
$p$. Products of the resulting matrices use 26-bit digits and integer dot
products. Each convolution diagonal sums at most $4\cdot435$ products of
two such digits, strictly inside the signed 64-bit range. The recombination
uses arbitrary precision integers. The bound includes the zero index in the untwisted matrix. No floating point or enumeration of
partitions enters the calculation.
