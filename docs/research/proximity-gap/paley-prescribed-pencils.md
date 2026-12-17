# Quadratic pencils through any prescribed denominator

Fix an odd prime $p$, a nonzero homogeneous binary quadratic $D$ and a prescribed set $A\subseteq\mathbb P^1(\mathbb F_p)$ of $m>0$ sites at which $D$ does not vanish. Complete $D$ to a basis $D,P_0,P_1$ of the quadratic forms. For $t\in\mathbb P^1$ put
$$
 f_t(a)=\frac{P_0(a)+tP_1(a)}{D(a)},\qquad f_\infty(a)=P_1(a)/D(a),
 \qquad X_t=f_t(A).
$$
The parameters enumerate the $p+1$ pencils through $[D]$. Changing the basis reindexes the pencils and applies invertible affine changes to their output coordinates. In particular $D=Y^2$ gives the shifted squares $\{(a-t)^2:a\in A\}$ up to invertible affine changes of output and reindexing, together with one linear map.

## Two estimates with different quantifiers

Let $0<\epsilon\le1/2$ be fixed and $m\ge p^\epsilon$. In both statements the partner $B\subseteq\mathbb F_p$ and its real weights $|h|\le1$ may depend on $t$.

1. For all but $O_\epsilon(p^{1-\epsilon/2})$ parameters, for **every** $|B|\ge p^\epsilon$,
   $$
     \left|\sum_{x\in X_t,y\in B} h(y)\chi(x-y)\right|
          \le 4p^{-\epsilon/(4k)} |X_t||B|,\quad k=\lceil1/\epsilon\rceil.
   $$
2. For all but $O_\epsilon(p^{1-\epsilon})$ parameters, for **every** $|B|\ge p^{1/4+\epsilon}$ and **every** real $|w|,|h|\le1$,
   $$
     \left|\sum_{x\in X_t,y\in B} w(x)h(y)\chi(x-y)\right|
          \le 2p^{-\epsilon/(4r)} |X_t||B|,\quad r=\lceil 3/(2\epsilon)\rceil.
   $$

The second statement allows the source weights to depend on the parameter and the entire matrix. Its proof needs an estimate for the average of the squared trace of a moving family of curves. The [previous pencil average](paley-pencil-moments.md) has more freedom to vary the denominator.

## Why one fixed source is easier

Keep the multiplicities of the image and fix any real $|u(a)|\le1$ before choosing $t$. Put $R_t(y)=\sum_{a\in A}u(a)\chi(f_t(a)-y)$. Then
$$
                 \sum_{t,y}|R_t(y)|^{2k}\ll_k p^2m^k+pm^{2k}.          \tag{1}
$$
Indeed the classes $[P_t-yD]$ partition all projective quadratic classes except $[D]$, where $P_t$ is the numerator. Include the omitted nonnegative term after absorbing $\chi(D(a))$ into $u(a)$. Expand the power and use the [degree-two Euler product](paley-pencil-moments.md#proof-of-the-moment-theorem) $2\Sigma_2=S_1^2+S_2$. For tuples with some odd multiplicity the two complete-sum bounds give $O_k(p)$, including the site at infinity by projective invariance in even degree. All-even tuples cost $O_k(p^2m^k)$ in total by pairing.

With $h_0=p^{-\epsilon/(4k)}$, at most $O_\epsilon(p^{1-\epsilon/2})$ values of $t$ have moment exceeding $h_0^{2k}m^{2k}p^\epsilon$. For all others Hölder gives the desired bound with multiplicity and constant one. To get the set version use $u=1$. Each fiber has size at most two, and any pair of distinct sites coincides at exactly one parameter. The latter follows because equality of the two normalized evaluations gives a nonzero linear functional on the two-dimensional quotient by $D$. Thus
$$
                \sum_t(m-|X_t|)=\binom m2,\qquad |X_t|\ge m/2 .
$$
If $m<p^{1-\epsilon+2\delta}$ with $\delta=\epsilon/(4k)$, the fraction of parameters losing more than $m h_0$ sites is $O(p^{-\epsilon+3\delta})=O(p^{-\epsilon/2})$. Deleting those duplicates costs at most $m h_0|B|$ at each remaining parameter. If $m\ge p^{1-\epsilon+2\delta}$, Paley orthogonality gives a relative bound $\sqrt{p/(|X_t||B|)}\le \sqrt2p^{-\delta}$ directly.

## The signed estimate

Define $c_{t,y}(a)=\chi(f_t(a)-y)$, $c_{t,\infty}=1$, and let
$$
 V_r(t)=\sum_{\substack{y,z\in\mathbb P^1\\y\ne z}}
     \left(m^{-1}\sum_{a\in A}c_{t,y}(a)c_{t,z}(a)\right)^{2r}.
$$
We will prove the following written bound for every fixed $r\ge2$,
$$
                    \mathbb E_t V_r(t)\ll_r \sqrt p+p^2m^{-r}.         \tag{2}
$$
With the specified $r$, Markov gives $V_r(t)\le p^{1/2+\epsilon}$ outside the claimed exceptional set. The [off-diagonal Gram inequality](paley-pencil-moments.md) bounds the squared operator norm on a partner of size $b$ divided by $mb$ by
$$
      b^{-1}+(V_r(t)/b^2)^{1/(2r)}\le 2p^{-\epsilon/(2r)}.
$$
Restricting to one row per image point costs at most a factor two in the squared normalization. This proves the second assertion.

## Collision patterns in a pencil

For a bounded number of distinct sites consider their moving images $r_i=f_T(a_i)$ over $\overline{\mathbb F}_p(T)$. They are affine linear functions of $T$. A pair coincides once on the parameter line, interpreting infinity in the other numerator chart. At any given parameter the coincident pairs form a matching by the fiber bound. Every collision is simple since the difference is a nonzero linear form in the parameter coordinates.

We need the following ordering for every even subtuple of $N$ distinct sites with $4\le N\le 2r$. Write them as $0,\ldots,N-1$. At the collision of $0$ and $j$ for $1\le j\le N-2$, all other coincident pairs must have indices in $\{1,\ldots,j-1\}$. It suffices to partition $A$ into $O_r(1)$ parts with this property on each part. Indeed if $m_i$ are the part sizes and $L$ the number of parts, the power inequality gives
$$
         V_r(t)\le L^{2r-1}\sum_i(m_i/m)^{2r}V_{r,i}(t).
$$
The term with $m_i^{-r}$ sums to $O_r(m^{-r})$ after weighting.

Here is such a partition. A projective change in the source and a basis change in the pencil parameter may be made over the algebraic closure for this ordering argument. They preserve which pairs collide together.

* For a double root take it to infinity. The sites are finite field elements $z_i$ and the maps are $z^2+Tz$. Collisions are labeled by $z_i+z_j$.
* For distinct roots take the roots to zero and infinity. The maps are $z+T/z$, and the collision labels are $z_i z_j$. For split $D$ the sites lie in $\mathbb F_p^\times$. For nonsplit $D$ take $z=(x-\alpha)/(x-\alpha^p)$ for the conjugate roots, sending infinity to one. The sites lie in the cyclic norm-one group of order $p+1$.

Thus coincidences of labels are equalities of sums in a cyclic group of order $q=p,p-1$ or $p+1$, using exponents in multiplicative cases. Represent the cyclic coordinates by $0,\ldots,q-1$ and split them at $\lceil q/2\rceil$. Within either part, any two pair sums differ by at most $2(\lceil q/2\rceil-1)<q$. Thus equalities of pair sums in the group are integer equalities. Order the representatives increasingly. For the sum of the first and the $j$th representative, any other pair giving that sum has both indices strictly between them. This proves the ordering, even in the presence of simultaneous collisions.

## Why the moving trace is irreducible

Fix the ordered $N=2g+2$ sites in one part. Work on the parameter line away from infinity and the collision parameters. Consider the smooth projective family
$$
                     C_T:\quad y^2=\prod_{i=0}^{N-1}(x-r_i(T)).
$$
One can choose the parameter chart over $\mathbb F_p$ with infinity outside the collision set for $p$ sufficiently large relative to $r$. A chart change scales and translates all outputs together away from its pole. An affine change of $x$ scales the product by an even power, so the smooth curve and the complete projective trace are unchanged. Only $O_r(1)$ fibers need be omitted.

Write $*=N-1$, $c=\prod_{i\ne *}(r_*-r_i)$. Put $z=1/(x-r_*)$, $u=cz$ and $Y=c^g y z^{g+1}$. Then
$$
                  Y^2=\prod_{i\ne *}(u-u_i),\qquad
                  u_i=c/(r_i-r_*).
$$
This monic odd-degree model is over $\overline{\mathbb F}_p(T)$. At each of the selected collision parameters, $c$ and every $r_i-r_*$ are units by the ordering. Thus $u_i-u_l$ has valuation one on a matched pair and zero otherwise.

Let $J$ be the generic Jacobian. Its $2$-torsion is generated by the $2g+1$ classes $W_i=(u_i,0)-\infty$ with the sole relation $\sum_i W_i=0$. Each is rational over the geometric function field. For an inertia element $\sigma$ at a selected collision, the map
$$
                          N_\sigma=(\sigma-I)/2\bmod 2
$$
on the $2$-adic Tate module acts on $W_i$ by taking a half of $W_i$ and subtracting it from its Galois conjugate. This is independent of the half because $J[2]$ is fixed.

Take $\sigma$ inducing the sign change on a square root of a local uniformizer. All units have square roots over the strictly henselian local field since $p$ is odd. In the explicit halves of $W_i$ the coordinates are choices of $\sqrt{u_i-u_l}$. Only the coordinate for its partner $l$ changes sign if $i$ is matched. The $i$th coordinate is zero, so the change is also obtained by flipping the even pair $\{i,l\}$. By [Zarhin, `1 and Theorem 4.5](https://arxiv.org/pdf/1807.07008#page=11), this adds $W_i+W_l$ to that half. The parametrization is Galois equivariant by its explicit polynomial formulas. Consequently
$$
 N_\sigma W_i =
 \begin{cases} W_i+W_l &\text{if $i$ is paired with $l$},\\
                0 &\text{if $i$ is unmatched}. \end{cases}             \tag{3}
$$

Use the basis $e_i=W_0+W_i$ for $1\le i\le 2g$. It is independent by the single relation and the odd number of generators. In characteristic two the operator for the collision of $0$ and $j$ acts by
$$
  L_j x=\left(\sum_i x_i-x_j\right)e_j
       +\sum_{\{a,b\}\in M_j}(x_a-x_b)(e_a-e_b),                     \tag{4}
$$
where $M_j$ consists of the other matched pairs, all strictly earlier than $j$.

These operators have no common proper nonzero invariant subspace over **any** extension of $\mathbb F_2$. In a nonzero vector $x$ choose the first $j$ with $x_j\ne\sum_i x_i$. Such an index exists since the dimension $2g$ is even. The extra terms of (4) vanish, so the subspace contains $e_j$. If $j\ne1$, applying $L_1$ gives $e_1$. Inductively $L_j e_1$ for $j>1$ equals $e_j$ plus earlier coordinates. This generates the entire space.

It follows that the geometric representation on the rational Tate module is absolutely irreducible. A putative proper nonzero invariant subspace over $\overline{\mathbb Q}_2$ is defined over a finite extension by choosing a basis. Its intersection with the extended Tate lattice is saturated and stable under $(\sigma-I)/2$, since the operator is integral and preserves the rational subspace. Reduction modulo the maximal ideal would give a proper nonzero invariant subspace for (4). This contradicts the preceding paragraph. The same irreducibility holds for the dual representation on first cohomology.

## Returning from the trace to the matrix

For the smooth fibers put
$$
             S(t)=1+\sum_{y\in\mathbb F_p}\prod_{i=0}^{N-1}\chi(r_i(t)-y).
$$
The two rational points at infinity give $S(t)=-\operatorname{Tr}(\mathrm{Frob}_t\mid H^1(C_t))$. The normalized trace $-S(t)/\sqrt p$ comes from the smooth proper first cohomology sheaf after a constant weight normalization. Its rank is $N-2$. Its geometric conductor is bounded in terms of $r$ alone. In fact there are at most $1+\binom N2$ excluded parameters, and the image on the Tate lattice is trivial modulo two, hence pro-$2$. Wild inertia is pro-$p$ and acts trivially. All Swan conductors therefore vanish.

By the self-correlation estimate for a geometrically irreducible sheaf of weight zero [Fouvry, Kowalski and Michel, Theorem 4.1(2)](https://people.math.ethz.ch/~kowalski/trace-functions-pisa.pdf#page=13),
$$
                   \sum_{t\ {\rm smooth}} S(t)^2=p^2+O_r(p^{3/2}).     \tag{5}
$$
Here deleting boundedly many parameters costs $O_r(1)$ on the normalized scale, using the weight bound for middle-extension stalks. Equivalently, apply the trace formula on the smooth open set to the endomorphism sheaf. The scalar endomorphisms give the sole top-degree contribution by geometric irreducibility and purity. The first compactly supported cohomology has bounded dimension by tameness and the Euler characteristic formula, and its Frobenius eigenvalues have absolute value at most $\sqrt p$.

Expand the Gram power on a uniformly sampled ordered $2r$-tuple of sites. The gross sum, including the diagonal, is the expected square of $1+\sum_y\prod_i\chi(f_t(a_i)-y)$. Its diagonal is exactly $p+1$ minus the expected number of distinct images in the tuple. Separate two cases.

* At each fixed $t$ the probability that all **image** multiplicities are even is at most $(2r-1)!!(2/m)^r$, by pairing equal images and using the fiber bound. These cases cost $O_r(p^2m^{-r})$ after averaging. This includes pairs of different original sites that coincide only at $t$.
* Otherwise the original tuple has a positive even number $N$ of odd sites. Off the collision set of all its distinct sites, deleting the even sites changes the complete trace by at most $2r$. For $N\ge4$ this costs $O_r(\sqrt p)$ after squaring by the curve bound. Equation (5) bounds the average squared trace over those parameters, with normalization by $p+1$, by $p+O_r(\sqrt p)$. For $N=2$ the cleaned trace vanishes by the two-point identity. At the $O_r(1)$ remaining parameters with some odd image multiplicity the [ordinary complete tuple bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives squared trace $O_r(p)$, contributing $O_r(1)$ to the average.

Subtract the diagonal, at least $p+1-2r$, and apply the bounded partition estimate. This proves (2).

## Parameter-dependent source weights

There is an intermediate case between (1) and arbitrary signs. Prescribe a list of $L$ rules. Each rule assigns to every $a\in A$ a real constant $|u_a|\le1$ and a polynomial $Q_a(T)$ of degree at most $d$. Output the row weights $u_a\chi(Q_a(t))$, retaining repeated rows. For a single rule and fixed $k\ge2$ one has
$$
 \frac1p\sum_{t,y\in\mathbb F_p}
 \left|\frac1m\sum_{a\in A}u_a\chi(Q_a(t))\chi(f_t(a)-y)\right|^{2k}
       \ll_k 1+d+p m^{-k}.                                         \tag{6}
$$
First split the source as in the proof of (2) and apply convexity. In each part expand the power and fix a tuple. Its extra factor is a bounded constant times $\chi(Q(t))$ with $Q=\prod_i Q_{a_i}$ of degree at most $2kd$. A zero polynomial gives no contribution. Tuples with every source multiplicity even contribute $O_k(pm^{-k})$ in total after recombination. For the other tuples the boundedly many collision parameters cost $O_k(1)$ after averaging. Away from collisions, deleting even sites and adding the infinity term costs $O_k(1)$, and for two odd sites the cleaned trace is zero.

For at least four odd sites tensor the weight-one sheaf above with the quadratic Kummer sheaf of $Q$ off the zeros and poles. Geometric irreducibility persists on the smaller open set and under a rank-one twist. The rank is at least two, so the top compactly supported cohomology vanishes. The tame Euler characteristic gives first cohomology dimension $O_k(1+d)$, and the weight bound on this group is $p$. Thus the twisted trace sum is $O_k((1+d)p)$, giving (6).

For $m\ge p^\epsilon$, $k=\lceil1/\epsilon\rceil$ and $L(1+d)\le p^{\epsilon-\eta}$ with $0<\eta\le\epsilon$, the exceptional fraction is $O_\epsilon(p^{-\eta/2})$ at relative threshold $p^{-\eta/(4k)}$ for partners of size at least $p^\epsilon$. This follows by Hölder, Markov and a union bound. Both the rule and the partner can be selected after seeing the parameter. One can also choose any linear combination of these rules with sum of absolute coefficients at most one. This includes taking $Q_a(t)$ to be the numerator of $f_t(a)-y_0$ for a prescribed $y_0$.

## Why the two parts matter

For either distinct-root denominator and $p\ge17$, take three sites in the cyclic group with coordinates $1,\gamma,\gamma^3$ for a generator $\gamma$, and include their negatives. Opposite sites have exponents differing by half the group order. For the split case the images are opposite pairs under $z+T/z$. In the nonsplit case choose $\nu\ne0$ with $\nu^p=-\nu$ and use the rational output coordinates $z+1/z$ and $\nu(z-1/z)$. These likewise change sign on negating $z$.

Write the six moving images as $\pm r_0,\pm r_1,\pm r_2$ and $F(u)=\prod_i(u-r_i^2)$. At smooth parameters $y^2=F(x^2)$ has two genus-one quotients, given by $u=x^2$ with second coordinate $y$ or $xy$. The corresponding equations are $y^2=F(u)$ and $v^2=uF(u)$. Pullback from each gives a rank-two subspace of the four-dimensional first cohomology, since trace after pullback is multiplication by two. The involution $x\mapsto-x$ acts by opposite signs on these subspaces. In particular the unpartitioned family can be reducible. On traces the same splitting reads
$$
 1+\sum_x\chi(F(x^2))=\sum_u\chi(F(u))+
                       \left(1+\sum_u\chi(uF(u))\right),
$$
by counting the square roots of $u$. The two intervals separate the members of every opposite pair.

## Checks and remaining problem

Lean verifies [irreducibility of the triangular family (4)](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCollisionOperators.lean) given the earlier-index condition. The [exact verifier](../../../scripts/probes/probe_paley_collision_operators.py) checks full matrix-algebra generation in 167 short configurations with 4 to 10 branch points. It also checks the pencil partition, fiber counts and the moment expansion including coinciding images. The geometric argument, use of the external theorems, and asymptotic conclusions are written proofs.

The $\sqrt p$ remainder in (2) permits a partner of size $p^{1/4}$ to have large signed discrepancy. More importantly, the original linear map is a single parameter of the shifted-square pencil, and the bound allows that parameter to be exceptional. Neither conclusion proves unrestricted discrepancy.
