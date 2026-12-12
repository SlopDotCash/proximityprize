# Large libraries of Paley matrices over almost every prime

Choose a library of pairs of rational projective sets before choosing the prime $p\in[P,2P]$. At a retained prime we may choose the pair, a common projectivity, both vertex weights and dense subsets after seeing $p$. For any fixed $\epsilon>0$, if each set has between $P^\epsilon$ and $\sqrt P$ points of polynomial height, **every library of size $O(P^\lambda)$ with $\lambda<1/2$** admits a power saving outside a power-saving exceptional set of primes. This conclusion uses the [externally verified Dirichlet zero-free half-plane, statement 3](https://math.mit.edu/~drew/grh/). A separate quadratic large sieve argument improves the exponents in the earlier [integer](paley-prescribed-prime-average.md) and [rational](paley-rational-prime-average.md) estimates without that input.

These are written proofs. The estimates allow prescriptions depending on $P$. The exceptional primes can depend on the entire prescribed library. They do not give a bound at every prime over all sparse sets. Only the final section assumes a uniform genus-two point count.

## Statements

Fix $0<\epsilon\le 1$. For each prescribed pair $A,B$, put $a=|A|$, $b=|B|$, with $a,b\ge P^\epsilon$. Use one of the following two settings.

| Setting | Matrix entry $M_p(x,t)$ | Height restriction | $h$ | $D$ for $H=P^C$ |
|---|---|---|---:|---:|
| Integers | $\chi_p(x-t)$ | Both sets in a common interval of diameter at most $H$ | 2 | $2C$ |
| Rational projective points | $\chi_p([x,t])$ | Primitive integer representatives of sup norm at most $H$ | 4 | $8C$ |

Here $[x,t]=x_1t_2-x_2t_1$ and $\chi_p$ is the Legendre symbol, zero at multiples of $p$. Integer sites correspond to $(x,1)$. Changing homogeneous representatives or applying a common projectivity over $\mathbb F_p$ multiplies the matrix by row signs, column signs and a global sign. Let $\bar A,\bar B$ be the sets of **distinct** reductions. Write $\bar M_p$ for the resulting matrix. At a good prime we claim
$$
       \|\bar M_p\|_{2\to2}\le \sqrt{|\bar A||\bar B|}\,P^{-\delta}.          \tag{1}
$$
In particular, weighted sums on subsets of sizes $a',b'$ with vertex weights bounded by one have magnitude at most $\sqrt{a'b'|\bar A||\bar B|}\,P^{-\delta}$. The same applies on any common projective image. For a single set with $A=B$, the [four-site identity](paley-four-site-rank.md) gives a proportion $1/4+O(P^{-4\delta})$ of singular principal four-site minors over $\mathbb F_3$. We prove the sharper trace estimate below.

For a **single pair** the number of primes where (1) can fail is bounded as follows. The $o(1)$ exponents allow a loss of any fixed positive power of $P$, with constants depending on the fixed parameters.

| Input | Sizes | Exceptional primes | Range for a saving |
|---|---|---:|---:|
| Quadratic large sieve, fixed $C>0$, $k=\lceil D\rceil$ | All | $P^{1-\epsilon/k+2h\delta+o(1)}$ | $0<2h\delta<\epsilon/k$ |
| Dirichlet zero-free half-plane, $\kappa=\min(\epsilon,1/2)$ | All | $P^{1-\kappa+2h\delta+o(1)}$ | $0<2h\delta<\kappa$ |
| Same Dirichlet input, $r=\lceil1/(2\epsilon)\rceil$ | $a,b\le\sqrt P$ | $P^{1/2+2hr\delta+o(1)}$ | $0<2hr\delta<1/2$ |

The two Dirichlet bounds allow **$\log(2H)=o(\log P\log\log P)$**, uniformly for the library. Fix a common height envelope before taking the limit. Constants and the starting threshold can depend on this envelope. For example $H=P^{\sqrt{\log\log P}}$ is allowed. Multiplying the exceptional bounds by the library size proves the simultaneous versions. In the last line take $2hr\delta<1/2-\lambda$. For larger sets the second line permits any $\lambda<\kappa$. There is no cost for the common projectivity or for the choices of weights.

As a concrete application, take two prescribed rational templates of polynomial height with $P^\epsilon\le a,b\le\sqrt P$. After seeing $p$, one can apply a **relative projectivity** to the second template represented by any integer matrix of sup norm $\le P^\rho$, invertible modulo $p$, for every fixed $\rho<1/8$. The $O(P^{4\rho})$ possible transforms have polynomial height after primitive normalization. For a matrix invertible modulo $p$, the common divisor removed from a transformed lift cannot contain $p$. Thus reduction commutes with the transformation there. An unrestricted common projectivity may follow.

For comparison, at $H=P$ the earlier integer exceptional exponent $1-\epsilon/4+8\delta$ becomes $1-\epsilon/2+4\delta$ by the sieve alone. The earlier rational exponent $1-\epsilon/16+8\delta$ becomes $1-\epsilon/8+8\delta$. The gain comes from applying a weighted dual sieve to a single correlation before taking its square.

## Reducing the trace to correlations

[Lean checks the four-row reduction](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourRowTransfer.lean)
for finite real matrices with entries bounded by one, including the contribution
of repeated row indices. The spectral and analytic estimates below are written proofs.

Work first with the matrix indexed by the **original labels**, retaining possible repetitions after reduction. Put
$$
 T_p=\frac{\operatorname{tr}((M_pM_p^*)^2)}{a^2b^2}
   =\frac1{b^2}\sum_{t,u\in B}
     \left(\frac1a\sum_{x\in A}M_p(x,t)M_p(x,u)\right)^2.
$$
For any positive even $h$, raise this mean to the power $h/2$, apply Jensen and expand. Summing over $t,u$ gives
$$
 \left(\frac{\|M_p\|_{2\to2}}{\sqrt{ab}}\right)^{2h}
 \le T_p^{h/2}
 \le \frac{\binom h2}{a}+
 \frac1{a^h}\sum_{\substack{\mathbf x\in A^h\\ x_i\ \mathrm{distinct}}}
       \left|\frac1b\sum_{t\in B}\chi_p(d_{\mathbf x}(t))\right|^2 .   \tag{2}
$$
Here $d_{\mathbf x}(t)$ is the product over $i$ of $x_i-t$ or $[x_i,t]$ respectively. The repeated tuples contribute at most $\binom h2 a^{h-1}$ terms of size at most one before normalization. The estimate retains the square of a single correlation, even with four or six rows. For $h=4$, [PaleyFourRowTransfer](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourRowTransfer.lean) proves the unnormalized matrix inequalities, including the cost of repeated rows. The [exact finite checks](../../../scripts/probes/probe_paley_large_libraries.py) cover the expansion at all three values of $h$, collisions of labels, projective transformations and the square-product moment identities. Run `python3 scripts/probes/probe_paley_large_libraries.py` from the project root.

Fix a distinct row tuple and discard zero values of $d_{\mathbf x}(t)$, keeping the denominator $b$. A tuple with no terms left contributes zero. For the two settings in the table these integers have magnitude at most $H^2$ or $16H^8$, respectively. In each case the maximum multiplicity $R$ of any **signed squarefree part** is $P^{o(1)}$ in the height ranges claimed above.

* For two integer rows use the [uniform Pell count](paley-prescribed-prime-average.md#multiplicity-of-a-squarefree-part). A fixed signed squarefree part $s$ forces $(2t-x-y)^2-4sz^2=(x-y)^2$. The proof there incurs at most a fixed power of the divisor count of $(x-y)^2$ times $O(\log(2H))$.
* For four rational rows use the [four-branch twist](paley-rational-prime-average.md#a-squareclass-with-four-prescribed-branch-points). A fixed square class gives an elliptic curve with rational two-torsion. Its model and the injective $X$-coordinate both have height at most a fixed power of $2H$. [Naccarato, Theorem 1.1](https://arxiv.org/pdf/2105.04032#page=2) therefore gives at most $\exp(O(\log(3H)/\log\log(10H)))$ points. The same bound covers the divisor estimate.

For growing $H$ with $\log(2H)\le\log P$, monotonicity bounds the exponent by $O(\log P/\log\log P)$. Above this range use $\log\log(2H)\ge\log\log P$ and the assumed growth of $H$. Both estimates are $P^{o(1)}$. All arguments below take the rows and the list of integers $d_j=d_{\mathbf x}(t)$ as fixed before the prime is chosen.

### Mixed integer and rational templates

If all column sites are integers of absolute value at most $H$, rational projective rows of height at most $H$ require only $h=2$ and $D=4C$. For distinct finite rows,
$$
 [x,t][y,t]=A_0t^2+B_0t+C_0=sz^2,\qquad
 (2A_0t+B_0)^2-4A_0sz^2=[x,y]^2\ne0.
$$
Here $s$ is the signed squarefree part and $A_0\ne0$. Removing square factors from $A_0s$ gives the same divisor and quadratic-unit count as in the integer case. The coefficient heights are polynomial in $H$. A row at infinity contributes at most $2/a$ more to the first term of (2) by omitting its pairs. In this variant keep the integer set on the column side when applying (5).

## A weighted dual quadratic sieve

Suppose $0<|d_j|\le cP^D$, with at most $b$ terms, $R=P^{o(1)}$, and $c,D$ fixed. For $k=\lceil D\rceil\ge1$,
$$
 \sum_{P\le p\le2P}
       \left|b^{-1}\sum_j (d_j/p)\right|^2
       \ll P^{o(1)}\left(Pb^{-1/k}+1\right).                     \tag{3}
$$
Here and below a sum indexed by $p$ is over odd primes. To prove (3), take arbitrary complex weights with $\sum_p|w_p|^2=1$ and estimate the pairing against $w$. Write each $d_j=\pm2^e q s^2$ with $q,s$ odd and $q$ squarefree. Let $N_q$ count the terms with that $q$. Then $\sum_q N_q\le b$ and $N_q\le4R$, allowing both signs and both parities of $e$. Quadratic reciprocity gives
$$
 \left|\sum_p w_p\sum_j (d_j/p)\right|
 \le 4\sum_q N_q U(q)+O_{c,D}(b),\qquad
 U(q)=\max_{\nu=1,3,5,7}
 \left|\sum_{p\equiv\nu\bmod 8}w_p(p/q)\right|.
$$
The error uses $|w_p|\le1$ and the bounded number of primes in the range dividing any one $s$. Set $(p/1)=1$.

For $Q=cP^D$ the crucial estimate is
$$
            \sum_{\substack{q\le Q\\q\ \mathrm{odd\ squarefree}}}
                  U(q)^{2k}\ll P^{k+o(1)}.                      \tag{4}
$$
The term at $q=1$ follows by Cauchy–Schwarz. For the other $q$, fix one residue class $\nu$ and raise the inner sum to the $k$-th power. Its coefficient $c_n$ at $n\le(2P)^k$ sums the products of weights over ordered prime tuples with product $n$. In [Heath-Brown's quadratic large sieve, Corollary 2](https://doi.org/10.4064/aa-72-3-235-275), the real primitive characters $(\cdot/q)$ have distinct conductors $q$. The arbitrary-index square-pair term satisfies
$$
 \sum_{mn=\square}|c_m c_n|
 \le (2k-1)!!\left(\sum_p|w_p|^2\right)^k.
$$
Indeed every prime in the combined tuple appears an even number of times. Pair the equal positions, sum over all pairings, and allow each pair to choose its prime independently. Since $Q+(2P)^k\ll P^k$, the sieve and summation over the four classes prove (4).

Hölder bounds $\sum_q N_q U(q)$ by
$$
 b^{1-1/(2k)}\left(4R\sum_q U(q)^{2k}\right)^{1/(2k)}
 \ll b^{1-1/(2k)}P^{1/2+o(1)}.
$$
Take the supremum over $w$, include the cofactor error, divide by $b$ and square. This proves (3).

At primes where $T_p>2^{-4}P^{-4\delta}$ (in particular whenever the labelled norm exceeds $\tfrac12\sqrt{ab}\,P^{-\delta}$), the last term of (2) is $\gg_h P^{-2h\delta}$ for large $P$, since $2h\delta<\epsilon$. Summing (3) over normalized row tuples bounds their number by
$$
          P^{2h\delta+o(1)}(P b^{-1/k}+1).                       \tag{5}
$$
One may take $b$ to be the larger size by transposition.

## High moments from the Dirichlet zero-free half-plane

For any fixed positive integer $r$, the height range $\log(2H)=o(\log P\log\log P)$ and the same multiplicity estimate give
$$
  \sum_{P\le p\le2P}
      \left|b^{-1}\sum_j (d_j/p)\right|^{2r}
   \ll P^{o(1)}\left(P b^{-r}+P^{1/2}\right).                    \tag{6}
$$
There are two ingredients.

**Counting square products.** Attach independent random signs to $-1$ and to each prime occurring in the $d_j$. Extend the signs completely multiplicatively and write $F=\sum_j \sigma(d_j)$. Orthogonality identifies $\mathbb E F^{2r}$ with the number of ordered $2r$-tuples of indices having square product in $\mathbb Q^\times$. Also $\mathbb E F^2\le bR$. On the sign cube each monomial reduces to the signs at the primes dividing the squarefree part, with an additional sign for negative arguments. The degree $L$ is at most
$$
  1+\max_j \omega(|d_j|)\ll 1+\frac{\log(3H)}{\log\log(10H)}=o(\log P)
$$
by the factorial lower bound for a product of distinct primes. The [low-degree Bonami–Beckner inequality, Chapter 9](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=247) gives
$$
 \mathbb E F^{2r}\le (2r-1)^{rL}(\mathbb E F^2)^r
             \le P^{o(1)} b^r .
$$
The constants depend on fixed $r$. No bound with $r$ growing with $P$ is claimed.

**A smoothed prime sum.** For every nonzero integer $d$, let $\xi_d(n)=(4d/n)$ be the Kronecker character modulo $4|d|$. It vanishes on even integers, agrees with $(d/p)$ at odd primes and satisfies $\prod_i\xi_{d_i}=\xi_{\prod_i d_i}$. It is principal precisely for positive square $d$. Choose a nonnegative smooth function $\phi$ of compact support in $(0,\infty)$ with $\phi\ge1$ on $[1,2]$. For a nonprincipal character $\xi$ of modulus $q$ and $0<\eta<1/4$ we use
$$
 \sum_{n\ge1}\Lambda(n)\phi(n/P)\xi(n)
      \ll_{\eta,\phi} P^{1/2+\eta}\log(3q).                     \tag{7}
$$

Here is a deduction of (7) from [the all-modulus Dirichlet statement](https://math.mit.edu/~drew/grh/), including imprimitive characters. In the disk centered at $2+it$ of radius $3/2-\eta/4$ the $L$-function has no zeros. Partial sums of the character are bounded by $q$ by periodicity. Partial summation therefore gives $|L(s,\xi)|\ll q(3+|t|)$ there. Choose the branch of its logarithm agreeing with the uniformly bounded Euler-product logarithm at the center. Borel–Carathéodory on the disk of radius $3/2-\eta/2$ bounds the modulus of this logarithm by $O_\eta(\log(q(3+|t|)))$. Cauchy's estimate on the disk of radius $3/2-\eta$ gives the same order for $L'/L$. Mellin inversion expresses the sum in (7) on the line $\Re s=2$ with integrand $-(L'/L)(s,\xi)P^s\widehat\phi(s)$. Move to $\Re s=1/2+\eta$. Rapid vertical decay of the Mellin transform justifies the shift and gives (7).

For $P$ large, the left side of (6) is bounded by
$$
 \sum_{n\ge1}\Lambda(n)\phi(n/P)
       \left(b^{-1}\sum_j\xi_{d_j}(n)\right)^{2r}.
$$
Expand this nonnegative majorant. The tuples with square product cost $O_\phi(P\log P)$ each before normalization and number at most $P^{o(1)}b^r$. For all other tuples use (7), with $\log(3q)=O_r(\log(2H))=P^{o(1)}$. Since $\eta$ can be arbitrarily small, (6) follows.

Apply Jensen to the $r$-th power of the last term in (2), padding the average by zeros on repeated rows. Using (6) gives the labelled exceptional bound
$$
             P^{2hr\delta+o(1)}\left(P b^{-r}+P^{1/2}\right)       \tag{8}
$$
at the half threshold of (5), provided $2h\delta<\epsilon$. Use $r=1$ for the second line of the table or $r=\lceil1/(2\epsilon)\rceil$ for the third.

## Passing to distinct reductions

For $s$ chosen labels on one side, a pair of distinct labels collides only at primes dividing their nonzero difference or determinant, of absolute value at most $\max(H,2H^2)$. There are $P^{o(1)}$ such primes per pair. If fewer than $s/2$ distinct residues survive, the number of ordered colliding pairs of distinct labels exceeds $s$ by Cauchy–Schwarz. Thus half-survival fails at most $sP^{o(1)}$ times. If both full sets retain at least half their labels, restrict the labelled matrix to one representative per residue. The half threshold in (5) and (8) gives (1).

For $a,b\le\sqrt P$ the cost of this argument is at most $P^{1/2+o(1)}$, as required for the third line. For unrestricted sizes let $\theta=\epsilon/k$ in the sieve case or $\theta=\kappa$ in the Dirichlet case. We have $\theta\le\min(\epsilon,1/2)$ in either feasible regime. Indeed if $k=1$, the integer diameter allows only $O(P^{1/2})$ sites, and rational height $P^C$ with $8C\le1$ gives $O(P^{1/4})$ primitive representatives. Cut each set down, if necessary, to
$$
                    s_0=\lceil16P^{1-\theta+2\delta}\rceil
$$
labels before choosing $p$. Half-survival of these two test sets costs at most $P^{1-\theta+2\delta+o(1)}$ exceptional primes. If either set was cut, the surviving sizes of the full sets have product at least
$$
                    (s_0/2)(P^\theta/2)\ge 4P^{1+2\delta}.
$$
The [full projective conference matrix](paley-production-spectrum.md#every-projective-image-including-its-pole) has norm $\sqrt p$, proving (1) in that case. If neither set was cut, apply the half-threshold argument. This proves the stated estimates for distinct reductions.

For $A=B$ the normalized fourth trace of the distinct reductions is at most $P^{-4\delta}$ outside the same exceptional sets. Without truncation, restricting to representatives can only decrease the unnormalized trace, since compression on the left and right does not increase any singular value. The change of normalization costs at most $16$. With truncation and $n=|\bar A|\ge s_0/2$, the conference estimate and the Frobenius norm bound give
$$
 \bar T_p \le p/n^2\le P^{-1+2\theta-4\delta}/32\le P^{-4\delta}.
$$
In either case $1/n=O(P^{-4\delta})$, proving the four-site claim.

One can also optimize the Dirichlet bound for larger templates at a specified saving. Use the cutoff $\lceil16P^v\rceil$, where $v=\max(1/2+\delta,1-\epsilon+2\delta)$. Then $v+\min(v,\epsilon)\ge 1+2\delta$, so the same conference argument applies. Equations (2) and (8), together with half-survival, give exceptional exponent
$$
 \max\{v,\ \max(1-r\epsilon,1/2)+2hr\delta\}+o(1)
$$
for every fixed $r\ge1$ integral with $2h\delta<\epsilon$. For example $\epsilon=1/4,h=4,r=2,\delta=1/128$ gives $49/64$ in place of $13/16$ for the operator bound.

## A conditional extension to much larger heights

For all fixed moments under weak Bombieri–Lang see the later
[square-product bound](paley-square-fibers.md). It permits libraries
of exponent $\lambda<1/2-\alpha$ in the height range below.

The [uniform twist argument](paley-uniform-twist-grid.md) now permits
degree six at every order. See the [arithmetic assessment](december-arithmetic-transfer.md)
for the resulting bound over fields of bounded degree.

Assume a constant bound for the number of rational points on any smooth projective geometrically integral genus-two curve over $\mathbb Q$. This is the relevant specialization of the Count part of UniformMordellCountSharp in the [statement archive](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/). This point bound is an **additional assumption** here.

For $H\le\exp(P^\alpha)$, $0<\alpha<1/2$, take $h=6$ for projective rational labels. Each fixed nonzero square class of $\prod_{i=1}^6[x_i,t]$ cuts out a quadratic twist of the double cover of the projective line branched at the six distinct $x_i$. In a rational affine chart avoiding those branch points at infinity the equation is $y^2=c\prod_i(z-z_i)$ for suitable $c\ne0$. Changing lifts scales the product in the column variable by a sixth power. Riemann–Hurwitz gives $2g-2=-4+6=2$. Every admissible rational column has a rational lift to the smooth model, and distinct columns have distinct images on the base. The assumed point bound thus gives $R=O(1)$.

Use $r=1$ in the proof of (6). The elementary count $\mathbb E F^2\le bR$ suffices without any restriction on the degree of $F$. Now $\log(3q)\ll P^\alpha$ in (7), so (2) gives
$$
 \frac1{\#\{p\in[P,2P]\}}\sum_{P\le p\le2P} T_p^3
     \ll P^{o(1)}\left(a^{-1}+b^{-1}+P^{-1/2+\alpha}\right).        \tag{9}
$$
This uses the prime number theorem for the denominator. For $a=b=m$ it saves a factor $m^{1/3}$ in the mean of $T_p$ when $m\le P^{1/2-\alpha}$. The number of exceptional labelled primes is at most $P^{12\delta+o(1)}(P/a+P/b+P^{1/2+\alpha})$ by Markov. For distinct reductions the direct half-survival argument adds $O((a+b)P^\alpha)$ exceptional primes, which the displayed bound absorbs if $a,b\le\sqrt P$. This conditional extension still fixes the rational labels before varying the prime.
