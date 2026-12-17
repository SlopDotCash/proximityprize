# What a shared signed interpolation space remembers

The [signed Wronskian](paley-signed-square-root.md) estimates contacts one signing at a time. A natural way to try to pay its degree once is to take a basis of the span of all the signed coefficient spaces. Two columns in fact retain the absolute Gram entry exactly. The full span only detects a class of proportional rows larger than half of the row set. We prove both facts and give sign tables in which every span on at least three columns is full even though all pair correlations are large.

## A dimension formula

Let $A$ consist of $a\ge2$ distinct elements of an odd prime field. Set $h=\lfloor a/2\rfloor$, $k=a-h$ and $c_u=1/\prod_{v\in A\setminus\{u\}}(u-v)$. For a sign vector $w$ on $A$ take the coefficient space
$$
        C_w=\{(c_u w_u P(u))_{u\in A}:\deg P<h\}.
$$
For $a\le(p+1)/2$, its realization by shifted powers $z\mapsto\sum_u z_u(X-u)^N$, $N=(p-1)/2+k-1$, is injective. The first $a$ coefficients in descending order give a Vandermonde matrix times nonzero binomial factors, since $a-1\le N<p$.

For any nonempty family $\mathcal W$ of sign vectors, call rows $u,v$ equivalent when the two vectors $(w_u)_{w\in\mathcal W}$ and $(w_v)_{w\in\mathcal W}$ agree up to one overall sign. Let $g$ be the largest class size. Then
$$
       \operatorname{codim}_{\mathbb F_p^A}\sum_{w\in\mathcal W} C_w
                               =\max(g-h,0).                            \tag{1}
$$

Indeed $C_w^\perp$ consists of $(w_u Q(u))_{u\in A}$ with $\deg Q<k$. Orthogonality follows by extracting the coefficient of $X^{a-1}$ in Lagrange interpolation for $PQ$, then equality follows by dimension. Fix a base signing $v$. For a nonzero vector in every orthogonal complement write $v_u Q(u)=w_u Q_w(u)$. Squaring gives $Q^2=Q_w^2$ since both degrees are at most $2k-2<a$ and the values agree at all $a$ sites. Consequently $Q_w=\pm Q$ as polynomials. All rows of the support are equivalent, and there are at least $a-k+1=h+1$ such rows.

There is at most one class $U$ this large. Conversely any $Q$ of degree below $k$ vanishing outside $U$ works, by choosing one relative sign for each $w$ on $U$. These polynomials are precisely the multiples of $\prod_{u\notin U}(X-u)$ of degree below $k$, with dimension $k-(a-g)=g-h$. This proves (1). [Lean verifies polynomial rigidity and the majority implication](../../../ArkLib/Research/ProximityGap/Frontier/PaleySharedSpan.lean).

## Two columns

For a matrix $M$ of signs let $r_{bt}$ be the codimension for its two columns $b,t$. The two row classes correspond to agreement and disagreement. Their larger size is $(a+|G_{bt}|)/2$, where $G=M^\top M$ over the integers. Thus
$$
           |G_{bt}|=2r_{bt}-(a\bmod 2),\qquad
           \operatorname{tr}(G^2)=\sum_{b,t}(2r_{bt}-(a\bmod2))^2.      \tag{2}
$$
In particular (2) recovers the signed fourth trace for disjoint Paley rectangles, including repeated columns in the sum. The interpolation spaces use the prime field. The codimensions in (2) are integers, so no modular lifting of the trace is needed.

## Losing all the pair information at once

Take $r\ge3$, index the rows by $(x,y)\in(\mathbb F_2^r)^2$ and the columns by $j\in\mathbb F_2^r$ with first bit one. Thus $a=4^r$, $b=2^{r-1}$. Use arbitrary distinct row labels in a prime field with $p>2a$. Compare the following two sign tables, where exponents use binary arithmetic.
$$
         M_{(x,y),j}=(-1)^{j\cdot x},\qquad
         N_{(x,y),j}=(-1)^{(j\cdot x)(j\cdot y)} .
$$
Any three distinct column labels are linearly independent over the binary field. They are distinct and nonzero, and the sum of three has first bit one. Thus three entries at a uniform row are independent in each table. The probabilities of a positive entry are respectively $1/2$ and $3/4$.

For any triple in $M$ each pattern up to global sign occurs on exactly $a/4$ rows. For $N$ the largest class consists of the two constant patterns, occupying $((3/4)^3+(1/4)^3)a=7a/16$ rows. Additional columns only refine these classes. Even after restricting to **any** set of at least $7a/8$ rows, every span on at least three columns is full for both tables by (1). For one column the dimension is always $h$ on the original rows.

Yet $M^\top M=aI$ while every off-diagonal Gram entry for $N$ is $a/4$, and the mean of $N$ is $1/2$. The ratios of their fourth traces to $a^2 b^2$ are $1/b$ and $1/b+(b-1)/(16b)$. Thus even a collection of full-span determinants on all these large row restrictions and all column subsets of size at least three loses a constant fraction of the normalized fourth trace. In a full span the polynomial subspace is fixed and the Wronskian changes by at most a nonzero scalar under basis change.

These are sign tables testing a proposed inference from dimensions. They do not exhibit a biased Paley rectangle. The argument leaves open restrictions to fewer rows, coupling the pair spaces in (2) without taking their sum, and linear combinations of different determinants.

The [exact probe](../../../scripts/probes/probe_paley_shared_span.py) compares ranks over prime fields with (1) and (2) for Paley columns, then checks the two binary examples at $a=64$, $b=4$.
