# Testing one sign at one size in both prime classes

Let $p$ be an odd prime, $S_{ij}=\chi(i-j)$, and write $S(A,B)$ for its
sum on a rectangle. Use the [complete cubic residue score](paley-one-set.md)
$D(U)$, counting ordered triples and assigning zero to repeated labels.
On distinct triples it is the majority sign for graph primes and
$1-4\mathbf 1_{\rm cyclic}$ for tournament primes.

Suppose $\epsilon\ge0$ and for every set $U$ of size **exactly** $L$,
$$
                  D(U)\le\epsilon L(L-1)(L-2).                    \tag{1}
$$
Both conclusions hold for all pairs of sets $A,B$ of size at least $L$,
including unequal and overlapping pairs.

| Prime and size | Upper bound on $\lvert S(A,B)\rvert/(\lvert A\rvert\lvert B\rvert)$ | Lean proof |
|---|---:|---|
| $p\equiv1\bmod4$, $21\le L\le p/10$ | $12\epsilon$ | [graph_one_size](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGraphSlice.lean) |
| $p\equiv3\bmod4$, $3\le L\le p$ | $\tfrac52\sqrt{\epsilon/3+1/L}$ | [tournament_one_size](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTournamentSlice.lean) |

Here is the distinction between the proof and the conjecture. These
theorems apply to every eligible prime and to every input rectangle.
They **assume** (1). A bound in (1) saving a power of $p$ at arbitrarily
small fixed positive size exponents would yield Paley discrepancy by the
table. The reverse estimate in [the earlier argument](paley-one-set.md)
explains why this is a substantive arithmetic problem.

## What Lean checks

[Sampling](../../../ArkLib/Research/ProximityGap/Frontier/PaleyScoreSampling.lean)
uses two exact counts. Deleting one label in all possible ways counts
each distinct triple $n-3$ times, so the normalized bound propagates to
all $n\ge L$. Sampling the two sides independently reduces the rectangle
claim to pairs of $L$-sets. In the graph case multiplying a set by a
nonsquare reverses its whole score, so (1) controls the absolute value.

For tournaments set $r_i(U)=\sum_{j\in U} S_{ij}$. Then
$D(U)=3\sum_{i\in U}r_i(U)^2-3n(n-1)$ and $\sum_i r_i(U)=0$.
For $Z\subseteq U$, use weights $+1$ on $Z$ and $-1$ elsewhere in $U$.
Cauchy gives $4 S(Z,U)^2\le n\sum_{i\in U}r_i(U)^2$. In
$S(A,B)=S(A,A\cup B)+S(A\setminus B,A)$ the two containing sets have
sizes at most $2L$ and $L$, both at least $L$. This gives the factor $5/2$.

For graphs let $Q(U)=S(U,U)$, $n=|U|$, $R=p-L-2$ and
$$
 C_L(U)=R D(U)+\tfrac32(p-3)(L-n)Q(U).
$$
The [one-point extension identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleyScoreExtension.lean)
is
$$
 \sum_{x\notin U} C_L(U\cup\{x\})=(p-n-3)C_L(U).                  \tag{2}
$$
In fact the extensions sum $Q$ to $(p-n-2)Q$ by zero column sums.
They sum $D$ to $(p-n-3)D+\tfrac32(p-3)Q$ by the complete vote formula.
This makes the degree-two correction in (2) exact.

For $n\le L$, [downward induction](../../../ArkLib/Research/ProximityGap/Frontier/PaleyScoreSmaller.lean)
bounds $|C_L(U)|$ by $(R+6(L-n))\epsilon L^3\le2R\epsilon L^3$.
The induction uses $(p-n)(H-6)\le(p-n-3)H$ with $H=R+6(L-n)$.
This avoids any division by a vanishing triple count at sizes zero to two.

The [affine bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGraphEnvelope.lean)
is $|Q(U)|\le M(n+L)$ with $M=3\epsilon L$ for all $n\le2L$.
Induct on strict subsets using
$$
 D(U)=2(n-2)Q(U)-\sum_{i\in U}(Q(P_i)+Q(N_i)),                    \tag{3}
$$
where $P_i,N_i$ are the two sign classes. The sum on the right has
absolute value at most $Mn(n-1+2L)$. For $n\le L$ use (2) and
$\tfrac32(p-3)\ge R$ to obtain a coefficient of at least $n+L-4$
on $|Q|$ after division by $R$. The available margin is
$M(L^2-3n-4L)\ge2\epsilon L^3$. For $L\le n\le2L$ the coefficient is
$2(n-2)$ and the margin is $M(n^2-3n-4L)\ge\epsilon n^3$.
Finally polarize
$$
 2S(A,B)=Q(A\cup B)+Q(A\cap B)-Q(A\setminus B)-Q(B\setminus A).
$$
The four cardinalities sum to at most $4L$. The four constant terms
contribute another $4L$, giving the first row of the table.

## A sharper constant in the sparse limit

This last improvement is a written proof. For $L\ge7$ and $p\ge L+3$
one can replace the graph multiplier by
$$
 \frac{13}{3}\frac{(p)_3}{(p-L)_3}\frac{1}{1-20/(3L)}.           \tag{4}
$$
Here $(a)_3=a(a-1)(a-2)$. This tends to $13/3$ for $L\to\infty$ and
$L=o(p)$, improving the limiting factor five of the earlier quadratic bound.

Define $F(n)=\max(nL,n^2)+2L^2/3$ and maximize $|Q(U)|/F(|U|)$
over the field subsets. Write $C$ for the maximum and take a maximizer
of size $n$. Put $e=\operatorname{sgn}Q(U)$. For $u+v\le n$,
$F(u)+F(v)\le F(n)+F(0)$, since both variable terms are bounded by
their arguments times $\max(L,n)$. Thus (3) gives
$$
 eD(U)\ge C[2(n-2)F(n)-n(F(n)+F(0))].
$$
When $n\ge L$ the bracket is $n^3-4F(n)\ge n^3(1-20/(3L))$.
When $n<L$ add $b(L-n)Q(U)$ to the score, with
$b=3(p-3)/(2R)\ge3/2$. The new lower bound has bracket at least
$$
 L^3+nL(L-n)/2-4F(n)\ge L^3(1-20/(3L)).
$$
On the other hand (2), iterated with uniform one-point extensions,
gives absolute mean at size $L$ equal to
$(p-L)_3/(p-n)_3$ times the absolute corrected score divided by $R$.
Combining the two size regimes bounds $C$ by the last two factors
of (4) times $\epsilon$.

Polarize two $L$-sets having intersection size $a$. The variable parts
of their four weights total $(2L-a)^2+aL+2(L-a)L\le6L^2$.
The four fixed parts contribute $8L^2/3$. Division by $2L^2$ gives
$13/3$ as claimed. The [integer regression](../../../scripts/probes/probe_paley_one_set.py)
checks (2) through extension averages, the nonsquare symmetry and the
sharper bound in small graph fields.
