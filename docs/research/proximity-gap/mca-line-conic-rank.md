# Computing the second-order contact rank with a line and a conic

A written proof and [arithmetic implementation](../../../scripts/probes/probe_sponsor_mca_shortened_jets.py)
for the scalar interpolation step in [the MCA safety argument](sponsor-mca-interpolation-progress.md).

## Why look at a conic?

The derivative substitution is linear in three homogeneous coordinates once
the powers of the local parameter are factored out. The input is an interval
of weights and the output is cut off at a third weight. Geometrically this
asks for a plane curve with three vanishing conditions, each stronger in
one tangent direction. A large enough total vanishing along another curve
forces it to divide the unknown polynomial. The useful curves here are a
line and a conic. When neither is forced, restriction to the line gives
exactly the number of free coefficients predicted by subtracting all
conditions independently.

The quadratic relation is already in [Hertner, p. 10](https://hexagonmath.org/pdf/2612.00949v1),
which also gives an exact rank procedure by elimination in Theorem 4.4.
The argument here gives a direct geometric recurrence for the **individual
order-two blocks** with only two possible divisions. In particular one can
apply it inside different shifted supports without constructing a matrix.
We make no general priority claim. Exact local rank does not imply
independence between sites or a sharp global MCA threshold.

## The recurrence

Work in homogeneous degree $t$ on a projective plane with coordinates
$[u:v:w]$. Set $E=u-v+w$. Let $H(t,a,b,c)$ be the dimension of the forms
with minimum weights at least $a,b,c$ in the following bases, respectively.
In each ordered basis the three linear forms have weights $0,1,2$.

| Point | Basis | Zero of the weight-two form |
|---|---|---|
| $A=[1:0:0]$ | $u,v,w$ | $w=0$ |
| $B=[0:0:1]$ | $w,v,u$ | $u=0$ |
| $C=[1:1:0]$ | $v,w,E$ | $E=0$ |

Write $P(t,l)$ for the number of monomials of degree $t$ with weight
strictly less than $l$ in any one basis. This is $C_t(l)$ in the
[interpolation note](sponsor-mca-interpolation-progress.md). Let
$$
 V(t,a,b,c)=\binom{t+2}{2}-P(t,a)-P(t,b)-P(t,c).
$$

After each step set negative order requirements to zero. Use zero
dimension if $t<0$. Otherwise apply the first applicable rule.

1. If $a+b>2t$ or $b+c>2t$, return zero.
2. If $a=0$ or $c=0$, return $V(t,a,b,c)$.
3. If $a+\lceil c/2\rceil>\min(t,2t-b)$, replace $(t,a,b,c)$
   by $(t-1,a-2,b,c-1)$.
4. If $\lceil a/2\rceil+b+c>2t$, replace $(t,a,b,c)$
   by $(t-2,a-1,b-2,c-2)$.
5. Otherwise return $V(t,a,b,c)$.

For the block $(t,s)$ with derivative index cap $W$ and local
multiplicity $m$, take
$$
       a=\max(0,-s),\qquad b=\max(0,2t-W),\qquad c=\max(0,m-t-s).
$$
The unrestricted block rank equals $P(t,W+1)-P(t,-s)-H(t,a,b,c)$
for $s\ge-W$. This follows from the substitution
$(u,v,w)=(V-B+E,V,B)$ after rescaling the second derivative by $1/2$.
Here $B$ in the substitution is a variable. The input weight is bounded
below by $a$ and above by $W$, equivalently its reversed weight is at
least $b$. Output weight below $c$ is exactly the part required to
vanish. A negative net exponent of the local parameter cannot occur on
these columns, since every original exponent is nonnegative. A global
$X$-degree bound may delete columns, so this rank is then an upper bound.
The recurrence itself works over any field. This application to ordinary
derivatives assumes odd characteristic.

## Proof of the recurrence

Weighted order is additive on products since the lowest homogeneous
parts multiply in a polynomial ring. The $A,B$ bases are opposite.
The $B,C$ conditions are also opposite, as seen in the basis
$u,v-u,E$ of weights $2,1,0$ at $B$ and $0,1,2$ at $C$.
The changes of basis preserve each filtration in both directions.
For opposite conditions the weights of a monomial sum to $2t$.
This proves rules 1 and 2 since, in rule 2, the two forbidden sets
of monomials are disjoint.

On the line $w=0$, restriction has a zero of order at least $a$ at
$A$ and at least $\lceil c/2\rceil$ at $C$. The latter follows since
$E=u-v$ on this line. Every monomial of $B$-weight at least $b$ contains
$u^{(b-t)_+}$, giving a third zero at $[0:1:0]$. Thus the dimension
of the restriction is at most
$$
    \max(0, t+1-(b-t)_+-a-\lceil c/2\rceil).
$$
Under rule 3 this is zero. Dividing by $w$, of weights $(2,0,1)$,
gives precisely the stated recurrence, including the converse by
multiplication.

Consider $Q=u(v+w)-v^2$. This nonsingular conic through $A,B,C$ has
tangent lines $u=0$ at $B$ and $E=0$ at $C$. For instance its
parametrization
$$
          [r:s]\longmapsto [r^2:rs:s^2-rs]
$$
has $A,B,C$ at $[1:0],[0:1],[1:1]$ respectively. The pulled-back
form has degree $2t$ and vanishes at those parameters to orders at least
$\lceil a/2\rceil,b,c$. At $B$ the coordinate $u$ vanishes twice,
and at $C$ the coordinate $E$ becomes $(r-s)^2$. At $A$ both positive
weight coordinates vanish at least once. Hence under rule 4 the pullback
is identically zero as a polynomial. The form is divisible by $Q$, for
the parametrization is the degree-two Veronese map after an invertible
linear change. The weights of $Q$ are $(1,2,2)$, proving rule 4.

It remains to justify rule 5. We prove the returned value by induction
on $t$ within the region where both divisibility tests fail. The dimension
is at least $V$ by counting conditions. Restrict to $w=0$ as above.
The kernel has dimension $H(t-1,(a-2)_+,b,c-1)$. The residual satisfies
the two opposite-pair bounds. Indeed $b+c-1\le 2t-2$ since $a>0$,
and $(a-2)_++b\le 2t-2$ follows from $a+b\le 2t$ if $a\ge2$
and from $b+c-1\le 2t-2$ otherwise. If an outside order is zero,
rule 2 applies. Otherwise the left side of each divisibility test falls
by at least two, and each right side falls by at most two. Thus induction
or rule 2 gives the residual dimension $V$ at the new arguments.

Finally $a\le t$, and direct subtraction of the prefix counts gives
$$
 \begin{aligned}
 P(t,a)-P(t-1,(a-2)_+)&=a,\\
 P(t,b)-P(t-1,b)&=(b-t)_+,\\
 P(t,c)-P(t-1,c-1)&=\lceil c/2\rceil .
 \end{aligned}
$$
These also follow by removing one variable of weight two, zero and
one, respectively. Hence the drop in $V$ equals the restriction bound,
which is positive in rule 5. Adding this bound to the residual dimension
proves the reverse inequality. The induction terminates since at $t=0$
only rules 1 and 2 are needed.

## Checks and use

The [verifier](../../../scripts/probes/probe_sponsor_mca_shortened_jets.py)
compares this calculation with direct modular Gaussian elimination in
the small blocks. It uses the recurrence in the ten production profiles
and verifies every interpolation surplus and the combined budget by
integer or rational arithmetic. No algebraic geometry in the present
note has been verified in Lean.
