# A common half-rate floor and the limit of the high-weight test

At length $n=2^{30}$ and rate $1/2$, every closed Reed–Solomon
ball through **324,049,861 errors** has at most **$n$ words** on
every injective grid and at every positive finite interleaving
width, in characteristic zero or prime characteristic above $2^{157}$.
The first failing count at tolerance $2^{-128}$ is therefore at least
**324,049,862** at both named primes. This adds 1,751 and 1,720 errors
respectively to the [component bounds](contact-components.md).
The proof is written with an [exact verifier](../../../scripts/probes/probe_contact_half_limit.py).
Neither exact first failure is determined.

The same integer is a sharp cutoff for a particular interpolation
comparison. The two individual penalties used in the high-weight
test cannot cover even one more error at its designated weight
and either endpoint's available resultant budget. The last section
proves this for every choice of the order and penalty parameters.

## The one remaining band

Use the half-rate notation and arguments in
[the component proof](contact-components.md#population-and-degree-of-each-component).
We write $D$ for the actual weight of a product of factors and
$d=n/2-1$ for the message degree bound. Write $t=n-324049861$,
$s=t/n$ and take the smaller list budget $n$. Keep primary order
27 and derivative cap six. The new primary surplus is 6,041,306,726.
The degree cap is $b_0=37$ and the large group threshold is
$L=\lfloor n/400\rfloor$.

The [linear argument](symmetric-all.md#two-ranks-of-the-same-data)
with $J=0.9587$ excludes any one linear component with at least
$M=1,052,569,073$ assigned sections. The verifier repeats all 43
linear intervals. It also verifies the 191 lower quadratic cases
and the 28 higher intervals for derivative degree at least three
or derivative degree two and weight at least $12d-2$. It uses the
[existing parameters](contact-branches.md#coverage-of-the-comparisons)
with the higher interval joins recomputed by bisection.

It remains to treat the squarefree product $g$ of large factors
at derivative degree two in
$$
               D_0=11d-2\ \le D\le\ 12d-3 .
$$
Use the [high-weight quotient](short-contact-profiles.md#tight-costs-at-high-weights).
Let $o$ denote the order of $g$ at a received point under the
free Taylor substitution. For the rows below set
$$
 m_o=[a-b(o-1)_+]_+,\quad W=at-b(D-d+1),\quad
 F_o=C(m_o,h)-C(m_o-o,h-2).
$$
Here $C$ is the local image dimension and $N$ the monomial count
in that proof. The quotient must have more than $\sum_x F_{o_x}$
available dimensions to force a new equation. By this we mean
$N(W,h)-N(W-D,h-2)>\sum_x F_{o_x}$. The width condition is
$W-D\ge h(d-1)$.

Put $D_*=D_0+\lfloor d/100\rfloor$. There are at least
$U=n-4L-b_0=1,063,004,371$ assigned sections on $g$.
If $g$ splits into two linear components, each has at least
$G=U-M=10,435,298$ sections.

| Case | Weight interval | $h$ | $a$ | $b$ |
|---|---|---:|---:|---:|
| One quadratic | Entire band | 48,000,000 | 181,954,946 | 8,321,784 |
| Split | $[D_*,12d-3]$ | 810,000 | 3,140,573 | 143,204 |
| Split, unequal weights as below | $[D_0,D_*]$ | 440,000 | 1,712,126 | 82,992 |

In the first two rows charge $n\max_{0\le o\le13}F_o$.
The first mixed degree is at most
$2\lfloor(W-1)/d\rfloor+11h$ and is checked against
$U-b_0(b_0+1)$. Both split rows use
$\lfloor(W-1+h)/d\rfloor+9h<G-b_0(b_0+1)$ since each
component has total jet degree at most ten. All width and
resultant checks use the relevant extreme endpoint.

## Unequal component weights

Write $D_i,o_i$ for the weight and received orders of the two
components, numbered so $D_1\le D_2$. Both quantities add on
multiplication. As in the quarter-rate argument, apply
the ordinary linear quotient at order $r=150000$ to each
component separately. Write $Z_h(D_i)$ for the lower bound on
$\mathbb E o_i$ from
[that comparison](contact-components.md#four-active-comparisons)
using the parabolic source. The checker verifies the linear
width and degree tests and the increment bounds.

If $D_1\le 5d-1+\lfloor d/100\rfloor$ and $D\le D_*$,
we have
$$
      \mathbb E o\ge Z_{45500}(D_1)+Z_{75500}(D-D_1)>8.158 .
$$
The sum is concave in each variable, so check all four corners
of the rectangle in $D_1,D$ with lower endpoints $d-1,D_0$.
For the third row of the table put $\lambda=F_8-F_9\ge0$.
We may now bound the total cost above by
$$
           n\left(\max_{0\le o\le13}(F_o+\lambda o)-8.158\lambda\right).
$$
The verifier checks strict surplus, as for the first two rows.
The surplus is concave in $D$. This excludes the unequal case.

## Each component limits where the other can agree

In the remaining case both $D_i$ lie in $[5d-1,6d-1)$.
Both components have total jet degree at most five.
For component $i$ let $M_i$ count all assigned sections and
$h_i$ be their constant cofactor rank. We will show
$$
                    h_1+h_2\le 1,051,932,176 .
$$

First bound the variance of the **opposite** orders from below.
For the incidence test only, remove from the assigned sections
on component 1 those also lying on component 2. The resultant in
the derivative is nonzero since the two primitive linear factors
are distinct. Its ordinate degree is at most $b_0(b_0+1)$, so at
least $G-b_0(b_0+1)$ sections remain. Choose $t$ hits per retained
section. Write $p_x$ for the fraction of these sections marking
site $x$. Under the uniform distribution on sites,
$$
  \mathbb E p=s,\qquad
  \operatorname{Var}(p)\le V=\frac dn-s^2+
                   \frac{s-d/n}{G-b_0(b_0+1)} .
$$
Indeed each pair of distinct words marks at most $d$ common hits.
On every retained section $f$ the second component
$g_2(X,f,f')$ is a nonzero polynomial of degree at most $D_2$.
At each marked hit its order is at least $o_2$. Thus
$n\mathbb E(p o_2)\le D_2$ and by Cauchy
$$
       \sqrt{V\operatorname{Var}(o_2)}
                       \ge s\mathbb E o_2-D_2/n .
$$
Apply the same argument with the components interchanged.
With $S=\mathbb E(o_1+o_2)$ and $sS>D/n$, we obtain
$$
 \mathbb E(o_1^2+o_2^2)\ge S^2/2+(sS-D/n)^2/(2V).
$$

Apply the [symmetric contact rank estimate](symmetric-all.md#saving-the-contact-order)
to all $M_i$ assigned sections on each component. The two local
intersection budgets sum to $9D-50d+10$ using the common cap five.
Hence
$$
 2(h_1+h_2)\le
   n\left(4+S-S^2/2-(sS-D/n)^2/(2V)\right)+9D-50d+20 .
$$
To lower bound $S$, take the chord of the concave function
$Z_{57000}$ between $5d-1$ and $6d-1$ and add its two evaluations.
The result $S_0$ is affine in $D$. At both endpoints of
$[D_0,D_*]$ we have $S_0>1$ and $sS_0>D/n$, so replacing $S$
by $S_0$ gives an upper bound. The resulting quadratic decreases
on this interval. Its value at $D_0$ proves the claimed rank sum.

Now $M_1+M_2\ge U$. Some component has nullity at least $10^6$.
The [logarithmic-form contradiction](symmetric-all.md#integer-comparisons-and-the-final-contradiction)
therefore applies on that component. The characteristic and moving
branch tests use $M_i\le M$, and the stationary branch test uses
$M_i\ge G$. In particular $n/M_i+d(M_i-1)/(M_i-2)$ decreases
throughout this range. This proves the closed list bound.

## An obstruction for every high-weight schedule

Take $D=D_0$. Here $t$ denotes the required hits for the error
count under test. Allow **both** individual penalties of the
high-weight test, with arbitrary nonnegative integers $a,b,c$ and
$h\ge2$. Define
$$
 m_o=[a-b(o-1)_+-c\max(\lceil o/2\rceil,o-2)]_+,\qquad
 W=at-b(D-d+1)-c(D-2d+2).
$$
Assume $W-D\ge h(d-1)$. Charge each site by $\max_o F_o$,
so that orders eight and nine are both available. We prove the
following limits even with the exact, unrounded source.

| Errors | Caps for which the comparison is impossible |
|---|---|
| 324,049,862 | $2\le h\le\lfloor 2n/11\rfloor$ |
| 324,049,863 | Every $h\ge2$ |

In particular the first row covers the mixed degree test using
$2\lfloor(W-1)/d\rfloor+11h$ at either budget. This is a limit
of the specified test. A different site bound, another quotient
or a different population argument is outside the claim.

### Lower estimates at the two orders

Put $u=m_8,\ v=m_9$. We use the lower bounds $P_8\le2F_8$ and
$P_9\le2F_9$ with the following polynomials.
$$
\begin{aligned}
 P_8(u,h)&=2u^2+12uh-4h^2-12u-36h+42,\\
 P_9(v,h)&=2v^2+14vh-5h^2-14v-49h+56.
\end{aligned}
$$
Indeed, sum the [diagonal formula](symmetric-all.md#independent-checks)
for $C(m,h)$ formally through $h$ without clipping. Twice the
difference of the formal sums at $(m,h),(m-o,h-2)$ gives $P_o$.
For $m\ge0$ the formal sum minus $C(m,h)$ depends on
$z=(2h-m)_+$. Summing the excess terms, which have indices
$i=h-j$ with $0\le2j<z$, gives
$$
 B(2k)=k(k+1)(2k+1)/6,\qquad
 B(2k+1)=k(k+1)(k+2)/3 .
$$
This is nondecreasing. If $m\ge o$, the subtracted sum has
argument $(2h-m+o-4)_+$, at least $z$, proving the lower bound.
If $0\le m<o$, the subtracted true count is zero. The verifier
checks $h=2,3,4$ and the subsequent increasing differences of
$2C(m,h)-P_o(m,h)$, a convex quadratic for $h\ge4$.

### The two-variable quadratic

Let $x=8t-(D-d+1)$ and $y=D-d+1-7t$. Both are positive.
Before clipping, $x m_8+y m_9=W+c(t-d+1)$, so
$W\le w=xu+yv$. Using the
[parabolic upper estimate](contact-components.md#a-limit-of-the-quarter-rate-secant),
write
$$
 Q(w,h)=P(w,h)-P(w-D,h-2)+(h+1)d^2 ,
$$
where $P$ without a subscript denotes the scaled source parabola.
This bounds $8d$ times the exact quotient source from above.
It increases in $w$ for $h\ge2$ and $w\ge0$.

Set $\alpha=846328934/10^9$. A necessary strict inequality is
$$
       \alpha P_8(u,h)+(1-\alpha)P_9(v,h)-Q(xu+yv,h)/(4dn)<0.
$$
Indeed the weighted average of two site prices cannot exceed their
maximum. The verifier checks that the symmetric matrix $A$ of the
quadratic part in $(u,v)$ is positive definite. For linear term
$L$ and constant term $z$ in those variables the minimum over
all real $u,v$ is $z-L^\top A^{-1}L/4$. This is a quadratic in
$h$. In the first row of the table it is concave and positive at
both endpoints. In the second it has positive second difference,
is positive at two and increases on the integers thereafter.
Both contradict the necessary inequality. Smaller $t$ only
shrinks the available width for fixed parameters.

## Replay

Run the [verifier](../../../scripts/probes/probe_contact_half_limit.py)
from the root. The second mode additionally verifies interval
positivity in Z3 and needs the Python package `z3-solver`.

~~~sh
python3 -B scripts/probes/probe_contact_half_limit.py
python3 -B scripts/probes/probe_contact_half_limit.py --smt
~~~
