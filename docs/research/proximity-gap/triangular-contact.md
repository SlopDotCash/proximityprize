# A triangular basis for order-four contact

This is a written simplification of the rank step in the contact bounds.
It reuses the pivots in [Taylor compression](taylor-compression.md), with the local rescaling built
into them. For the rank upper bound it avoids the paired projections, linked
coordinates, determinant of the binomial evaluation matrix, and signed
band sums. The result applies in arbitrary characteristic. It gives the
same enlarged local bounds used by the written proofs. The finite
coefficient variant below can be strictly stronger. No improvement of the
published numerical thresholds is claimed.

## Formula

At a translated site use
$$
 Y_0=T Z_0,\qquad Y_i=Z_{i-1}+T Z_i\quad(1\le i\le4).
$$
The allowed jet monomials are indexed by $e=(b,i,j,a,r)$, with
$$
 x=i+j+a+r,\quad t=b+x,\quad p=i+2j+3a+4r,\quad z=W-p,\quad C=c-r.
$$
Impose $t\le V,\ z,C\ge0,\ x\le X_t\le t$. The last bound includes the
ordinary case $X_t=t$ and all the positive-order cuts of clipped rank.
For $\delta\ge1$ set
$$
 u=\max(\lceil\delta/4\rceil,\lceil(\delta-C)/3\rceil),\qquad
 v=\max(0,\lceil(\delta-i-u)/3\rceil,\lceil(\delta-i-u-C)/2\rceil),
 \qquad g=(\delta-i-j-z)_+.
$$
Accept $\delta$ if
$$
 u\le X_t-x,\qquad g\le\min(a,C),\qquad u+v+g\le z.                 \tag{1}
$$
Accept zero as well. Write $\Delta_e$ for the maximum accepted value.
The tests are initial segments since $u$ increases by at most one per step
and $v,g$ are nondecreasing. Define $\lambda_e=b+\Delta_e$.

**Local upper bound.** With all polynomial coefficients and contact
threshold $m$, the rank is at most
$$
 \boxed{\sum_e (m-b)_+ -
  \#\{(e,\delta):1\le\delta\le m-b,\ \text{(1) holds}\}.}           \tag{2}
$$
Equivalently sum $(m-\lambda_e)_+$. For the strict cutoff
$\deg_T+Dt-p<L$ replace that summand by
$$
 \min((L-Dt+p)_+,(m-\lambda_e)_+).                                \tag{3}
$$
For an ordinary cutoff $\deg_T+Dt<L$, (2) remains valid by enlargement.
Formula (3) uses the weighted cutoff specifically. For either enlarged
or weighted support the upper bound is exact by the last section.

## Fifteen small identities suffice for the upper bound

Put $H_i=(-1)^i T^iY_i$ and $V_j=\sum_{i=0}^j H_i$.
After substitution $V_j=(-1)^jT^{j+1}Z_j$. First compute in independent
$H_i$, giving them weights $i$. Order monomials by increasing
$(p,r,a,j,i)$ inside a fixed homogeneous degree. The companion
[integer checker](../../../scripts/probes/fourth_order_lists/triangular_contact.py) gives the full table of fifteen products with integer
coefficients. Each table entry uses a single $H_0$ in its first term.
The unmodified letters $H_j$ can always be used separately.
For example the special entry has polynomial
$V_3^2-V_2 V_4$, first term $H_0H_3$, and both products of $V$'s have
weight six. Each entry has first coefficient one over the integers.
For a direct mechanical proof, expand these polynomials of degree at
most four, collect coefficients in the stated order, and check the
following three classes. Here $C_s$ is an allowance of zero or one on
the number of $V_4$ factors.

* A special entry spends one $H_0$ and one $H_3$, requires $C_s=1$,
  uses three extra units of weight above the first term and gains four
  orders of contact.
* For $s=0,\ 0\le n\le 2+C_s$, spend one $H_0$ and $n$ copies of $H_1$.
  The extra weight is one and the gain is $1+n$.
* For $s=1,\ 0\le n\le1+C_s$, spend one $H_0$, $I$ copies of $H_1$
  and $J$ copies of $H_2$, for arbitrary $I+J\le n$. The extra
  weight is $2+n-I-J$ and the gain is $2+n$.

Indeed all $V$ products within a single entry have equal weight.
The gain is that weight minus the first-term weight plus the number
of positive-order letters in the first term. Expanding in $H$ never
increases weight or last degree. Unmodified letters need no extra
weight and give no gain beyond the baseline of one for each $H_0$.
The monomial order is compatible with products.

## Allocating the entries

Given (1), $u$ is the least nonnegative integer with
$\delta\le3u+\min(u,C)$, and $v$ the least with
$\delta\le i+u+2v+\min(v,C)$. Thus $v\le u$.
If $g>0$, then $\delta=i+j+z+g$, so
$j+2g\le v+\min(v,C)$, giving $g\le v$. Use $g$ special entries.
Write
$$
 u'=u-g,\quad v'=v-g,\quad C'=C-g,\quad
 \delta'=\delta-4g,\quad z'=z-3g.
$$
Then $u'+v'\le z'$ and $\delta'\le z'+i+j$. Also
$N=\delta'-u'-v'\ge0$. For $g>0$ this follows from $\delta\ge z+g$,
and for $g=0$ from $v\le(\delta-i-u)_+$. We have
$$
 N\le2u'-v'+\min(u',C'),\qquad N\le i+v'+\min(v',C').
$$
Use $u'$ positions with $s=1$ on the first $v'$ and $s=0$ elsewhere.
Allow $C_s=1$ on the first $\min(u',C')$ positions. Allocate total $N$
among their $n$'s, filling the $s=1$ positions first. The two bounds
show sufficient capacity and enough $H_1$ for the mandatory $s=0$
positions. On the $s=1$ positions consume as many of the remaining
$H_1,H_2$ as allowed, so the total consumed across both types is
$\min(i+j,N)$. Their extra weight is
$u'+v'+N-\min(i+j,N)\le z'$.
Finish with unmodified letters. This spends exactly $u$ copies of
$H_0$ in the table and hence all monomials have at most $x+u\le X_t$
positive-order factors. The last degree and weight caps hold by construction.

## Triangularity directly over the polynomial ring

For each $e$ use $\delta=\Delta_e$ and multiply the entries as above.
Replace $H_i$ by $(-1)^i T^iY_i$ and divide the product by $T^p$.
All exponents remain nonnegative. The resulting $Q_e$ has diagonal
coefficient $\pm1$ at $Y^e$ and later terms of the form
$\alpha T^{p'-p}Y^{e'}$. The substitution of $Q_e$ is divisible by
$T^{\lambda_e}$ by the entry calculations. Thus the $Q_e$ form a
triangular basis over $F[T]$ of the permitted homogeneous support.
After reduction modulo $T^m$, only $T^jQ_e$ with
$j<(m-\lambda_e)_+$ can contribute, proving (2).
For (3) observe that $j+p'-p+Dt-p'=j+Dt-p$, so the triangular
change of basis preserves the finite weighted coefficient space exactly.

## Optional equality proof

For fixed $t$ first take $X_t=t$. Put $M_e=p-x+\Delta_e$.
For $1\le M\le W$, the compressed set from Taylor compression contains
$(i,j,a,r)$ precisely if $M\le M_e$. To see this substitute
$\delta=M-(j+2a+3r)$ in its endpoint test $L+i\le R$.
The lower endpoint becomes $L=j+a+r+u$ and its upper conditions
become $u\le b$ and $u+v+g\le z$. The two initial tests become
$g\le\min(a,C)$. For $\delta\le0$ all these tests hold with $u=v=g=0$.
Here $M_e\le W$ since $\Delta_e\le i+j+z+g$ and $g\le a$.
Successive interval compression preserves cardinality, so summing
over $M$ gives $\sum_e M_e=\sum_e p$. This uses only the interval
calculation from Taylor compression. Consequently
$\sum_e\lambda_e=\sum_e(t+M_e-p)=t\#\{e\}$.
For $X_t<t$ factor out $Y_0^{t-X_t}$, adding $t-X_t$ to each order
in degree $X_t$. The same identity follows.

The forward substitution on the homogeneous support is triangular,
since each replacement either keeps a slot or lowers its index.
It has diagonal $T^t$. After the triangular basis change and extraction
of $T^{\lambda_e}$ from each column, the determinant is a unit by
the sum identity. Hence the residual matrix is invertible over $F[T]$,
including modulo $T^m$. This proves equality for (2) and (3).

## Remaining work

The one positive count in (2) still has six indices, though every
test uses only ceilings by 2, 3 or 4 and integer comparisons. [Eight polytope counts](triangular-count.md) make the production calculation practical. A verified summation
method, global quotient construction and incidence arguments are still
required. The small cross-check in the same checker verifies (1) against
the older endpoint formula on 466,560 tuples, independently of the
polynomial expansion check. Neither test is a Lean certificate.
