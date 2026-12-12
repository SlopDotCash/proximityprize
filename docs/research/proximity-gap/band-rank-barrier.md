# A limit on exact local rank improvements at order three

The [improved band counts](band-rank.md) suggest computing each local
rank exactly. There is a difficulty even if that computation is free.
Every block contains a collection of full-rank binomial matrices. They
force a necessary agreement radius for this entire class of interpolation
certificates, including supports with arbitrary downward cuts.

## Statement and scope

Let $m\ge1$ and $v\ge0$ be integers, $0<D=k-1\le n/2$, and let the
characteristic be zero or greater than $v$. Use any nonempty set $I$ of
triples $(i,j,r)$ of derivative exponents, closed under removing a factor
and under replacing a derivative variable by one of smaller index.
At jet degree $t\le v$, take exactly the triples in $I$ with
$x=i+j+r\le t$, with the remaining $t-x$ factors equal to $Y_0$.
Denote their number by $A_t$. Use $L-Dt$ powers of the site variable,
where $Dv<L\le mA$.

Let $R$ be the **sum of the exact ranks of the enlarged origin blocks** in
the [Taylor rank identity](taylor-hilbert-lists.md#converting-the-matrix).
These blocks keep the lower bound zero on the exponent of the site
variable and drop its upper cutoff. The theorem concerns the sufficient
test
$$
                    \sum_{t=0}^v A_t(L-Dt)>n R.                 \tag{1}
$$
Passing (1) requires
$$
                     3125 A^5 > 3888 n D^4.                    \tag{2}
$$
When $D\ge7$, (2) is necessary even if $R$ in (1) is the exact
rank at the origin **with the upper cutoff retained**. The next section
proves this extension and gives a weaker obstruction at every order.
In particular at $n=2^{30}$ the following are ceilings on the errors
certifiable by this test alone.

| Rate | Least agreement allowed by (2) | Error ceiling for (1) |
|---|---:|---:|
| 1/2 | 644,245,094 | 429,496,730 |
| 1/4 | 370,021,639 | 703,720,185 |
| 1/8 | 212,521,624 | 861,220,200 |
| 1/16 | 122,061,619 | 951,680,205 |

These numbers give no failing lists. The restriction also leaves open
other uses of interpolation, including dependencies between sites,
additional information from a common factor, and higher orders.
The [integer check](../../../scripts/probes/fourth_order_lists/band_rank_barrier.py)
verifies the coefficient expansion and the four roundings.

## Exact local ranks at arbitrary order

Here is a preliminary obstruction for any order $s\ge1$, even retaining
the upper cutoff. Use the same hypotheses on the derivative support
with $s$ indices instead of three. Use successive Taylor remainders
through index $s$, with the last error variable in order $s+1$.
We claim that passing (1) forces
$$
                 (L/m)^{s+2}> nD^{s+1}.                        \tag{3}
$$

Write $\ell_t=L-Dt$. Distinct blocks give disjoint output monomials,
since $t$ is the total output degree and $y$ is the output weight
(with weights $1,\ldots,s+1$) minus the power of $T$. Within a block
the successive remainders $V_j$ have leading terms
$\pm T^{j+1}Y_{j+1}$ for $0\le j<s$ and $T^{s+1}E$ for $j=s$.
Therefore the rank can be computed by projecting formal $V$ coefficients
onto weights below $m+y-t$, exactly as in the order-three proof. Indeed,
at the lowest surviving weight the leading coefficients of distinct
$V$ monomials are distinct monomials up to sign. In that projection
select the same exponent vector in the columns and rows whenever
both are present. This is a triangular minor with diagonal entries
$\pm1$ because $U_0=V_0$ and $U_j=\pm(V_j-V_{j-1})$.

An exponent vector of weight $w$ belongs to the minor for each
$0\le w-y<\min(\ell_t,m-t)$. Thus
$$
 R\ge\sum_{t=0}^v A_t\min(\ell_t,(m-t)_+).
$$
If $L\le Dm$ then every $\ell_t\le D(m-t)$ and (1) is impossible.
Otherwise $\ell_t>D(m-t)$ and the lower bound is
$\sum A_t(m-t)_+$. This argument works also for the enlarged blocks.

Let $C_t=\binom{t+s}{s}$. The ratio $A_t/C_t$ is nonincreasing.
For a uniform monomial of degree $t+1$ delete one uniformly random
factor occurrence, counting $Y_0$ among the variables. The result is
uniform in degree $t$, since every degree-$t$ exponent vector has
incoming multiplicity $t+s+1$. Membership of the initial monomial
implies membership of the result. Now $L-Dt-n(m-t)_+$ is increasing
up to $m$ and positive thereafter through $v$. A positive sum with
weights $A_t$ stays positive with weights $C_t$, because reducing
the relative weight of the early terms preserves this one sign
change from negative to positive.

If $v<m$, the mean of $t$ with weights $C_t$ is $(s+1)v/(s+2)$, giving
$$
 \frac Lm > n-(n-D)\frac{(s+1)v}{(s+2)m}
    > \frac{n+(s+1)D}{s+2}\ge (nD^{s+1})^{1/(s+2)}.
$$
If $v\ge m$, binomial summation gives
$\sum C_t(m-t)_+=\binom{m+s+1}{s+2}$, so
$$
 \frac Lm>\frac{s+1}{s+2}D\frac vm+
   \frac n{s+2}\prod_{j=1}^{s+1}\frac{m+j}{v+j}
   \ \ge\ (nD^{s+1})^{1/(s+2)}
$$
by bounding each factor below by $m/v$ and applying AM–GM.
This proves (3).

At half rate for $n=2^{30}$, the [pole construction](pole-palette.md)
gives a failure by 524,287,967 errors throughout the sponsor range,
and by 524,287,870 for the BLS scalar field. To certify even the
preceding error counts by (1) with $L\le mA$ would require $s\ge28$
in either case. This is a comparison to those specific upper bounds.
The actual first failure may be earlier.

Finally, when $s=3$, $D\ge7$ and $n\ge2D$, (3) gives
$L/m>2^{1/5}D>D+1$. Thus $\ell_t>m$ for every $t\le m$.
The upper cutoff cannot affect the rank in these layers, since all
powers of the site variable at least $m$ vanish after truncation.
The remainder of the proof uses no rank contribution from $t>m$,
so it applies also with the actual cutoff in this regime.

## A lower rank from binary translation

At a fixed $t$ consider one block $y$. In the
[successive remainder bases](adapted-taylor-lists.md#a-bound-by-counting-output-coordinates)
the columns have $U$-weight at least $y$ and the rows $V$-weight below
$m+y-t$. Here $U_0=V_0$ and $U_s$ is a signed difference
$V_s-V_{s-1}$ for $s>0$. Group rows and columns by $(r,j)$, the
exponents of the last two variables, in lexicographic order.
Expansion can only decrease this pair. In particular the rank is
at least the sum of diagonal block ranks, by selecting square
nonsingular minors within each group.

For one nonempty group the first derivative exponent runs through
$0\le i\le b$ with $b\le t-j-r$. Put $c=2j+3r$. In the diagonal block
the entries, up to row and column signs, are $\binom{i}{a}$ with
$$
             i+c\ge y,\qquad a+c<m+y-t,\qquad 0\le i,a\le b.
$$
The rank is the smaller of the two counts. The rows begin at $a=0$
and evaluating the successive binomial polynomials at distinct column
indices gives an invertible square minor of the required size.
Pair the largest $i$ with the smallest $a$, and so on. The number of
retained pairs is precisely the smaller count because both restrictions
are prefixes in this pairing. With $(u)_+=\max(u,0)$ and $\delta=m-t$,
summing over $y$ therefore gives
$$
 \sum_{i=0}^b(\delta+2i-b)_+
   =(b+1)(\delta)_+ + \sum_{i=0}^b(2i-b-|\delta|)_+ .          \tag{4}
$$
This equality follows by pairing $i$ and $b-i$. For $t\le m$ the extra
term in (4) is at least $(x+i-m)_+$ for each $i$. We drop it for $t>m$.
Thus, with $I_x$ the triples of sum $x$ in $I$,
$$
 R\ \ge\ \sum_{t=0}^v A_t(m-t)_+
   +\sum_{t=0}^{\min(m,v)}\sum_{x=0}^t
                            \sum_{(i,j,r)\in I_x}(x+i-m)_+.    \tag{5}
$$

## Reduction to caps on the sum of the exponents

Write $B_x=\binom{x+2}{2}$ and $p_x=|I_x|/B_x$. The sequence $p_x$
is nonincreasing. Starting with a uniform triple of sum $x+1$,
delete a uniformly random occurrence of a factor. The output is
uniform on triples of sum $x$, since every triple there has total
incoming multiplicity $x+3$. Membership of the original triple in
$I$ guarantees membership of the output.

At fixed $x$, the fraction retained among triples with first exponent
$i$ is **nondecreasing** in $i$. The same random deletion on the
other two exponents, followed by increasing $i$ by one, preserves
membership by the replacement assumption. Hence the conditional
average of the increasing function $(x+i-m)_+$ on retained triples
is at least its unconditional average. This follows also by expanding
the covariance as a weighted sum of products of pairwise differences.
As $x\le m$ in the extra term, it follows that
$$
 \sum_{(i,j,r)\in I_x}(x+i-m)_+
  \ \ge\ p_x\sum_{i=0}^x (x-i+1)(x+i-m)_+
  =p_x\binom{2x-m+2}{3},                                     \tag{6}
$$
where a binomial coefficient with top below its bottom is zero.

Let $\rho=D/n$ and suppose for contradiction that $A/n\le a$, where
$$
 a=\left(\frac{3888}{3125}\rho^4\right)^{1/5},\qquad
 u=a/\rho\ge 6/5.
$$
Divide (1) by $n$, use (5) and (6), and increase $L/n$ to $ma$.
We obtain a strictly positive expression
linear in $p_x$. Every nonincreasing sequence on $0\le x\le v$ with
nonnegative values is a nonnegative combination of indicators
$\mathbf1_{x\le h}$, $0\le h\le v$, by successive differences.
Consequently some $h$ must satisfy
$$
 \sum_{t=0}^v \binom{\min(h,t)+3}{3}
       \big(ma-\rho t-(m-t)_+\big)
   > \sum_{t=0}^{\min(m,v)}\sum_{x=0}^{\min(h,t)}
                           \binom{2x-m+2}{3}.                  \tag{7}
$$
Only this necessary inequality will be used for the artificial cap $h$.

## Short layers and large caps

If $v<m$, drop the right side. The mean of $t$ with the displayed
weights is at most $4v/5$. Indeed the weights divided by
$\binom{t+3}3$ are nonincreasing and the uncapped mean is $4v/5$
by binomial summation. Thus $a>(1+4\rho)/5$, impossible since
$(1+4\rho)/(5\rho^{4/5})$ decreases up to $\rho=1$ and equality
with $a/\rho^{4/5}$ holds at $\rho=1/2$.

Suppose $v\ge m$ and $h\ge m$. We may increase $h$ to $v$ in (7).
Every added term on the left has $ma-\rho t>0$ by $Dv<L$, and the
right side is unchanged. Write
$$
 E(d)=\sum_{e\ge0}(e+1)\binom{d-2e+2}{3},\qquad
 J(d)=\sum_{e\ge0}\binom{d-2e+2}{3}.
$$
For $d\ge0$ we have
$$
 E(d)\ge\tfrac14\binom{d+4}{5},\qquad
 J(d)\ge\tfrac12\binom{d+3}{4}.                              \tag{8}
$$
Indeed the generating functions are
$z(1-z)^{-4}(1-z^2)^{-2}$ and $z(1-z)^{-4}(1-z^2)^{-1}$.
Subtracting those of the proposed lower bounds gives, respectively,
$$
 \frac{z(3+z)}{4(1-z)^3(1-z^2)^2},\qquad
 \frac{z}{2(1-z)^3(1-z^2)},
$$
both coefficientwise nonnegative.

The right side of (7) is $E(m)$, and
$\sum_{t\le m}\binom{t+3}{3}(m-t)=\binom{m+4}{5}$.
Binomial summation in (7) now requires
$$
 a>\frac45\rho\frac vm+\frac14\prod_{j=1}^4\frac{m+j}{v+j}
  \ \ge\ \frac45\rho\frac vm+\frac14(m/v)^4
  \ \ge\ \left(\tfrac54\rho^4\right)^{1/5}.
$$
The last inequality is AM–GM. This contradicts $3888/3125<5/4$.

## Small caps

It remains to treat $h<m\le v$. Interchange the two sums on the left
of (7), using $\binom{\min(h,t)+3}3=\sum_{x\le\min(h,t)} B_x$.
For $z\ge0$ one has $\sum_{i\ge0}(z-i)_+\le(z+1/2)^2/2$ by completing
the square in the number of terms. Consequently the left side is at most
$$
 \sum_{x=0}^h B_x
 \left(\frac{\rho}{2}(um-x+1/2)^2
                   -\frac{(m-x)(m-x+1)}2\right).             \tag{9}
$$
Under weights $B_x$ on $0\le x\le h$ the means of $x$ and $x^2$ are
$3h/4$ and $3h^2/5+3h/20$. Since $\rho=(3888/3125)u^{-5}$, the
expression (9) is largest at $u=6/5$. Indeed $u^6$ times the derivative
of $u^{-5}\mathbb E[(um-x+1/2)^2]$ is
$$
                  -3(um-h)^2-4um+3h-5/4<0.
$$
Substituting $u=6/5,\rho=1/2$ bounds (9) above by
$$
 \binom{h+3}{3}\left(\frac{m^2}{100}-\frac{3(m-h)^2}{20}
               -\frac m{20}-\frac{3(m-h)}{20}+\frac1{16}\right).  \tag{10}
$$
If $2h\le m$ the bracket is negative for every $m\ge1$, contradicting
(7). Otherwise set $j=m-h$, $d=2h-m\ge1$. Its right side is
$E(d)+jJ(d)$ by writing $x=h-e$. By (8) it remains to check
$$
 \frac14\binom{d+4}{5}+\frac j2\binom{d+3}{4}
 -\binom{j+d+3}{3}
    \left(\frac{d^2+4jd-11j^2}{100}-\frac d{20}
                                    -\frac j4+\frac1{16}\right)\ge0.
$$
Put $w=d-1$. In 2400 times the left side the coefficient of
$w^3j^2$ is $-16$ and every other coefficient is nonnegative.
The terms $22w^4j+80w^2j^3$ alone dominate $16w^3j^2$ by AM–GM.
This contradicts (7) in the last case and proves (2).
