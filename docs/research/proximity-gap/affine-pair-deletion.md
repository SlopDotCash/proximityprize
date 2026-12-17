# Pair deletion and exact counts for affine messages

At dimension two, let \(M(t)\) be the maximum number of distinct bad
folding scalars for a single received pair at \(t\) or more agreements.
For a field of size \(q>4950\), every positive interleaving width and
each smooth coset, the following tables are exact. The first two
columns use integer errors \(e=n-t\).

| Length | Errors | Maximum \(M(n-e)\) |
|---:|---|---:|
| 16 | 0 through 6 | \(e+1\) |
| 16 | 7 through 9 | \(2(e+1)\) |
| 16 | 10 | 33 |
| 32 | 0 through 14 | \(e+1\) |
| 32 | 15 through 19 | \(2(e+1)\) |
| 32 | 20 | 53 |
| 32 | 21 through 22 | \(3(e+1)\) |
| 32 | 23 | 96 |
| 32 | 24 | 107 |

These are rates one eighth and one sixteenth, respectively. Every entry
apart from the constructions of 53 and 107 works on arbitrary injective domains.
There are at least 48 labels at eleven errors for length 16 and at
least 136 at 25 errors for length 32. The
[residual pair prices](affine-core-prices.md) prove the 107 entry and
give the last lower bound. Thus for \(B=\lfloor q/2^{128}\rfloor\)
the exact first failures are as follows.

| Budget at length 16 | First failure | Budget at length 32 | First failure |
|---|---:|---|---:|
| 0 through 6 | \(B\) | 0 through 14 | \(B\) |
| 7 through 15 | 7 | 15 through 31 | 15 |
| 16 through 17 | 8 | 32 through 33 | 16 |
| 18 through 19 | 9 | 34 through 35 | 17 |
| 20 through 32 | 10 | 36 through 37 | 18 |
| 33 through 47 | 11 | 38 through 39 | 19 |
| | | 40 through 52 | 20 |
| | | 53 through 65 | 21 |
| | | 66 through 68 | 22 |
| | | 69 through 95 | 23 |
| | | 96 through 106 | 24 |
| | | 107 through 135 | 25 |

Positive budgets force the field-size condition. At budget zero failure
is immediate regardless of field size. For a positive first failure
\(e\), the good real radii end strictly below \(e/n\).

## A pair of sites controls many labels

Write \(u,v\) for the two rows. For every selected bad label \(z\)
choose an affine polynomial \(f_z\) agreeing with \(u+zv\) on a
witness of at least \(t\) sites without a joint affine explanation.
Use all its hits. For two fixed sites interpolate \(u\) and \(v\)
there to a pair of affine polynomials \(A,B\). Every selected word
through those two sites equals \(A+zB\) identically.

The core of \(A,B\) consists of the sites where both received rows
agree with it. Every word on this family must use a site outside
the core, or the pair would explain its witness. Each such site
works for at most one of the labels. Fix one word. The other
words on the family must have distinct extra sites outside its
full hit set. There are at most \(e=n-t\) such sites. This proves
the initial bound \(e+1\) on the number through any pair.

Now retain some of the sites and some of the labels. Let \(N\)
bound the number of remaining sites from above, \(s\) the hits
of each remaining word from below, \(R\) the population through
each remaining pair from above and \(m\) the number of remaining
labels. If \(m>0\) and \(s\ge2\), choose a most popular pair.
Its population \(r\) satisfies
\[
        1\le r\le \min(R,m),\qquad
        m\binom{s}{2}\le r\binom{N}{2}.
\]
Let \(d\) be the number of remaining sites common to these \(r\)
words. Two of the words hitting any further site would force both
rows to agree with the interpolated pair there, hence every one
of the \(r\) would hit. The hits outside the common part are
therefore disjoint. Thus \(r(s-d)\le N-d\) and \(d\ge2\).
For \(r>1\) this gives
\[
               d\ge d_0=\max\left(2,s-\left\lfloor
                     \frac{N-s}{r-1}\right\rfloor\right).
\]
For \(r=1\) take \(d_0=2\).

Remove those labels and the entire common part. Every other word
loses at most one hit, because two would give a more popular pair.
No remaining pair becomes more popular. Continue with
\[
          (N-d_0,\ s-1,\ r,\ m-r).
\]
Stop permissively if there are no labels or fewer than two required
hits. A nonempty population with \(N<s\) is impossible. Try every
allowed \(r\). Starting from one more label than each proposed bound,
every branch fails through the 23-error row, except for the entry 53
handled separately below. At 24 errors we use the separate price calculation.

The [Lean recurrence](../../../ArkLib/Research/ProximityGap/Frontier/PairDeletion.lean)
proves the count from the incidence property and checks the failed
tests in the kernel. Its [application to the bad set](../../../ArkLib/Research/ProximityGap/Frontier/AffinePairDeletion.lean)
uses exactly the evaluations of \(A+BX\). The argument extends to
vector rows by interpolation, subtraction and uniqueness in each
component. A simultaneous discrepancy in even one component pins
the scalar. The same scalar lower bounds apply by repeating the rows.

## Why the exceptional count is 53

For 32 sites the Lean theorem `bad_twelve` gives a direct upper
proof. Here is the extra step. For a proposed family of 54 labels
the recurrence fails if every pair contains at most 17 labels.
Thus the most popular pair has at least 18. Remove at least eleven
common sites and retain 33 other labels, using the initial bound 21.
They have eleven hits each on at most 21 sites. A second recurrence
test fails with pair bound 16. Remove another common part of at least
eleven sites, and keep twelve labels.

These labels must each hit ten of the remaining sites, so there are
exactly ten, all common. Both removed parts must have size eleven,
and each remaining label uses exactly one site of each. By pigeonholing,
two of the twelve share a hit in the first part. Two fixed sites in
the final ten determine an affine pair. The shared hit of two distinct
labels forces this pair to match both received rows there and hence
all twelve labels hit that site. The same holds in the second part.
All twelve hit sets coincide, which makes the joint pair a full
explanation and contradicts badness.

More generally take \(n=3a-1\), \(a\ge8\), and \(t=a+1\).
On any injective grid at most **\(5a-2\)** labels are possible.
On a multiplicative coset they are attained if \(q>n+1\).

Suppose there are \(5a-1\) labels. Each affine family contains at
most \(2a-1\). Apply the same steps, using actual remaining site
counts. The first pair has population at least
\[
           (5a-1)\frac{(a+1)a}{(3a-1)(3a-2)}>(a+1)/2.
\]
It removes at least \(a-2\) sites. The second step therefore has at
least \(3a\) labels, at most \(2a+1\) sites and at least \(a\) hits.
The second population is at least
\[
               3a\frac{a(a-1)}{(2a+1)2a}>(a+4)/3,
\]
so it also removes at least \(a-2\) sites. At the third step the
corresponding bounds are \(a+1,a+3,a-1\). The third population is
at least
\[
              (a+1)\frac{(a-1)(a-2)}{(a+3)(a+2)}>3 .
\]
Again at least \(a-2\) sites disappear. At most five sites remain
and an outside word would need \(a-2\ge6\). Thus all labels belong
to the three selected families.

If a full core has size \(c\le a-1\), its family contains at most
\(\lfloor(n-c)/(t-c)\rfloor\le a\) labels. This gives a total at
most \(2(2a-1)+a=5a-2\). Otherwise all three full cores have at
least \(a\) sites, so two intersect. The corresponding pairs are
distinct, since their whole families were removed in order. They
have just one common site. Both affine differences are multiples
of \(X-x_0\) at that common site \(x_0\). Across the rest of the
other core, a fresh hit can therefore use just one scalar. Each of
these two families has at most \(n-(2a-1)+1=a+1\) labels.
Adding the third gives at most \(4a+1<5a-1\), a contradiction.

## Three families from a rotation

Rescale to the subgroup generated by \(b\) of order \(3a-1\).
Split the exponents \(0,\ldots,3a-2\) by their residues modulo three
into \(D_1,D_2,D_0\) for residues 0, 1, 2 respectively. Here we also
write \(D_i\) for their corresponding sites. The sizes are \(a,a,a-1\)
and \(D_2=bD_1\). Take a nonzero \(\rho\) outside the group and put
\[
             c=(1-\rho)/(b^{-1}-\rho).
\]
Receive the following pairs on the indicated sites.
\[
       D_1:\ (X,1),\qquad D_2:\ (cX/b,c),\qquad D_0:\ (0,0).
\]
The first two families give \(-\rho x\) for all \(x\in D_1\cup D_2\)
by taking the opposite family and one extra site. At \(x\in D_0\)
the first and second families give \(-x,-x/b\). The zero family
gives \(-x\) for \(x\in D_1\) by using both \(x\) and \(bx\) as
extra hits. Every witness has \(a+1\) hits. Its core determines the
two rows uniquely, and they fail jointly at a fresh site.

The first \(2a\) labels lie outside the negative of the subgroup.
The others are indexed, after removing the minus sign, by
\(D_0,b^{-1}D_0,D_1\). These are disjoint by their exponent residues.
The total is \(2a+2(a-1)+a=5a-2\), or 53 at \(a=11\).

## Disjoint blocks for the remaining lower bounds

For any integer \(h\) with \(h(t-1)\le n\) and \(t\ge3\), reserve
\(h\) disjoint sets of \(t-1\) sites. Receive an affine pair on
each set, with independent coefficients for the different sets,
and independent symbols on unused sites. For every pair and every
site outside its set, use the scalar where the received fold equals
that pair's section at the site. There are \(K=h(n-t+1)\) requests.

For one row each discrepancy is a nonzero linear form on the
coefficients and free symbols. No two of these forms are proportional.
Different unordered pairs of owners have different variable supports.
For the same two owners, evaluation at two different sites gives
nonproportional coefficient vectors \((1,x)\). At a fixed site
only one orientation of the owner pair occurs. Free symbols give
their own variables, so the same conclusion holds there.

For \(q>\max(K,\binom K2)\), first choose the second row avoiding
all the \(K\) kernels. With these nonzero denominators fixed, choose
the first row avoiding the at most \(\binom K2\) proper hyperplanes
on which two resulting ratios coincide. This gives \(K\) different
labels. The \(t-1\) core sites and one fresh site always give a
nonjoint witness by uniqueness on the core. Taking
\(h=\lfloor n/(t-1)\rfloor\) gives the asserted lower bounds,
apart from the rotation and aligned-family cases.

## A sufficient condition in higher dimension

Let messages have degree below \(k\ge2\), let \(d=k-1\) and
\(e=n-t\). Choose \(h\ge1\) with \(t\ge k+1\) and \(h(t-1)\le n\).
Put \(u=t-(h-1)d\) and \(H_h=\sum_{j=1}^h 1/j\). If \(u\ge k\)
and
\[
 (h+1)t-n >
 d\binom{h+1}2 + \frac{n}{e+1}\frac{\binom nk}{\binom uk} H_h,
\]
the exact maximum is \(h(e+1)\), under the same field-size
condition for this number of requests. This includes an asymptotic
law for fixed \(k,h\) when \(t/n\) stays in a fixed compact subinterval
of \((1/(h+1),1/h)\).

Use \(k\)-sets in place of pairs and remove a most popular family
at each step. Outside labels lose at most \(d\) hits, by the same
maximality argument. If initially there are \(h(e+1)+1\) labels,
then at step \(i\), counted from zero, at least \((h-i)(e+1)+1\)
remain. Thus the chosen population is at least
\((h-i)(e+1)\binom uk/\binom nk\). By disjointness of fresh hits,
the number of sites removed is at least \(t-id\) minus \(n\) divided
by that population. After \(h\) steps one label still needs \(t-hd\)
sites. Summing contradicts the strict inequality above. The same
affine lower construction works because the \(t-1\) sites now
determine degree-below-\(k\) words too. The general statement and
the rotation argument are written proofs.

## Reproduction

The [verifier](../../../scripts/probes/probe_affine_pair_deletion.py)
maximizes over every integer core size and pair population. On the
actual order-16 and order-32 subgroups of \(\mathbb F_{65537}\) it
constructs the lower examples and counts all their bad labels
independently by two-point interpolation. It checks all entries
and every stated budget transition.

~~~sh
python3 -B scripts/probes/probe_affine_pair_deletion.py
python3 -B scripts/probes/probe_affine_pair_deletion.py --budget 21
~~~
