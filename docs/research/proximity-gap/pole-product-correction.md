# Product corrections and integer labels at a reciprocal pole

The difference pattern of two oriented path selections is a sufficient pole
label, but it need not be a distinct label. A binary-tree identity gives a
smaller exact label in every field of characteristic other than two. On a
five-level block, an exhaustive census merges **512 pairs** of difference
patterns while preserving their expansion phase. This is a reusable local
refinement, with **no additional production gain from these mergers alone**.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PoleProductCorrection.lean)
proves the integer-signature implication, the Cayley relation and the exact
first and second derivatives of a local product replacement. The finite block
census and physical examples are checked by an
[exact verifier](../../../scripts/probes/pole_product_correction.py).
The separate [overlap refinement](pole-overlap-refinement.md) gives the improved
eighth-rate list ceilings.

## A sufficient integer signature

Use the child relation from the [two-fibre construction](named-two-fibres.md)
and the locator formula from the [reciprocal-pole construction](reciprocal-pole-eighth.md).
For a nonidentity root $z$ write $c(z)=(1+z)/(1-z)$. If $t,-t$ are the
negative-doubling children of $j$, so $jt^2=1$, then

$$c(t)+c(-t)=-2c(j).$$

Consider a complete binary tree of height $n$ edges with field labels satisfying
this relation, and arbitrary integer node coefficients $d$. Define a list
signature recursively. At a leaf it is $[d]$. At a parent, concatenate the two
child signatures and replace each entry $s$ by $-2s+d_{\rm root}$.
Then

$$\sum_{\text{leaves }v}\operatorname{signature}(d)_v c_v
 =(-2)^n\sum_{\text{all nodes }v}d_vc_v.$$

The proof is induction. The leaf sum of a coherent subtree is $(-2)^n$ times
its root label; this accounts for the constant added at every leaf. Multiplying
the child coefficients by $-2$ accounts for the child statistics. Hence equal
integer signatures imply equal whole-tree statistics when $2\ne0$ in the
field. No converse, lower bound on the prime, or linear independence of the
leaf values is needed.

Apply this with $d=a-b$ for the two oriented selections. At fixed support size
and expansion phase the locator value at 1 is fixed, and its logarithmic
derivative is

$$\frac{L'(1)}{L(1)}=\frac{|T|+\sum_vd_vc_v}{2}.$$

Thus equal signatures at the same size and phase give equal quotient values at
the pole. If sizes differ, equality of the signature alone does **not** assert
equality of the locator derivatives. The census retains size in its state.

The depth ambiguity underlying the replacement is also kernel-checked. For
positive integers $u,v$, the equation $(-2)^u+(-2)^v=2$ forces
$(u,v)=(1,2)$ or $(2,1)$. If both depths were at least two, the left side
would be divisible by four. Once one depth is one, the other power is four,
which fixes the other depth. This describes the opposite-orientation ambiguity
on one path; it is not a classification of all global pattern classes.

## The local product and its second derivative

For nonzero $j\ne1$, let

$$F_j(Y)=(Y-j)(Y^2-j),\qquad G_j(Y)=(jY-1)(Y^4-j).$$

The monic version $G_j/j$ replaces three selected roots by five selected roots
in the two oriented trees. Direct polynomial differentiation gives

$$G_j(1)=-F_j(1),\qquad
  G'_j(1)=-F'_j(1)-F_j(1),$$

and, at second order,

$$\boxed{G''_j(1)=-F''_j(1)-2F'_j(1)+12j.}$$

After normalization by the value at 1, the first logarithmic derivative
changes by one, exactly half the change in support size. The centered reciprocal
statistic is therefore unchanged. The second derivative has the additional
term $12j$. It cannot simply be omitted in a repeated-pole construction over
either named field. These identities concern the stated local products;
they do not exclude balanced corrections involving several blocks.

For the two children, the product of their Cayley values is one. Lean also
proves the resulting identity

$$ (c_l^2-1)+(c_r^2-1)=4(c_j^2-1). $$

This identifies the additional statistic at second order. With
$m=|T|$, $S=\sum_v(a_v-b_v)c_v$ and
$U=\sum_v(a_v+b_v)(c_v^2-1)$, logarithmic differentiation gives

$$ 4\frac{L''(1)}{L(1)}=(m+S)^2-2m-2S-U. $$

The identity for a general locator is a written calculation here: substitute
$1/(1-z)=(1+c(z))/2$ into
$L''/L=(\sum 1/(1-z))^2-\sum 1/(1-z)^2$.
Thus the first-order difference label leaves an occupancy statistic to control.
The square-child identity supplies an integer recursion with multiplier four
for that statistic, but no second-order production census is claimed.

## Why fixing both full integer labels gives singleton classes

There is also a structural obstruction to one direct second-order extension.
Lean proves, for **arbitrary nonnegative** depths $a,b,c,d$, that

$$
\begin{aligned}
(-2)^a-(-2)^b&=(-2)^c-(-2)^d,\\
4^a+4^b&=4^c+4^d
\end{aligned}
\quad\Longrightarrow\quad a=c,\ b=d.
$$

Indeed, a difference and a sum of squares determine an ordered integer pair
$(x,y)$ up to $(x,y)\mapsto(-y,-x)$. Two powers of $-2$ cannot be negatives
of each other: absolute values fix their exponents, and the powers are nonzero.

For one-per-path selections in each orientation, the first integer leaf label
is $(-2)^a-(-2)^b$ and the second, using multiplier four and occupancies, is
$4^a+4^b$. Thus their joint values recover both selected depths on every leaf
path. Taking the union of these selected ancestors recovers both supports.
Consequently **fixing both complete integer leaf signatures leaves at most one
support**, at every tree height. This global support consequence is the written
application of the kernel-checked depth theorem.

This excludes obtaining a populous second-order class by fixing these two
complete integer vectors in the one-per-path model. It does not prove that the
two evaluated field moments are injective, and it does not exclude coarser
sufficient labels, different path counts, or a different construction.

## Finite census and physical checks

A five-level oriented tree has 31 nodes and 677 one-per-path antichains. Include
the empty selection for path count zero. The $678^2=459,684$ ordered pairs give
117,627 distinct difference patterns. Grouping by integer signature and the
normalized phase used by the negative-doubling recurrence gives 117,115 classes:
116,603 singleton pattern classes and 512 classes containing two patterns.
All support states remain separate within the class. This calculation is an
exact enumeration of this block, not an extrapolation to larger orders.

The verifier independently compares weighted root-to-leaf sums with the recursive
signature on all 765 pairs at depths three and four. For each of the 512 merged
pairs, it computes the actual exponent supports in the order-256 subgroup of
**both named fields**, and verifies equal expansion phases and equal Cayley sums.
The normalized local phase need not equal the actual phase at a particular
embedded node; the verifier compares the actual phases directly.

It also checks all 255 nonidentity root parameters in each named field against
the three jet identities. Their second-order correction is nonzero in every
case. One local pair of size sixteen is completed to two distinct size-36
quotient supports, both at actual expansion phase 184. In each field the
resulting quotients have equal values at 1. They give two distinct scalar words
around one centre on 8,192 sites, with at least $38\cdot32-1$ agreements each.
Independent expanded-polynomial evaluations check the physical lift.
The two locators have the same value and first derivative at 1, but their
second derivatives differ. In the verifier's ordered pair the differences are:

| Field | $L_S''(1)-L_T''(1)$ modulo the prime |
|---|---:|
| P1 | 208495690616734370191225727620972970950678967889 |
| P2 | 127279292163244236346571433567755682669074977835 |

This is an exact counterexample to inferring a common second derivative from
the first-order signature, support size and phase, in the actual two named
fields. It is not a counterexample to a second-order selection that also fixes
the occupancy statistic. The two-word example does not exceed the production
list budget.

Run:

```sh
python3 -B scripts/probes/pole_product_correction.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PoleProductCorrection.lean
```

The verifier uses exact integer and modular arithmetic under an 8 GiB
address-space cap. The kernel theorem uses only `propext`, `Classical.choice`
and `Quot.sound`. The block enumeration, its realization by selected roots, and
the physical examples remain external to Lean.
