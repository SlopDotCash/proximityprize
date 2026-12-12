# Two families cannot encode both differences in one word

There is an unexpectedly economical way to rule out some pencils on
the [punctured quotient](mca-private-subsets.md). Take two copies of
the bad labels and permute the grid in one copy. A difference of
two masks in the first copy carries an ordered pair of labels.
If one could recover both ordered pairs from **the sum of their
differences**, the two copies would fit too much information into
256 positions.

Counting all possible sums directly fails. There are $5^{256}$
words, much more than the fourth power of the budget. The useful
event is that two sums of unsigned masks have the same prefix.
It costs a ternary letter to force a zero that saves a five-way
choice later. The danger is that one difference might be zero,
in which case the labels in that pair cannot be recovered.
The cost of those coincidences depends on the size of the **binary**
prefix alphabet. Keeping the two costs separate is decisive.

## 1. A counting lemma with no hypothesis on the masks

Put $B=\lfloor p_{\rm BLS}/2^{128}\rfloor$ and $L=B-40$.
Take two lists of $L$ binary vectors of length 256 each. Give their
entries distinct names within each list. Use $x,y$ from the first
list and $z,w$ from the second. The following map has a fiber of
size at least twelve on ordered quadruples with $x\ne y,\ z\ne w$,
even if we require its first 124 coordinates to vanish:
$$
                         (x,y,z,w)\longmapsto x-y+z-w .
$$
Here inequality refers to the names. The two lists can even be the
same and can have repeated words.

To prove this, group $(x,z)$ by the length-$r$ prefix $c$ of $x+z$.
Let $n_c$ be the class size and $m_c$ the sum of the sizes of its two
projections to the lists. Each individual name occurs in at most
$2^r$ classes, since the other prefix is binary. Therefore
$$
                 \sum_c n_c=L^2,\qquad \sum_c m_c\le 2^{r+1}L .
$$
For a fixed $(x,z)$ in the class at most $m_c$ pairs $(y,w)$ in
the class reuse either name. The number of admissible quadruples
with zero prefix is thus at least
$$
 \sum_c n_c(n_c-m_c)_+
 \ \ge\sum_c(n_c-m_c)_+^2
 \ \ge\frac{(L^2-2^{r+1}L)_+^2}{3^r}.
$$
At $r=124$ this is strictly greater than $11\cdot5^{132}$.
The suffix has just $5^{132}$ possible values. This proves the claim
and avoids any assumption about conditional variances.

More generally, if the lists have lengths $a,b$, prefix alphabets of
sizes $u,v$ and a joint tag with $c$ possible values, the same lower
bound is $(ab-av-bu)_+^2/c$. The tag need only be a function of the
two prefixes. The [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaCombinedPrefixes.lean)
proves this general count and the twelve-preimage conclusion for
**any** suffix encoder at the stated alphabet sizes.

## 2. A consequence for a common divisor of degree five

Consider an arbitrary received pair on
$G=\mu_{256}\setminus\{\rho\}$, in dimension 128 over the BLS field.
Assume the minimal common degree is five as in the
[common denominator criterion](mca-common-denominator.md). We use
the homogeneous [error locator identity](mca-repeated-sums.md) so
that grid roots and a root at infinity are allowed.

Let $D$ also denote the length-five divisor of the certificate,
$K$ the algebraic closure of the field, and $R=H^0(D,\mathcal O_D)$.
The two sections $Q_0,Q_1$ of the identity have no common zero on
$D$. Choose a linear combination $Q$ nowhere zero there, and an
independent coefficient direction $Q'$. Set
$$
                   a=Q'/Q\in R,\qquad C=K[a]\subseteq R .
$$
The algebra is unchanged by the choice, since a fractional linear
change with unit denominator has a polynomial expression in a finite
algebra, and so does the inverse change.

**Theorem.** Suppose $\dim C=3$. If a projectivity $\sigma$ preserves
$\mu_{256}$ and the divisor $D$ and
$$
                        C\cap\sigma(C)=K\cdot1,                   \tag{1}
$$
then the number of bad labels at 132 agreements is at most $B$.
The projectivity need not fix the puncture. Its action on $R$ is by
pullback along its inverse.

Here is the proof. Trim each bad witness to 132 sites, preserving
badness. A failed interpolation on the second row is already
witnessed on at most 129 sites. At most five labels have zero
residual by the common denominator criterion. At most five more have
a nonunit direction on $D$, and the coordinate change to the basis
$Q,Q'$ can put one label at infinity. For all other labels, with
new parameter $t$, the error locators $E_t$ obey
$$
                   E_t\,Q(1+ta)=c_t H\pmod D ,
$$
where $H$ is a fixed nowhere-zero section and $c_t\in K^\times$.
This is precisely the error locator identity with constant cofactor.
In particular every $E_t$ is nonvanishing on $D$.

For two labels $x\ne y$ the restricted ratio $E_x/E_y$ belongs to
$C^\times$ and is projectively $(1+t_y a)/(1+t_x a)$. It determines
the ordered pair. Indeed equality up to scale gives an identity of
quadratics after cross multiplication because $1,a,a^2$ are
independent. Comparing constant terms fixes the scale. The distinct
numerator and denominator directions then determine the parameters,
including a possible zero parameter.

If the budget is exceeded, keep $L$ regular labels. Take their binary
error masks extended by a zero at the puncture. Use their images by
$\sigma$ for the second list. The simultaneous signed difference
determines the projective restriction to $D$ of
$$
                        (E_x/E_y)\,\sigma(E_z/E_w).
$$
Indeed the signed exponents give the divisor of this rational
function, determining it up to a constant. Equal degrees remove any
extra linear factor from the projective change of variable.
Every factor is a unit along $D$. Condition (1) recovers each factor
up to a scalar, by comparing two factorizations in the two unit
groups. We can now recover both ordered pairs, contradicting Section 1.

For a reduced divisor, $C$ consists of functions constant on the
three level sets of $a$, by interpolation. Condition (1) says
exactly that the graph joining equal values and their images under
$\sigma$ is connected. For example take
$D=\{0,b,-b,c,-c\}$ with all five points distinct, and
$\sigma(X)=-X$. A partition into $\{0,b,c\}$ and two singleton
classes has this property. This example describes a test on the
divisor, without asserting that the corresponding pair has many
bad labels.

## 3. Boundary of the result

The [exact verifier](../../../scripts/probes/probe_mca_combined_prefixes.py)
checks the numerical margin and small binary cases. The algebraic
application and the passage from a signed mask to a rational function
are written arguments. The count has room for up to eleven possible
decodings. The proof here gives just one under (1). A divisor with
no nonidentity grid symmetry is outside this application. It also
leaves other image dimensions and variable cofactors unresolved.
In particular it does not settle the whole rank-128 case, even before
returning to larger ranks on the original grid.
