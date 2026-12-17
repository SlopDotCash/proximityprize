# Why a few missing hits do not necessarily cost a degree

The [partition test](mca-fiber-compression.md) asks what the large fibers
could be. Suppose we have found some. We would like to pass to the small
quotient even though the missing sites can vary with the challenge.
Multiplying by a vanishing polynomial costs degree. Working directly
in the fibers has a different effect. It costs a single erased position
in each affected scalar word, possibly a different position for each
word. This works for arbitrary rational maps with complete fibers.

There are two ingredients. First, the errors cannot move independently.
Second, for a rational map there is a coordinate system in which a
missing hit affects just one coordinate. The coordinate system comes
from the numerator of the divided difference of the map.

## Local discrepancies supported on a common set

On $N$ sites fix words $u,v$, distinct labels $z_i$, and messages
$f_i$ of degree below $k$. Let $S_i$ have size $A>k$ and put
$E_i=L_{G\setminus S_i}$. Permit discrepancies
$$
 D_i=\{x\in S_i:f_i(x)\ne u(x)+z_iv(x)\},\qquad |D_i|\le e .
$$
There is no requirement outside the sets $S_i$. Let $R$ be the rank
of the pairs $(E_i,z_iE_i)$ and choose any basis indexed by $B$.

**Theorem.** If $(R+1)e\le A-k$, all $D_i$ lie in
$\Sigma=\bigcup_{b\in B}D_b$. Moreover, every linear relation among
the locator pairs holds for $E_i f_i$ as well.

Indeed, take a basis expansion with coefficients $c_b$.
The polynomial
$$
                  E_i f_i-\sum_{b\in B}c_bE_b f_b
$$
has degree below $N-A+k$. Off $\Sigma\cup D_i$ one can replace every
$f_j$ in a product by $u+z_jv$, since the locator vanishes outside
$S_j$. The polynomial vanishes on at least $N-(R+1)e$ sites, hence
identically. Now at each site outside $\Sigma$ apply this identity
to the basis only. It gives $E_i f_i=E_i(u+z_iv)$ there, so there is
no new discrepancy. The [Lean theorem `simultaneous`](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberCompression.lean)
proves the expansion step with the sharper condition
$|\Sigma|+|D_i|\le A-k$.

## The coordinate system on a complete fiber

Let $Y=\phi(X)=P(X)/Q(X)$ have degree $d$, and suppose $G$ consists
of $s$ complete fibers of $d$ distinct finite sites. Use a target
chart with all these values finite. Take $k=Kd$, and each $S_i$
the union of $t>K$ of these fibers. Its complementary locator is
up to scaling
$$
                   Q^{s-t}\prod_{y\notin I_i}(\phi-y).
$$
Here $I_i$ is the quotient mask and the product runs over unselected
values among the $s$. Thus $R\le2(s-t+1)$. In addition to the
hypothesis in the last section suppose $|\Sigma|\le d$.

For a missing site $a\in\Sigma$ form the polynomial
$$
 B_a(X)=\frac{P(X)Q(a)-P(a)Q(X)}{X-a}.
$$
It has degree below $d$, vanishes at every other point of its fiber,
and is nonzero at $a$ by simplicity. Furthermore **all these polynomials
are independent even when their sites lie in different fibers**.

To prove this, the two-variable quotient defining $B_a$ has degree
below $d$ in each variable. Its coefficient matrix is the Bézout
matrix. It sends the Vandermonde column $(1,a,\ldots,a^{d-1})$ to
the column of coefficients of $B_a$. On the $d$ sites of one complete
fiber its outputs form a basis by the just-proved vanishing. Thus the
matrix is invertible and any at most $d$ distinct inputs give
independent outputs. This proof needs no formula for the resultant.

Extend the $B_a$ to a basis $B_1,\ldots,B_d$ in degree below $d$.
Every message has a unique expansion
$$
 f(X)=Q(X)^{K-1}\sum_{\ell=1}^d B_\ell(X)q_\ell(\phi(X)),
                   \qquad \deg q_\ell<K.                           \tag{1}
$$
The right side has degree below $Kd$. Its coefficients are unique
by evaluating on $K$ full fibers, where the basis evaluation matrix
is invertible. Equality of dimensions proves existence.

Apply the same fiberwise change of coordinates to both received
rows. Each channel now has two quotient words. On mask $I_i$ the
folded message in channel $\ell$ agrees exactly, except possibly at
the **one** quotient value $\phi(a)$ if $B_\ell=B_a$ is one of
the designated error directions. Indeed the evaluation unit vector
at $a$ is a nonzero multiple of that single basis column on its
fiber. This gives the converse too. Failure in a designated channel
at the permitted value changes the original word only at its own site.
One can thus enforce an error budget by counting the actual channel
failures.

No hypothesis about repeated masks was needed. With repeated masks,
two different labels determine joint representatives separately in
each channel on all its unerased sites. The remaining $t-1\ge K$
values suffice for uniqueness. Any third label then gives the
corresponding affine combination of these representatives.

## A useful test when the quotient has one extra compatible word

Here is an intrinsic way to inspect a family of reused masks. For
each integer $j\le t$ write $\mathcal V_j$ for the vector space of
words on the $s$ quotient values interpolable at degree below $j$
on every mask in the family. Suppose $t\ge K+2$ and
$$
 \mathcal V_K=\mathrm{RS}_K,\qquad
 \mathcal V_{K+1}=\mathrm{RS}_{K+1}+\langle W\rangle,
          \quad W\notin\mathrm{RS}_{K+1}.
$$
Write $W_I$ for the unique degree-at-most-$K$ representative on mask $I$.

All unerased channels have one global polynomial per row. In a
channel with an erasure at $y$, multiply the received quotient word
by $Y-y$. It now lies in $\mathcal V_{K+1}$, since the value at the
erasure is zero and the other values on each mask have their
degree-below-$K$ representative. Hence
$$
                   (Y-y)u_\ell=A+cW,\qquad \deg A\le K .
$$
On every mask, $(Y-y)q_{\ell,I}=A+cW_I$ identically by interpolation.
Evaluation at $y$ both globally and in this identity proves
$$
             c\ne0\quad\Longrightarrow\quad W_I(y)=W(y)
                     \quad\text{for every mask }I.
$$
Conversely, if the simultaneous equalities hold, the divided words
$(W-W(y))/(Y-y)$ away from $y$ and the analogous divided polynomials
on each mask exhibit exactly this freedom. Thus a nonconstant
channel is possible precisely at a common hit of **all** the
representatives, including their extrapolations.

For the eighth-root construction take the 254 nonpole values, include
the entire padding fiber in the 132-element masks, and use $K=128$.
If the two dimensions above hold with
$W=L_{I_*}/(Y(Y^2-1))$ and
$W_I=(L_{I_*}-L_I)/(Y(Y^2-1))$, the allowed erasures lie over
$\bigcap I$ because $W-W_I$ vanishes exactly on $I$ among these
values. If the intersection consists just of the padding value, any
nonconstant channel must therefore be located there. This recovers the
geometric source of the special role of the missing padding site.

## Range and limits

For $d=2m=2^{23}$, $s=128$, $t=66$, $K=64$, the rank is at most 126.
At most 66,576 missing hits per mask ensure both
$127e\le2d$ and $126e\le d$. No prior common error set is needed.
With a dihedral map one must use only its complete fibers, so $s$ can
be smaller. The expansion, the erasure description and the dimension
test above are written deductions from the lifting lemma. This
test still needs information on the family of quotient masks. A
large population alone has not been shown to force the two dimensions.
The [coordinate check](../../../scripts/probes/probe_mca_fiber_compression.py)
tests three distributions of four error sites for a rational function
of degree four over the field of order 1009.
