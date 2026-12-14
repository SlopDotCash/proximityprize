# Uniformity when the number field varies

The [uniform twist result](paley-uniform-twist-grid.md) and its
sharp grid count hold with constants depending only on $D,n,H$
for every number field $K$ of degree at most $D$. Here all points
counted in a single application use **one common field**. There is
no assertion about the union of all algebraic points of bounded
degree. The twist-independent exceptional set can be taken over $K$.
The same weak Bombieri–Lang input is used; the arithmetic induction
now takes place over $\mathbb Q$. The additional geometric input
is the general-type case of subadditivity of Kodaira dimension
([Kollár, as stated in Popa's notes, Theorem 15.7](https://people.math.harvard.edu/~mpopa/483-3/notes.pdf)).

## Several fixed targets

Over an algebraically closed field of characteristic zero suppose an
integral family $X\to Y$ has geometrically integral generic fiber
of positive dimension, and rational maps from $X$ to finitely many
smooth projective general-type targets $M_j$, each dominant on $X$.
Suppose the combined map is generically finite on the generic fiber
onto its image. Then the geometric generic fiber is of general type.

Proceed by induction on the dimension of that fiber. At least one
target, say $M_1$, receives a positive-dimensional image of the
generic fiber. Let $W$ be the closure of the image in $Y\times M_1$.
Its generic fiber is geometrically integral as the image of a
geometrically integral generic fiber. By the moving-family observation
in the linked note applied to $W\to Y$, the geometric generic fiber of
$W$ is of general type. If $X\to W$ is generically finite the assertion
follows immediately by separability.

Otherwise take the relative algebraic closure of the function field
of $W$ in that of $X$, and normalize to obtain a generically finite
cover $W'\to W$ with geometrically integral generic fiber of $X\dashrightarrow W'$.
The generic fiber of $W'\to Y$ is again geometrically integral (it
is dominated by the geometric generic fiber of $X\to Y$) and of
general type by generic finiteness. Apply induction to the smaller
positive-dimensional generic fiber of $X\dashrightarrow W'$: the
total space is unchanged and the combined map remains generically
finite on this fiber. In particular the induced fibration on the
geometric generic fiber over $Y$ has general-type base and general-type
generic fiber. Use smooth projective models and resolve the rational
map; connectedness of the general fiber follows from the field
construction and geometric integrality. Subadditivity gives general
type for the total geometric generic fiber over $Y$, as claimed.
These applications of characteristic-zero geometric results can be
made over $\mathbb C$ by spreading out over a finitely generated
field and embedding it there.

## Arithmetic parameterization

Fix $d\le D$. Parameterize monic separable polynomials of degree $d$
over $\mathbb Q$ and use the universal finite étale algebra obtained
by adjoining a root. Each degree-$d$ number field occurs by a primitive
element. Include the form coefficients as $d$ rational entries in
the power basis of this algebra, restricting to the open locus where
all the forms are squarefree at every embedding. These data constitute
the original parameter $B$. Only rational parameters giving a field
are needed.

Use Weil restriction for twists, coordinates and their parity cover.
Concretely choose a standard affine chart at each projective point,
write every entry including the square root and the twist in the
power basis, and expand the equations by multiplication modulo the
monic polynomial. Invertibility conditions are norm nonvanishing.
Use the finitely many charts and combine their exceptional sets by
closure and finite union. For a field parameter, rational points
of this model correspond to the points over the one specified
number field, with the twist an auxiliary rational parameter.
All equations are of bounded complexity for fixed $d,n,H$.

Apply the same three inductions as in the fixed-field proof to
these families over $\mathbb Q$. In particular arbitrary auxiliary
polynomial cuts in the **rational entries** are allowed; they need
not come from polynomial equations over the field in one conjugate
coordinate. The only change is the geometric dominance test.

Pass to a finite étale splitting cover of $B$ ordering the $d$ roots,
only to perform this geometric test and record exceptional equations.
The components in the argument can equivalently be studied over
the algebraic closure of the generic field of $B$. Each total space
under consideration then has $d$ projections to the separate
conjugate coordinate products $V_j$. If for some geometric generic
component one projection is not dominant, the same alternative
holds for every component by conjugacy, possibly for different $j$.
For each such component choose one of the nondominant projections.
The image closure in that coordinate product is proper. These
finitely many components and closures are defined over a finite
extension of the generic field, so enlarge the finite cover and
shrink $B$ to spread them out with proper image closures in each
fiber. The component closures cover the total family after shrinking.
As before, parameters removed from $B$ are handled by outer induction.

For a given field parameter $b$ choose one embedding
$\iota:K\hookrightarrow\overline{\mathbb Q}$. Each rational point
at $b$ has its conjugate coordinates given by the $d$ embeddings of
one tuple in $V(K)$. The proper exceptional equations just obtained
in any one embedding can be transported to $\iota$ by a field
automorphism of $\overline{\mathbb Q}$ over $\mathbb Q$. Take the
union for all component choices and lifts of $b$ to the finite cover.
To descend the resulting proper sets to $\iota(K)$ take their finite
union of Galois conjugates over $\iota(K)$. The degrees of the
coefficient fields over $\mathbb Q$ are uniformly bounded by the
degree of the fixed finite cover, also after applying an automorphism,
so the number and degrees of the resulting equations stay bounded.
This exceptional set depends only on the original parameter,
not on any twist or auxiliary cut.

If every conjugate projection is dominant, adjoin square roots of
the conjugate twist functions to the auxiliary function field.
The generic auxiliary fiber is geometrically integral, hence total
dominance to each $V_j$ persists under this extension. Untwisting
now gives separate dominant maps to the $d$ fixed general-type
parity covers, using their smooth projective models. On the generic
auxiliary fiber the combined map is generically finite since the
full split coordinate system and the cover entries recover the
original rational entries by an invertible Vandermonde matrix.
Apply the several-target observation above. The geometric generic
fiber is of general type, precisely what is needed for the
fibered-power and bounded-cut step over $\mathbb Q$. This step
is performed on the original rational model, so the auxiliary
choices of splitting fields have no effect on the arithmetic point
bound. Thus the same induction terminates, giving the asserted
uniformity. The final grid argument uses only bounded complexity
and works unchanged.
