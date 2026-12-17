# Recovering a syndrome after forgetting which sites were erased

## A question suggested by the list problem

On a set of sites, a polynomial agreeing with a word gives an
annihilator of the syndrome. Its roots are the errors. Restricting
the word to fewer sites changes the syndrome in a predictable
way. The [cubic calculation](list-triple-exchange.md#7-four-different-deletions-of-a-37-set)
uses two full restrictions to recover one larger check. Here we
discard almost all the information in *each* restriction. How much
of the original word is still determined?

The experiment is the following. Delete $c$ sites in every possible
way. For each remaining word keep only the shortest homogeneous
annihilator. Delete the information about which sites were removed,
then remove all repetitions. In the range below the resulting **set**
determines the original word up to scaling and addition of a codeword.
In particular it determines the entire list-size function at that
word, at every radius.

The reason is that these forms have very short polynomial relations.
Taken together the relations recover two rational coordinates for
each form. These coordinates have poles precisely where the deletion
made a difference. The difficult case occurs when different deletions
give identical forms. There the nonzero minors of the coordinates,
evaluated after common normalization, recover the missing sites by
a strict majority test. No smoothness of the grid is involved.

## 1. Statement and conventions

Let $J$ consist of $N$ distinct finite sites of a field $K$. Write
$V_i$ for binary forms of degree $i$, zero for $i<0$. Use the
affine chart in which $L_E=\prod_{x\in E}(X-x)$, remembering
homogeneous degrees and all factors at infinity.
Fix $1\le k<N$ and a scalar word $w$. Suppose
$$
              N-k=2d+c,\qquad c\ge1,\qquad 2c<d.
$$
Put $m=N-k-1$, $e=d+c$ and define
$$
 h(F)=\sum_{x\in J}w(x)F(x)/L'_J(x)\quad(F\in V_m),\qquad
 I_i=\{Q\in V_i:h(QV_{m-i})=0\}.
$$
Let $a$ be the smallest degree with $I_a\ne0$.
Assume **$a\ge d+1$**. For $|E|=c$ consider the functional
$h_E(F)=h(L_E F)$ on $V_{2d-1}$. This is the same interpolation
formula for the restricted word, since on $J\setminus E$ the
derivative of $L_J$ is $L_E L'_{J\setminus E}$.

**Theorem.** Each $h_E$ has a unique shortest annihilator $q_E$
up to scale. Given $J,k,c$ and only
$$
                \mathcal Q=\{[q_E]:E\subseteq J,\ |E|=c\},
$$
one recovers $[h]$ among words satisfying the hypotheses.
In fact the subset of observations of degree **exactly $d$**
already suffices. Only kernel computations on the original grid
are needed to specialize the relations. No multiplicities or
relations between the indices are supplied.
All assertions are over $K$ and hold in arbitrary characteristic.

For example take $N=2^{30}$ at any of the four rates and $c=2$.
The hypothesis says exactly that the shortest degree is maximal,
$(N-k)/2$. More generally any even $c<(N-k)/5$ works for those
words, and for words with $a\ge (N-k-c)/2+1$. This includes the
[maximum-degree construction](list-full-apolar.md) whose list
already exceeds the sponsor budget one hit below the proposed
sixteenth-rate threshold. Recoverability by itself therefore does
not establish a small list.

### Elementary facts about the ideal

The interpolation pairing kills every polynomial word of degree
below $k$ by the leading coefficient formula. As $F$ varies it
has rank $m+1=N-k$ on words by injectivity of evaluation of $F$.
Thus $[h]$ determines $w$ up to the stated operations. Those
operations transport every list by the same affine bijection.

Here are details of the two-generator description to avoid any
assumption about ordinary differentiation in positive characteristic.
The spaces $I_i$ form a homogeneous ideal $I$. The quotient dimensions
in degrees $i,m-i$ agree by transposing the pairing. Hence
$a\le\lfloor m/2\rfloor+1$. Choose $0\ne A\in I_a$ and set
$b=m+2-a\ge a$. For $a\le i<b$ the space $I_i$ consists of the
multiples of $A$. Indeed $I_{b-1}$ has dimension $b-a$ by symmetry
with $a-1$, so this holds at $b-1$, then below by taking all
multiples up to that degree. At $b$, symmetry with $a-2$ gives
one new generator $B$ outside $A V_{b-a}$. Here $a\ge d+1\ge4$.

The forms $A,B$ are coprime. If their gcd has degree $g>0$,
then $g<a$. After division by the gcd their multiples span all
forms in degree $a+b-2g-1$, by the dimension count for two
coprime forms (their first relation has degree $a+b-2g$).
Multiplying back and raising the degree to $m$ shows that
the gcd annihilates $h$, a contradiction. Thus in degree $m$
the multiples of $A,B$ span the kernel of $h$ by dimensions.
In degrees $b\le i\le m$ they give exactly $I_i$ by the same
dimension count and symmetry with $m-i<a$. In particular
$b\le e$ and
$$
 W=V_{e-a}\oplus V_{e-b}\ \longrightarrow I_e,\qquad
 (u,v)\longmapsto Au+Bv
$$
is an isomorphism of dimension $c+1$. Below degree $a+b$ there
is no nonzero homogeneous relation on $A,B$.

## 2. The rational direction chosen by a deletion

Let $\phi_x$ be evaluation of $Au+Bv$ at $x$ on $W$. Each $\phi_x$
is nonzero and all these rows span $W^*$ since $N>e$.
The $c$ constraints indexed by $E$ have a nonzero common solution.
Any two solutions have determinant of degree $2e-a-b=c-1$
vanishing on $E$, since at each such site both pairs lie in the
kernel of $(A(x),B(x))$. Thus all solutions give the same
projective direction over $K(X)$.

Divide out all common factors to obtain a primitive column
$\lambda=(u,v)^{\mathsf T}$ with respective degrees $\ell-a,\ell-b$.
A zero coordinate is allowed. Define
$$
      P=Au+Bv,\quad S=\{x\in J:P(x)=0\},\quad j=\ell-d .
$$
We have $1\le j\le c$. A deletion $E$ chooses this direction
exactly when $|E\cap S|\ge j$. Indeed every column in the
direction is a polynomial multiple of the primitive column,
and its multiplier must vanish on $E\setminus S$. In degree
$e$ this leaves precisely
$$
       \lambda L_{E\setminus S} V_{\delta},\qquad
       \delta=e-\ell-|E\setminus S|=|E\cap S|-j .
$$
Consequently the degree-$d$ annihilators of $h_E$ are exactly
$(P/L_{E\cap S})V_\delta$. The factor $q_E=P/L_{E\cap S}$
already annihilates $h_E$, since $L_Eq_E$ is a multiple of $P$.
Every shorter annihilator would yield all its multiples in degree
$d$, hence would be divisible by $q_E$ by taking their gcd.
This also proves uniqueness in its own degree. The rows on $E$
are independent precisely when $\delta=0$.

The effective removed factor $R_E=L_{E\cap S}$ can be smaller
than $L_E$. Put $U_E=\lambda/R_E$, choosing scales to have
$$
                         q_E=(A,B)U_E.                       \tag{1}
$$
All rational coordinates below are in the fixed affine chart.

## 3. Recovering two rational rows from the forms alone

First allow repeated columns in the proof. From the observations
compute the rational span of the following rows of coefficients.
Take homogeneous relations on at most three observations, with
each term of the same total degree at most $d+1$.
These rows annihilate the matrix $U$ of columns $U_E$. Indeed
substitute (1) and clear the at most three denominators.
This gives a relation on $A,B$ of degree at most
$$
                d+1+3c<2d+c+1=a+b.
$$
Both coefficients must be zero. In particular repeated projective
observations give identical columns after consistent scaling.
We will prove that these rows span the *whole rational kernel*
of $U$, so their annihilator recovers its two-dimensional row space.

Choose a basis of evaluation rows indexed by a $(c+1)$-set $T$.
The pairs in $W$ corresponding to $E=T-x$ are a dual basis
up to scalars. The corresponding rational columns have rank two,
since $W$ includes both coordinate directions. Their scalar forms
$q_E$ span at most two dimensions over $K$. To see this, the
functional $h(L_T\,\cdot)$ on $V_{2d-2}$ has no annihilator
of degree $d-1$, by independence of $T$ on $I_e$. Its degree-$d$
annihilators have dimension two by symmetry with degree $d-2$,
and include all these $q_E$. Their span must have dimension two
by the lifting of constant relations. The constant relations
against two basis forms therefore leave only two free columns.

Now exchange one row of $T$ to obtain another basis. Each new
deletion column other than the one shared deletion arises from
three $c$-sets $F+x,F+y,F+z$, where $|F|=c-1$ and two of the
sets come from the old basis. Their degree-$e$ solutions lie
in the two-dimensional kernel of the rows on $F$. The two old
ones span it. Expressing the new solution in these two and
dividing the corresponding forms by $L_F$ gives a relation on
the three $q$'s with coefficients proportional to $X-x,X-y,X-z$.
Its total degree is $d+1$, so it also recovers the new column.
Basis exchange reaches every basis, hence every independent
$c$-set.

Finally for a dependent $E$ replace $\delta$ members of
$E\cap S$ by fresh sites outside $S\cup E$. There are enough
since $|S|\le e$ and $N-e-c=k+d-c>c$. The new deletion has
the same direction and zero defect. Its shortest form equals
$q_E$ times the removed linear factors, a two-term relation of
total degree $d$. This reaches every column. It proves the kernel
claim, since the observations on the first basis had rank two.
Identifying all duplicate columns preserves the proof. Every relation
used above descends by adding coefficients at equal columns, and
the two independent columns remain independent.

## 4. Detecting the missing factors

The recovered rational row space specifies $U$ up to one invertible
two-by-two matrix over $K(X)$. It therefore identifies the classes
of proportional columns. Each such class is precisely one direction
$\lambda$. Call a class rich if it contains two distinct observations.
By §2 this is equivalent to $|S|>j$. Indeed one can delete any
$j$ members of $S$ and $c-j$ sites outside $S$. In a rich class
the least common multiple of all the observations is exactly
$P$, since the gcd of the corresponding removed factors is one.
We now know $P,S$ and $R_E=P/q_E$ for all rich observations.

At any site $x$, take all two-by-two minors and scale them together
to minimum order zero there. The pattern of nonzero residues is
intrinsic, since row changes multiply every minor by the same
determinant. In the original representation every pole is simple,
and all pole residues are nonzero in the line
$\ker(A(x),B(x))$. Thus minors have at worst simple poles.
A column with no pole is called regular at $x$.

There is a regular column with $q_E(x)\ne0$ and there is also
a pole column. Indeed take a basis $T$ containing $x$. The
dual vector of $\phi_x$ has nonzero evaluation under $\phi_x$
and its deletion omits $x$ from $E$. The other dual vectors
span $\ker\phi_x$, whose evaluations as pairs at $x$ fill the
one-dimensional kernel line, since evaluation $W\to K^2$
is surjective. Some such pair is nonzero there. Its corresponding
column, the degree-$e$ pair divided by $L_E$, has a pole.

It follows that the minimum order is $-1$. After normalization
two regular columns give a zero residue, and a pole paired with
a regular column with $q_E(x)\ne0$ gives a nonzero residue.
If a rich class has $x\notin S$ this gives a known regular partner
detecting all poles.

### Why a majority suffices without multiplicities

Suppose every rich class has $x\in S$. Among the other classes
$|S|=j$, so their deletions are exactly the $c$-sets containing
$S$. They each have one observation, with $R_E=L_S$. Every regular
one of these observations has $q_E(x)\ne0$.

For each pole among these classes choose one deletion $H+x$
realizing it, $|H|=c-1$. For each $z\notin H+x$ the deletion
$H+z$ cannot choose a rich class. Replacing $z$ by $x$ would
preserve eligibility in any such class, a contradiction.
Hence it chooses a class with root set $S_z\subseteq H+z$.
This set must contain $z$, since otherwise $H+x$ would also
choose it. The $S_z$ belong to different regular classes.
The subsets $H\setminus S_z$ are pairwise disjoint. A common
member $y$ for $z,z'$ would make the deletion
$(H-y)+z+z'$ contain both $S_z,S_{z'}$.

Consequently at least $N-2c+1$ choices give $S_z=H+z$. Each
such regular class is counted at most $c$ times across the pole
classes, since removing one site of its root set determines $H$
and then the original pole class. Since $N-2c+1>c$, regular
classes strictly outnumber pole classes whenever there is a pole
in this comparison. Thus among observations outside the rich
classes the poles are exactly those giving a nonzero normalized
minor against more than half of those observations. This also
works with no poles, when all the minors in the comparison vanish.

Repeating over all sites recovers every $R_E$, hence all $P$'s.
Their multiples in degree $e$ span $I_e$ by the dual basis in §3.
Since both generator degrees are at most $e$, multiplying by
$V_{m-e}$ recovers $I_m=\ker h$. This proves the theorem.

### Computing the minors by specializing first

In fact one can specialize the short relations at any finite
argument $z$ *before* computing their kernel. The kernel still
has dimension two. For a site $z\in J$, start §3 with a basis
containing $z$. Reach every basis containing $z$ by exchanges
keeping $z$. At each step the new coefficient is a nonzero
scalar times $X-y$ at the newly inserted site $y\ne z$. Thus
it does not vanish at $z$.

An independent $E$ that cannot be extended by $z$ and does not
contain $z$ still has a basis extension $E+w$. Choose $y\in E$
with nonzero coefficient in the expansion of $\phi_z$ on $E$.
Then $(E-y)+z+w$ is a basis containing $z$, and exchanging
$z$ for $y$ recovers the desired column by a coefficient
nonzero at $z$. For dependent sets choose the $\delta$ sites
removed in §3 to avoid $z$, possible because $j\ge1$.
If $z$ is outside the grid no exchange factor vanishes at all.
This proves nullity at most two. The argument applies also
after removing repetitions by expanding any solution on the
distinct columns to the repeated list.

Outside the grid, the two rows of $U(z)$ still have rank two
by the dual basis. On the grid use the row of values $q_E(z)$
and the residue row of any fixed linear combination of the two
rows of $U$ not zero on the pole line. They solve the specialized
relations and are independent by the regular partner and genuine
pole found above. The minors of these two rows are precisely
the normalized residues up to common scale, since the change of
rows has determinant of order one. Thus rank two holds everywhere.
To distinguish the proportionality classes it suffices to use
$c$ distinct arguments off the grid, extending the field if needed.
After clearing the two denominators each minor numerator has
degree at most $2e-a-b=c-1$.

### Discarding the external points and the degree drops

One can avoid all external evaluations. Formally, for columns $i,j$
put $D_{ij}=L_J\det(U_i,U_j)$. This is polynomial because the poles
of the minors are simple and lie on the grid. The numerator before
division by $R_i R_j$ in the minor has degree at most
$\ell_i+\ell_j-a-b$. Subtracting $\deg R_i+\deg R_j$ gives
$$
      \deg D_{ij}\le N-c-1-\delta_i-\delta_j .
$$
At each site the matrix of its values equals the normalized
minors there up to a common nonzero factor. Thus nonproportional
columns have a nonzero minor on at least
$c+1+\delta_i+\delta_j$ of the original sites. All-zero minors
on this grid detect proportionality exactly.

Now keep only the degree-$d$ observations. These come precisely
from independent deletions. Both rank arguments already worked
for these before considering the dependent sets. Every direction
still occurs, since any $j$-subset of $S$ can be completed to a
deletion with $c-j$ sites outside $S$. Their lcm recovers $P$ in
every rich class. Every deletion giving a singleton class was
independent to begin with. Finally the regular partner and pole
at each site and the spanning set for $I_e$ came from dual bases.
This proves the stronger assertion.

## 5. Two limits of the result

The assumption on the shortest degree matters. Take $a=d$,
choose $A$ of degree $d$ avoiding all sites and vary $B$ of degree
$d+c+1$ coprime to $A$. Then every shortest observation is $A$.
Indeed $L_E Q$ in degree at most $e$ must be a multiple of $A$,
forcing divisibility of $Q$ by $A$. For a direct example take
$A=Z^d$ and $B=X^{d+c+1}$ or $X^{d+c+1}+X^{d+c}Z$.
In degree $m=2d+c-1$ let $h$ extract the coefficient of
$X^{d+c}Z^{d-1}$ after reduction by these two generators.
The two functionals differ, as seen on $X^{d+c+1}Z^{d-2}$.
For the degree range needed, no further annihilators occur.
A nonzero remainder supported at exponents $i\le d+c$ of $X$
and exponents below $d$ of $Z$ pairs nontrivially with the
monomial completing its largest $X$ exponent to $d+c$ and its
corresponding $Z$ exponent to $d-1$. Smaller terms then vanish
modulo $Z^d$. The pairing argument of §1 realizes each functional
by a word.

More generally, for any nonzero parent with $1\le a\le d$,
all annihilators in degree through $e$ are multiples of the
shortest one $A$, since $b\ge e+1$. The dimension argument for
$I_{b-1}$ in §1 still applies, including $a=1$.
Thus $q_E=A/\gcd(A,L_E)$ and their lcm is $A$, because each
site can be avoided. The full observation set recovers exactly $A$.
The possible parents lie in the $a$-dimensional annihilator of
$A V_{m-a}$. For $a=1$ the projective parent is unique. For $a\ge2$,
on any projective line in that space through the given parent,
a nonzero maximal minor of the degree-$(a-1)$ pairing at the parent
is a homogeneous polynomial of degree $a$ in the two line parameters.
All but at most $a$ points therefore still have shortest degree
$a$ and identical data. Over a finite field this leaves at least
$|K|+1-a$ indistinguishable parents.

At the other extreme, even complete reconstruction of $h$ leaves
the problem of counting its split annihilators with distinct
messages. The [error-set moment proof](list-error-moments.md)
works directly at the proposed agreement thresholds. It uses
a different observation, counting split forms with multiplicity
on much smaller sets. The degree inequality in §3 does not hold
at that scale. A bridge between these two ranges would have to
use more than the short three-term relations used here.

### Verification

The [finite replay](../../../scripts/probes/probe_list_erased_syndrome.py)
starts with the set of shortest forms, without the deletion indices,
builds the short relations and solves them only at the sites.
It also checks the lower bound on the number of nonzero minors
and reruns recovery after discarding every shorter observation.
It checks projective recovery over three prime fields, one of which
is exhausted by the grid,
including examples with repeated observations, a drop in shortest
degree and a need for the majority rule. It also tests the two
indistinguishable parents at the excluded boundary $a=d$.
The general theorem is a written proof.
