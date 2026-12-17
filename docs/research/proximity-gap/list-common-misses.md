# Scattered misses can have one common denominator

A separate error locator for each message can cost a great deal. Yet
the received word has only 256 interpolants on the fibres. Taking a
divided difference on any 33 of them eliminates the message. All
these differences lie in a space of dimension at most 224, even if
the list is enormous. When the errors are sparse, this bound on
dimension becomes a bound on their **union**.

## Statement

Use the [physical parameters](list-physical-descent.md) at eighth
rate, with $n=256h=2^{30}$, $Z=X^h$, $k=32h$, any eligible prime and
any positive interleaving width. Write $B=\lfloor p_{\rm BLS}/2^{128}\rfloor$.
For each of $M$ distinct messages choose 34 labels of $Z$. Assume
there are at most $d$ physical misses against a common arbitrary
word across the chosen fibres of each message, with $225d\le h$.
This permits $d=18641$. No restriction on the difference span or
additional hits is required.

1. Every one of these selected misses is in a common set $R$ of
   at most $224d$ physical sites. This also holds for 33 labels
   per message, even for a mixture of selectors of different sizes
   at least 33.
2. For 34 labels per message and $M\ge B$, put
   $D(X)=\prod_{u\in R}(X-u)$. There is a message $G$ and a set
   $J$ of at least 215 labels such that on every fibre $Z=a$ in
   $J$ the word satisfies
   $D(X)(W(X)-G(X))=C_a(X)$ with $\deg C_a<\deg D$.
   More than $0.13097M$ messages, all with selectors contained in
   $J$, satisfy
   $$
    D(X)(F(X)-G(X))=\sum_{j=0}^{32} C_{F,j}(X) Z^j,
    \qquad \deg C_{F,j}<\deg D .
   $$
   The last identity holds as a polynomial, including between the
   evaluation sites. Here $G$ can be any member of this sublist.

[Section 5](#5-one-physical-site-cannot-be-repaired) also forces more
than a fifth of the population to miss one common selected site even
after its symbol is changed optimally.

There is an exact description of the remaining data on $J$ as
several scalar constraints, each with just one possible missing
label. It is given in Section 4. The hypothesis on the original
34 fibres remains a serious restriction. An agreement set of size
$34h$ alone need not come close to satisfying it.

For lists of size at least $B$ with 34 labels per selector, the
[density argument](list-dense-checks.md) improves the common
set bound to fewer than $44d$ sites for $0<91d\le 2h$.
The [two-label theorem](list-hole-anchors.md) applies directly
to this larger range.

## 1. An error visible in a divided difference

Let $V$ be the space of polynomial vectors of degree below $h$
and let $w(a)\in V$ interpolate the word on the fibre $Z=a$.
Group message coefficients into blocks to write the message as
$F(Z)\in V[Z]$ of degree at most 31. For a site $u$ put
$A_u=(X^h-u^h)/(X-u)$. For a selected label $a$ the residual
$w(a)-F(a)$ is the sum of $A_u$ times nonzero vector coefficients
at exactly its missed sites $u$, by interpolation on the fibre.
Any at most $h$ distinct $A_u$ are linearly independent by the
Vandermonde determinant. Independence with vector coefficients
follows componentwise.

For every 33-set $T$ in a selector form the vector
$$
 s_T=\sum_{a\in T}\frac{w(a)}{L_T'(a)},\qquad
 L_T(Z)=\prod_{a\in T}(Z-a).
$$
The coefficient of degree 32 in the interpolation of $F$ vanishes.
Thus $s_T$ is supported on the missed sites over $T$. The supports
of the individual summands after subtracting the message are
disjoint, and the denominators are nonzero. Each such miss has a
nonzero coefficient.

All the linear functionals giving $s_T$ annihilate the scalar
polynomials of degree at most 31 on 256 labels. Their image under
evaluation on the fixed vector data $w$ has dimension at most 224.
Choose a basis among the $s_T$ and take $R$ to be the union of the
supports representing this basis. It costs at most $224d$ sites.
For any other $s_T$, subtract its expansion in that basis. This
gives a dependence among at most $225d\le h$ distinct atoms.
Independence puts every miss in $R$, since every selected site
occurs in some such 33-set. We may take $R$ to consist of exactly
the selected misses.

## 2. How much information can projection erase?

There is a statement about the chosen sets alone. In the free vector
space on the 256 labels let $H$ be the span of all degree-below-32
interpolation checks on the chosen sets. On each 34-set the checks
form a two-dimensional subspace spanned by the divided differences
on its 33-subsets. Two such checks with different omissions are
independent because of their supports.

Use the auxiliary vector word $a\mapsto e_a\bmod H$, where $e_a$
is the coordinate vector. Every chosen set agrees completely with
a unique vector polynomial of degree at most 31. This follows by
interpolation on 32 labels and the two remaining checks. Group
messages by this polynomial $P$ and let $m_P$ be the number of
**all** labels of agreement with the auxiliary word. Two different projected polynomials share at
most 31 such labels. Two distinct original messages cannot share
33 selected labels, since $33h-2d>32h$.

Fix a 31-set $I$ inside a selector. Among the selectors of a single
class through $I$, the extending triples on $m_P-31$ labels meet
in at most one label in pairs. The number through each vertex is
at most $\lfloor(m_P-32)/2\rfloor$. Hence the class costs at most
$$
 A(m_P)=\left\lfloor
 \frac{(m_P-31)\lfloor(m_P-32)/2\rfloor}{3}\right\rfloor
$$
through $I$. Give each message weight
$w_P=\min(1,73/A(m_P))$. Write $s$ for the sum of weights and
$b=\binom{34}3=5984$.

For a starting selector $T$ consider neighbours through the core
$I=T\setminus Q$ in **different** classes. Their projected
differences are nonzero vector multiples of $L_I$. All three of
the neighbours' new labels are outside $T$, since an additional
common agreement would identify the projected polynomials. On
any pair $x,y$ of these new labels, the two residual vectors of
the starting projected polynomial are both nonzero and proportional.
Their scalar ratio fixes $L_Q(x)/L_Q(y)$ as in the
[triple count](list-physical-descent.md#counting-the-triples-in-a-ratio-bucket).
For fixed $Q,x,y$ there is at most one neighbour, since its
selector must contain the same 33 labels $I\cup\{x,y\}$. Thus
the charge $188145$ from that count applies to all three pairs
of every such neighbour, summed over all deletion triples of $T$.

Let $s_I$ be the total weight through $I$. Each starting message
sees at most 73 weight from its own class per core, including
itself. The remaining weights are at most one. Consequently
$$
 \frac{b^2s^2}{\binom{256}{31}}\le\sum_I s_I^2
 \le s(73b+188145/3),\qquad s<0.74995B .
$$
The last inequality uses the minimum budget and the exact binomial
coefficient.

## 3. Recovering the weight of the smaller classes

A class on $m$ labels has at most $\binom m{33}/34$ messages by
disjointness of their 33-subsets. Write $\delta(m)=1-w_P$ at
that size. It vanishes through 53 and is nondecreasing afterwards.

For an interval $a\le m\le c$, fix an $i$-set with $0\le i\le31$.
Trim all the agreement sets through it to size $a$, keeping the
fixed set. Outside the fixed set they have size $a-i$ and meet in
at most $31-i$ labels. By Cauchy–Schwarz on the site degrees there
are at most
$$
 J_i(a)=\left\lfloor
 \frac{(256-i)(a-31)}{(a-i)^2-(256-i)(31-i)}
 \right\rfloor
$$
when the denominator is positive. Indeed for $q$ trimmed sets the
sum of squared degrees lies between $q^2(a-i)^2/(256-i)$ and
$q(a-i)+q(q-1)(31-i)$.

Charge each class to all $\binom mi$ sets of this size in its
agreement set. The ratio $\binom m{33}/\binom mi$ increases with
$m$. The total deficit on the interval is therefore at most
$$
 \min_i \binom{256}i J_i(a)
 \frac{\binom c{33}}{34\binom ci}\delta(c).
$$
Summing over consecutive two-size intervals from 54 to 79, then
one size at a time through 143, gives less than $0.11907B$.

At most one class has $m\ge144$, since $2\cdot144-256>31$.
Its weight deficit must exceed $M-0.86902B$, so its population
exceeds $0.13097M$ for $M\ge B$. Even the full population cap
$\binom{214}{33}/34$ is less than $0.13097B$. Thus this class
agrees on at least 215 labels.

## 4. The rows after clearing the common denominator

Let $J$ be those agreement labels. Every degree-below-32 interpolation
check supported in $J$ annihilates the auxiliary word, so it belongs
to $H$. Thus **the chosen checks generate every check on at least
215 labels**. This part used only the 34-set count, the 33-subset
packing and the grid. It holds independently of the physical word.

Now project $V$ modulo the span of all $A_u$, $u\in R$, allowing
vector coefficients. Every generator of $H$ annihilates the projected
word by Section 1. Consequently it is polynomial of degree at most 31
on $J$. All the messages of the large class have this same projection,
by interpolation on their selectors. Take $G$ in the class.
Uniqueness of the atomic coordinates gives
$$
 w(a)-G(a)=\sum_{u\in R} A_u c_{a,u}\quad (a\in J),
 \qquad
 F(Z)-G(Z)=\sum_{u\in R} A_u f_u(Z),\quad \deg f_u\le31 .
$$
Here $f_u$ may be vector valued. In a selected fibre $a$, the
residual is supported on its own sites. Hence
$$
 f_u(a)=c_{a,u}\quad\text{whenever }a\ne u^h.
$$
Conversely these equalities on a selector ensure that all physical
misses there lie in $R$. At $a=u^h$ a mismatch in the row for $u$
is exactly a physical miss at $u$. Multiplication by $D$ now gives
both degree bounds in the theorem since
$D A_u=(Z-u^h)D/(X-u)$.

Individual rows can still vary independently. For instance, take
three sites $u,v,w$ over different labels and the four scalar
messages $0,A_u,A_v,A_w$. Give each message 35 disjoint fibres
of agreement and change one symbol in each nonzero message's own
group. Each message still has $34h$ hits and the missed sites
can be put in a set of size three. The three atoms are independent
over $\mathbb F_p(X^{2h})$ by independence of the residue basis
and the Vandermonde argument. This small example explains why the
common denominator by itself does not prove a rank-two conclusion
for a large list.

## 5. One physical site cannot be repaired

There is a stronger necessary condition for the original collection
of $M\ge B$ messages. It involves the *actual* misses.

**Theorem.** Under the same 34-selector hypotheses there is one
physical site $u$ such that for **every** symbol $v$,
$$
 \#\{F:u^h\in T_F,\quad F(u)\ne v\}>M/5.
$$
Thus a single site has to remain exceptional for a positive fraction
of the list even after the best change to its received value.

### A code with one missing label per row

Use all the independent atoms of $R$ and complete them to a basis of
the scalar polynomials of degree below $h$. Work with the full list,
before taking any projected class. In these coordinates every row
is a vector polynomial of degree at most 31. A complementary row
agrees throughout its selector. The row at $u$ agrees everywhere
in the selector except possibly at the label $b=u^h$, called its
hole. On a selector containing $b$, the predicted physical value
at $u$ differs from the received value by the row discrepancy times
$A_u(u)=hu^{h-1}\ne0$. This holds regardless of the other holes in
the same fibre.

Multiply each row with a hole by $Z-b$, leaving the other rows
unchanged. This gives **distinct** vector polynomials of degree
at most 32 with 34 agreements each against the correspondingly
modified data. This operation is useful for counting inside one
class even though projection to a single original row is useful
for distinguishing classes.

Discard selectors containing eleven pairs of any one product or
eleven antipodal pairs. Each of the 257 matchings has size at most
128. A marked collection of eleven disjoint pairs lies in twelve
33-subsets of its 34-selector. By the disjointness of these subsets
the discarded population is at most
$$
 257\binom{128}{11}\binom{234}{11}/12<0.000769B .
$$

### A second moment inside a class

Restrict to a subfamily with selectors on $N$ remaining labels.
Project to any original row on which all these selectors agree
with the given data, filling its hole if needed. Group by the
projected polynomial as before. In a class of size $L$ with $m$
agreement labels, let $d_J$ be the number of selectors through
a 32-core $J$. Then
$$
 \sum_J d_J^2\le L\left(561+10\binom{m-34}2\right).
$$
Indeed distinct modified messages agreeing on $J$ differ by a
nonzero vector multiple of $L_J$. For fixed starting selector and
two gains, the same comparison of proportional residuals as in
Section 2 fixes a quadratic ratio bucket for the deleted pair.
There are at most ten possibilities by the
[pair classification](list-ratio-height.md#a-direct-check-for-pairs)
and the discard. Each fixes the new selector. The 561 diagonal
terms per message count $\binom{34}2$ choices of deletion.

Let $n_I$ be the number through a 31-core. Then
$3n_I=\sum_{x\notin I}d_{I\cup\{x\}}$ within these $m$ labels.
Cauchy–Schwarz and double counting give
$$
 \sum_I n_I^2\le \frac{32(m-31)}9\sum_J d_J^2
 \le 5984 L\, A_2(m),\qquad
 A_2(m)=\frac{m-31}3\left(1+\frac{10\binom{m-34}2}{561}\right).
$$
Use weights $\min(1,45/A_2(m))$ in Section 2. Each within-class
second moment is multiplied by the square of this weight, so 45
replaces 73. The cross-class charge divided by $3\cdot5984$ is
below 10.5. Applying Section 3 with singleton bins gives the
following bound $P_N B$ for the total population of classes with
$m\le144$, for $200\le N\le256$,
$$
 P_N=\frac{55.5\binom N{31}}{5984B}+
 \sum_{m=34}^{144}\min_i
 \frac{\binom Ni J_i(N,m)\binom m{33}}{34B\binom mi}
 \left(1-\frac{45}{A_2(m)}\right)_+ .
$$
Here $J_i(N,m)$ is the Section 3 bound with 256 replaced by $N$
and $a=m$. Again only positive denominators are used.
For classes with $m\le31+j\le144$, dropping the weights entirely
gives the alternative bound $(A_2(31+j)+10.5)\binom N{31}/5984$.
Let $D_N(j)$ be the minimum of this last bound divided by $B$ and
$P_N$, and set $D_N(j)=0$ for $j<3$.

### Remove defects one row at a time

Suppose the theorem fails. At each hole choose a prediction that
disagrees with at most $M/5$ messages whose selector contains the
hole. These chosen predictions are fixed throughout the argument.

On the current set of $N$ labels, find for each row the minimum
number of disagreements of its data with any degree-at-most-31
polynomial, omitting the hole if present. Choose a row with maximal
such minimum $s$ and choose a minimizing polynomial $G$. Every
row polynomial used by a message is forced to equal a minimizer
if the minimum is at most one, since at least 32 labels in the
selector then give equality with it. In particular if $s<2$ the
subfamily has size at most one.

If $s>N-145$, put aside the messages disagreeing with the chosen
hole prediction on selectors containing the hole. Project the
rest to the row, now with full agreements. No class can have
$m>N-s$, so at most $M/5+P_N B$ messages occur in all.

For $2\le s\le N-145$, remove all messages differing from $G$ on
the chosen row as polynomials. The removed count divided by $M$
is bounded by
$$
 \min\{1/5+D_N(s+1),\ X_N(s)+D_N(s)\}, \tag{4}
$$
where
$$
 X_N(s)=
 \frac{2\binom s2\binom{N-s-1}{29}}{435B}
 +\frac{\binom s3\binom{N-4}{29}}{30B}.
$$
For the first bound put aside the hole disagreements and fill the
hole. The other removed polynomials agree with $G$ at at most 31
labels, with at most $s$ additional agreements at defects and one
possible hole. For the second bound consider selectors avoiding
the hole on the punctured grid. There are at most $31+s$ agreement
labels there, and all the preceding bounds remain valid with
$N$ as an upper bound on the length. If the row has no hole this
already accounts for all removed selectors.

A removed selector containing the hole needs at least two defect
labels. With exactly two, say $x,y$, its 31 remaining good labels
$I$ give a difference from $G$ equal to a nonzero vector multiple
of $L_I$. The ratio $L_I(x)/L_I(y)$ is prescribed. At least
$\binom{31}2-2\cdot15=435$ deleted pairs from $I$ avoid both the
product $xy$ and the antipodal matching. For each remaining
29-subset there are at most two completions by quadratic transfer.
This yields the first term of $X_N$. If there are three or more
defects, mark three along with the hole. Each selector gives
30 distinct 33-subsets containing the four marks. Counting them
gives the second term.

The surviving selectors cannot use any of the $s$ defects. Restrict
the data to the other $N-s$ labels. The maximum minimum defect
count cannot increase upon restriction. To replay the proof, let
$F(N,r)$ bound the surviving fraction of the **original** $M$
when the maximum count is at most $r$. Always cap by
$\binom N{33}/(34B)$ and use just that cap for $N<200$. Otherwise
take the maximum of

* $1/B$,
* $1/5+P_N$ if $r>N-145$,
* (4) plus $F(N-s,s)$ for $2\le s\le\min(r,N-145)$,

before applying the cap. This is induction on the number of labels.
The replay gives $F(256,256)<0.989780$. Including all discarded
selectors still gives less than $0.991M$, a contradiction.

The result forces one common exceptional site. It does not say that
the other rows are constant, or that the original word agrees with
a low-degree rational function there.

## Checks

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListCommonMisses.lean)
treats the common support argument for a general linear map with
a sparse uniqueness radius, and the final weighted inequalities.
The [arithmetic replay](../../../scripts/probes/probe_list_common_misses.py)
checks the bins, weights, numerical cutoffs and the recursion in Section 5. The use of
Vandermonde independence, projection and the ratio count is a
written argument.

~~~sh
python3 scripts/probes/probe_list_common_misses.py
~~~
