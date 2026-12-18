# Square-Root Error in the Algebraic and Non-Abelian Arithmetic Regularity Lemmas across All Characteristics

**Proof draft for independent review · 18 December 2026**  
This manuscript was developed with AI assistance. It is a proposed proof. No external peer review, priority claim or conjectural local estimate is assumed.

## Abstract

We give an argument for a dichotomy on definable bipartite graphs over finite fields. The centered adjacency matrix either has a rectangle of constant normalized discrepancy or has operator norm at most a constant times the geometric mean of the side sizes divided by the square root of the field size. Thus any bounded-complexity partition with vanishing normalized cut error suffices. Applied to existing algebraic and arithmetic partitions, the argument gives square-root cut and Fourier bounds and inverse-field-size excess in the four-cycle count on group cosets. For phases of arbitrary order we obtain a global operator bound after subtracting a bounded-rank matrix. The proof alternates two compactly supported integral transforms, with a shift determined at each step by the dimension of the variable being integrated out.

## 1. Statements

Write $k_0=\mathbb F_q$, $k=\overline{k_0}$. A bound $M$ fixes a finite list of first-order ring formulas up to renaming variables, the numbers of coordinates, and the number of operations used in building a kernel. Field parameters can vary freely. A function is specified by a definable graph whose rational fibers over the stated domain are singletons. All implicit constants below depend on these bounds. We use counting measure, unnormalized Euclidean norms, the all-ones matrix $J$, and

$$
\mathrm{cut}(B)=\max _ {A\subseteq V,\ C\subseteq W}
\left|\sum _ {x\in A,y\in C}B _ {xy}\right|.
$$

The sets in the maximum are arbitrary. Write $v=|V|,w=|W|$ for nonempty definable sides.

**Theorem 1 (dichotomy).** For every definable $E\subseteq V\times W$ put $\rho=|E|/(vw)$ and $B=1_E-\rho J$. There are constants $C,c>0$ such that at least one of the following holds over every finite field.

$$
\Vert B\Vert _ {\rm op}\le C\sqrt{vw/q}
\qquad\text{or}\qquad
\mathrm{cut}(B)\ge c\thinspace vw .
\tag{1}
$$

For sufficiently large $q$ the alternatives are disjoint. In particular any uniform $o(vw)$ cut bound implies the first alternative along the family for large $q$.

**Theorem 2 (mixed phases).** Let $E$ be as above and let $h,f_1,\ldots,f_j$ be definable functions on $V\times W$ with values in $k_0$. For an additive character $\psi$ and multiplicative characters $\chi_i$, extend every multiplicative character by zero at zero, including the trivial character. For

$$
K _ {xy}=1_E(x,y)\psi(h(x,y))\prod _ {i=1}^j\chi_i(f_i(x,y)),
$$

there is a complex matrix $D$ satisfying

$$
\mathrm{rank}D\le C,\qquad
\max _ {x,y}|D _ {xy}|\le C,\qquad
\Vert K-D\Vert _ {\rm op}\le C\sqrt{vw/q}.
\tag{2}
$$

The constant is uniform in character orders and characteristic. Bounded sums with bounded coefficients are allowed by addition. The matrix in (2) need not be constant on the rectangles of a bounded partition.

[Terence Tao, Lemma 5, (10) and Example 7](https://arxiv.org/pdf/1211.2894#page=8) gives a $q^{-1/4}$ discrepancy estimate in large characteristic and asks about $q^{-1/2}$ after Example 7. [Pillay and Starchenko, Corollary 1.3](https://arxiv.org/pdf/1310.7538#page=2) give the coarse estimate in arbitrary characteristic. Section 8 below applies (1) on their original blocks and on the normal subgroup cosets of [Pillay and Stonestrom, Theorem 1.1](https://arxiv.org/pdf/2412.11206#page=1). Theorem 2 treats one possible extension suggested by Tao's Remark 8.

## 2. Inputs and conventions

We spell out the external results used below. We work with constructible $\overline{\mathbb Q} _ \ell$-complexes and identify the coefficients with complex numbers via a fixed embedding. Take $\ell=2$ in odd characteristic and $\ell=3$ in characteristic two. We use geometric Frobenius. A lisse sheaf has **finite monodromy** here if its arithmetic representation has finite image. Its eigenvalues at rational points are roots of unity. Its dual has complex conjugate trace. We use the alternating trace for a complex. The shift $[d]$ multiplies the trace by $(-1)^d$ and the constant twist $(d/2)$ multiplies it by $q^{-d/2}$. Choose a square root matching the positive real one. This is an unramified constant twist, geometrically trivial.

1. The finite-field counting theorem of Chatzidakis, van den Dries and Macintyre, as recorded in [Pillay–Starchenko, p. 2](https://arxiv.org/pdf/1310.7538#page=2), gives $|S|=\mu q^a+O(q^{a-1/2})$ for a nonempty definable set, with $(a,\mu)$ in a fixed finite set, $a$ a nonnegative integer and $\mu$ positive rational. We also use the uniform Lang–Weil estimate for geometrically integral sets of bounded dimension and degree, and the degree bound $O(q^j)$ for rational points of bounded-degree sets of dimension at most $j$.
2. We use the bounded-witness reduction in [Kowalski, Theorem 8 and its proof, (10)–(14)](https://arxiv.org/pdf/math/0504316#page=8). Section 3 explains its pointwise use. The threshold is on $q$, even when the characteristic stays fixed.
3. We use the Grothendieck trace formula, base change for compact support, Poincaré duality on smooth varieties, vanishing of compactly supported cohomology above twice the dimension, and [Deligne, Weil II, Theorem 3.3.1](https://www.numdam.org/item/PMIHES_1980__52__137_0/). In particular a sheaf of weights at most $i$ has compactly supported cohomology in degree $j$ of weights at most $i+j$.
4. Our quantitative input is [Sawin, with Forey, Fresán and Kowalski, Quantitative sheaf theory](https://arxiv.org/pdf/2101.00635), abbreviated QST. Fix locally closed embeddings in projective spaces. Denote the geometric complexity of a complex by $c(A)$, suppressing the embedding. It uses sums of Betti numbers of generic linear sections of extension by zero. Shifts and constant twists leave it unchanged. We use the following consequences.
   * [Theorem 6.8, (4), (5), (8), (9)](https://arxiv.org/pdf/2101.00635#page=30) bounds duality, tensor product, pullback and compact pushforward. [Proposition 6.19](https://arxiv.org/pdf/2101.00635#page=38) bounds the geometric constants of spaces and maps in fixed finite-type families. Thus each composition with a fixed bounded kernel, one pullback and one compact pushforward costs at most $C c(A)$, with $C$ independent of $A$ and its amplitude. By taking the map to a point, or pulling back to any geometric point in the universal family of points, the total compact Betti number or total stalk dimension is at most $C c(A)$.
   * [Theorem 6.23](https://arxiv.org/pdf/2101.00635#page=39) bounds the degree of the complement of the maximal smooth open of lissity of all cohomology sheaves on an irreducible variety. We apply it on smooth bases. [Theorem 6.15](https://arxiv.org/pdf/2101.00635#page=33) bounds perverse constituents. For a direct summand the bound also follows immediately by taking Betti numbers on each linear section.
   * [Proposition 7.5](https://arxiv.org/pdf/2101.00635#page=54) gives uniform complexity for the nontrivial Kummer and Artin–Schreier inputs on the line. Trivial characters use constant sheaves on their specified domains. These inputs have rank one and finite monodromy.
   
Bounded algebraic data below mean a bounded number of equations, inequations and maps of bounded degrees in bounded ambient dimensions. Such presentations sit in finitely many families over $\mathbb Z[1/\ell]$ by using coefficients as parameters. Thus the constants above are uniform even when the algebraic data have to be chosen anew for each parameter.

## 3. From formulas to trace matrices

**Lemma 3.** Let $|V|\asymp q^a$ and $|W|\asymp q^b$ with $a,b>0$. Up to $O(q^{a-1})$ exceptional rows and $O(q^{b-1})$ exceptional columns, the sides lie in bounded disjoint unions of smooth geometrically integral affine pieces $X,Y$ of dimensions $a,b$ and bounded algebraic data. On any pair of pieces, extend the matrix by zero off the original rational sets. On a dense principal open $U\subseteq X\times Y$ of bounded data the extension is a bounded linear combination of traces of geometrically simple lisse sheaves of bounded complexity and finite monodromy. For indicator matrices the arithmetic group orders are bounded and the coefficients may be taken from a fixed finite set.

*Proof.* We give details of the uniformity, including the small-characteristic case.

**Witness spaces.** For sufficiently large $q$ the reduction in Section 2 gives disjoint alternatives, using auxiliary parameters chosen in $k_0$. For each alternative and each value $z$ of the free variables, an algebraic system has $n_z$ rational witnesses, $0\le n_z\le e$. Membership in this alternative is equivalent to $n_z>0$. Here we use the bound for fixed free variables in the proof of Kowalski's Theorem 8, immediately before (14). The identity

$$
1 _ {n_z>0}=\sum _ {i=1}^e(-1)^{i+1}(n_z) _ i/i!
$$

counts ordered tuples of distinct witnesses, with $(n) _ i=n(n-1)\cdots(n-i+1)$. These tuples define bounded locally closed spaces. Every rational point of each such space maps into the set being counted. The number over a given free tuple is at most $e^i$. In particular each witness space over a set $S$ has $O(|S|)$ rational points before any cancellation. Inequations and finite unions of charts can be handled by a disjoint refinement. The same identity holds after multiplying each side by any function of the free tuple.

**Geometric pieces.** For any one such space take reduced geometric components, remove their pairwise intersections, and recurse on the union of the intersections. Components exchanged by Frobenius have no rational points outside the intersections. The other pieces descend to $k_0$. The recursion decreases dimension, so this partitions the rational points into boundedly many geometrically integral locally closed pieces defined over $k_0$. Degrees are bounded by the degree inequalities for components and intersections. We recall why these degree bounds give presentations of bounded size.

For an irreducible projective set of dimension $j$ and degree $D$ in a fixed projective space, hypersurfaces of degree at most $D$ cut it out set-theoretically. Indeed, for an exterior point take a general linear subspace of codimension $j+1$ through it disjoint from the set. Project to $\mathbb P^{j+1}$ from a hyperplane of this subspace avoiding the point. The image is a hypersurface of degree at most $D$ avoiding the projected point. Pull back its equation. The hypersurface case needs no projection. Products handle unions. The vector spaces of equations have bounded dimension and descend for invariant sets. Intersect with affine charts and keep track of removed closed sets. Image closures under coordinate projections have bounded degree by generic linear sections, or by taking the graph first. A dense smooth open can also be chosen with bounded data. Over the perfect base field, at a geometric generic smooth point choose linear projections to $j$ coordinates giving independent differentials. For each remaining coordinate the equation of the corresponding projection to $j+1$ coordinates has nonzero derivative in that coordinate by separability. These equations have degree at most $D$ and their differentials have full conormal rank there. Thus the low-degree equations just described admit a nonvanishing Jacobian minor of the required size. One may take the minor on equations over $k_0$, since their span base changes. Shrinking to principal opens uses an equation vanishing on the omitted closed set but nonzero on the component. These arguments bound the presentations also for singular or reducible initial witnesses.

If $|S|\asymp q^a$, uniform Lang–Weil excludes pieces of dimension greater than $a$ for large $q$. Project to the free coordinates and take closures. Keep the distinct top-dimensional components of dimension $a$, remove their intersections and shrink them to disjoint smooth affine opens. Everything discarded has $O(q^{a-1})$ rational points. Apply this construction separately to $V$ and $W$. The retained opens need only cover the rational sets up to the specified errors.

**Weighted graphs on the product.** On $X\times Y$, use the witnesses for the joint graph of the functions on $E$, deleting points where a multiplicative coordinate vanishes. For indicators use the relation itself. Restrict the graph to the given pieces. It has at most $O(q^{a+b})$ rational points because outputs are unique there. Every witness piece has dimension at most $a+b$. Nondominant images lie in proper closed sets of bounded degree. On each dominant piece $Z$ the projection $\pi:Z\to X\times Y$ is generically finite, with degree bounded by the degree of its graph. On $Z$ take the tensor product $F$ of the pullbacks of the phase sheaves along the output coordinates. For indicators take the constant sheaf. This has bounded complexity by Section 2. The trace of $R\pi _ ! F$ at a rational point is the sum of phase weights over the rational fiber, by compact-support base change and the trace formula.

The geometric generic fiber is a finite scheme. Its compact cohomology with these coefficients is concentrated in degree zero and has bounded dimension. Nilpotents do not change its étale site. A purely inseparable multiplicity does not multiply a trace, by [topological invariance, Stacks Project §59.45](https://stacks.math.columbia.edu/tag/04DY). The generic representation has finite image because it permutes finitely many geometric stalks with finite-image transport on stabilizers. For constant input it is a permutation representation of bounded degree. This argument never assumes generic separability of $\pi$.

By QST 6.8, 6.19 and 6.23 the complex has bounded complexity and is lisse on a dense open with bounded-degree complement. The maximal open is Frobenius invariant. On it only degree zero remains and the arithmetic image is the one at the generic point, by [surjectivity for a normal integral scheme, Stacks Project Lemma 58.11.4](https://stacks.math.columbia.edu/tag/0BSM). Take a common dense principal open $U$ after excluding the nondominant images. Its complement has $O(q^{a+b-1})$ rational points. We use the original bounded matrix there and pay for the discrepancy in Frobenius norm. No bound for individual witness counts at geometric exceptional fibers is needed.

**Constituents and arithmetic descent.** Decompose the finite-image representation geometrically into isotypic blocks. Frobenius permutes these blocks. A nontrivial orbit contributes zero to the trace of every degree-one Frobenius. On a stable block choose a simple geometric constituent $F_0$. It extends to an arithmetic representation of finite image. Indeed $U$ has a rational point by Lang–Weil for large $q$. Choose the corresponding Frobenius lift. Its automorphism on the finite geometric image has finite order $d$. An intertwiner implementing this automorphism has $d$-th power scalar by Schur's lemma. Rescale it to have $d$-th power one. This defines a continuous representation using the splitting at the point. The multiplicity space now has finite cyclic action and splits into characters. Absorb these into the arithmetic lifts. For permutation input all the image orders here can be bounded in terms of the permutation degree, since the geometric image, automorphism order and order of the original Frobenius are bounded. Complexity of each geometric summand is bounded by direct summand monotonicity, also consistent with QST 6.15 after the smooth dimension shift. This proves the lemma. $\square$

## 4. A criterion on the geometric generic fiber

Let $X,Y,U$ be as in Lemma 3. A geometrically simple finite-monodromy lisse sheaf $F$ on $U$ is **separable** in this proof if, geometrically on a dense open, it is an external product of lisse sheaves from dense opens of $X$ and $Y$. This use of the word concerns tensor factorization. The factors are simple with finite geometric image. Indeed an invariant subspace of a factor would give one of the product, and general slices give direct sums of copies of the factors. Restriction to a dense open of a normal integral variety preserves irreducibility by fundamental group surjectivity.

**Lemma 4.** Suppose $F$ is not separable. For any lisse sheaf $L$ on any dense open $Y'$ of $Y_k$, let $Z$ be the geometric generic fiber over $X_k$ of $U_k\cap(X_k\times Y')$. Then

$$
H_c^{2b}(Z,F\otimes L)=0 .
\tag{3}
$$

The same holds with the roles of the variables reversed, and for $F^\vee$. There is no restriction on the monodromy of $L$.

*Proof.* Work over $k$. Let $U'$ be the intersection just used, $\eta=\mathrm{Spec} k(X)$, $G=\pi_1(U' _ \eta)$ and $N$ the image in $G$ of $\pi_1(Z)$. Choose compatible base points. The ordinary generic fiber is geometrically integral. By the [fundamental group sequence over a field, Stacks Project §58.14](https://stacks.math.columbia.edu/tag/0BTU),

$$
N\triangleleft G,\qquad G/N=\mathrm{Gal}(k(X)^{\rm sep}/k(X)).
$$

The map $G\to\pi_1(U')$ is onto because the function field point factors through the generic fiber and surjects onto the fundamental group of the normal total space. The image of $N$ in $\pi_1(Y')$ is all of it. Indeed a connected finite étale cover of $Y'$ stays connected after an algebraically closed field extension and restriction to the dense open in question. Such a cover is normal and integral. Only surjectivity is used.

If (3) fails, duality on the smooth $b$-fold $Z$ gives a nonzero $N$-map $F\to L^\vee$, ignoring a geometric constant twist. The image is semisimple because $F| _ N$ has finite image. Take a simple summand $V_0$ of this image. Surjectivity onto $\pi_1(Y')$ makes it a finite-image subrepresentation coming from $Y'$. In particular it already carries an action of $G$, and semisimplicity gives $\mathrm{Hom} _ N(V_0,F)\ne0$. The evaluation map

$$
V_0\otimes\mathrm{Hom} _ N(V_0,F)\longrightarrow F
$$

is injective by the isotypic decomposition over $N$. It is $G$-equivariant because $N$ is normal. Its image is all of $F$ by irreducibility over $G$. The second factor is a finite-image representation trivial on $N$, so it spreads out to a finite-monodromy sheaf on a dense open of $X_k$, by spreading out the finite separable cover of the function field. After shrinking, the isomorphism on the ordinary generic fiber descends to this open of the total space by the same surjectivity. That gives the excluded external product. Duality and exchange of variables preserve separability. $\square$

## 5. The norm of a nonseparable trace matrix

**Proposition 5.** Extend $F$ by zero from $U$ to $X\times Y$, denoting the ordinary extension by $F^0$. Let $P$ be its trace matrix on $X(k_0)\times Y(k_0)$. If $F$ in Lemma 4 is not separable, then

$$
\Vert P\Vert _ {\rm op}\ll q^{(a+b-1)/2}.
\tag{4}
$$

*Proof.* On a smooth geometrically integral space $S$ of dimension $d$ use the following class of mixed complexes $A$.
* $\mathcal H^i A=0$ for $i>1$ in the ordinary cohomological convention.
* The closure of the support of $\mathcal H^1 A$ has dimension at most $d-1$.
* Each $\mathcal H^i A$ has weights at most $i$.

There is no uniform lower bound on the cohomological degrees required of the class. The transform from $Y$ to $X$ is

$$
\mathcal T_Y A =
R\mathrm{pr} _ {X!}(F^0\otimes\mathrm{pr} _ Y^{\ast} A)
[2b-1]\big((2b-1)/2\big).
$$

It preserves the three conditions with the dimension changed from $b$ to $a$. To see this, before the shift consider the compact-support spectral sequence on each geometric fiber. The $i=1$ sheaf contributes only through total degree $1+2(b-1)=2b-1$. Negative $i$ contribute at most $2b-1$. For $i=0$ the only potentially higher term is degree $2b$. Over the geometric generic point it vanishes by Lemma 4 applied to the lisse part of $\mathcal H^0 A$. The omitted set has fiber dimension at most $b-1$, so the open-closed sequence justifies this reduction. Constructibility now makes the degree $2b$ sheaf vanish on a dense open of $X$. This proves the first two properties after the shift. In bidegree $(j,i)$, the weight is at most $j+i$ by Weil II, since $F^0$ has weights at most zero. Shift and twist decrease the degree and the weight bound by the same amount. This proves the third property.

For the reverse transform use $(F^\vee)^0$ before exchanging coordinates and use the shift $2a-1$ and twist $(2a-1)/2$. Extension by zero is applied to the lisse dual on $U$. It gives the complex conjugate trace also on the complement. Lemma 4 applies in this direction as well.

QST gives a uniform $C_0\ge1$ such that either transform multiplies complexity by at most $C_0$. This follows by applying pullback, tensor with a fixed bounded-complexity extension by zero, and compact pushforward directly to the entire complex. The truncations above were used only to prove vanishing. Iterating estimates on individual cohomology sheaves instead would require additional control of the amplitude. For any output $A'$ in our class the trace at every rational point is bounded in absolute value by $C_1 q^{1/2}c(A')$, since every stalk weight is at most one and the total stalk dimension has the stated linear bound.

On trace functions the two maps are respectively $-q^{-b+1/2}P$ and $-q^{-a+1/2}P^{\ast}$. Start with an ordinary skyscraper sheaf at any rational point of $Y$, of uniformly bounded complexity, pure of weight zero. After $2s$ transforms every entry of

$$
(q^{-a-b+1}P^{\ast}P)^s
$$

is bounded by $C_2 q^{1/2}C_0^{2s}$. Its operator norm is at most this bound times $|Y(k_0)|$. Since $P^{\ast}P$ is positive semidefinite,

$$
q^{-(a+b-1)/2}\Vert P\Vert _ {\rm op}
\le C_0 (C_2 q^{1/2}|Y(k_0)|)^{1/(2s)}.
$$

Keep the field and the kernel fixed and let $s\to\infty$. The constants $C_0,C_2$ were independent of $s$ and of the field. This proves (4). $\square$

## 6. Separable terms and rank-one completion

**Lemma 6.** For a separable $F$ as in Lemma 3, its trace on $U(k_0)$ extends to a rank-at-most-one matrix on $X(k_0)\times Y(k_0)$ with uniformly bounded entries, after shrinking $U$ to a bounded principal open if necessary.

*Proof.* Write $U=\lbrace h(x,y)\ne0\rbrace$ on the affine product. Work geometrically first and let $A,B$ denote the simple factors, initially on some dense opens. For general $y$ in the domain of $B$, the horizontal slice of $F$ on $U_y$ agrees generically with copies of $A$. On the intersection with the domain of $A$, the isomorphism extends by normality. A copy of $A$ therefore extends across $U_y$, since the fundamental group of the dense intersection surjects onto that of $U_y$ and its summand is invariant.

The functions $h(\cdot,y)$ span a bounded-dimensional space. Even restricting $y$ to the good dense open spans the same space, since a linear functional vanishing there vanishes identically. Choose a basis from these slices. Their opens cover precisely

$$
X^\circ=\lbrace x:h(x,\cdot)\text{ is not identically zero on }Y\rbrace .
$$

The extensions glue uniquely using their identifications on the original common dense open, by the same surjectivity on intersections. The open $X^\circ$ is defined over $k_0$ with bounded data, as is seen by expanding $h$ in a basis of its bounded-degree coefficient functions on $Y$. Repeat for $Y^\circ$. Now $U\subset X^\circ\times Y^\circ$ and the isomorphism with $A\boxtimes B$ extends over $U$. No uncontrolled locus of ramification of a chosen factor has been removed.

Frobenius fixes the geometric isomorphism class of $F$. Compare the external product with its Frobenius pullback on general slices to deduce that it fixes each factor's class. Each of the two opens has a rational point for sufficiently large $q$. As in Lemma 3, use a finite-order intertwiner to choose arithmetic lifts of both factors. On $U$ their external product and $F$ differ by an unramified constant character of finite order by geometric Schur's lemma. Thus on rational points the trace is a scalar of modulus one times a function of $x$ times a function of $y$. Use this expression on $X^\circ\times Y^\circ$ and zero elsewhere. The absolute value is bounded by the product of the two ranks. $\square$

The number of positions in the complement of $U$ is $O(q^{a+b-1})$. Changing bounded entries there costs $O(q^{(a+b-1)/2})$ in Frobenius norm and hence at most as much in operator norm.

## 7. Proofs of the two theorems

**Theorem 2.** If one side has counting dimension zero its cardinality is bounded. Take $D=K$. Otherwise apply Lemma 3. On each pair of pieces use Proposition 5 for the nonseparable terms and Lemma 6 for the separable ones. Complete each separable term by a rank-one matrix and sum the completions. The error at the exceptional positions is bounded as at the end of Section 6. Restrict to the original sets, a contraction on both sides, and extend the resulting blocks by zero. Summing boundedly many such matrices preserves the required estimates. The exceptional rows and columns contain only $O(q^{a+b-1})$ entries. This proves (2) since $vw\asymp q^{a+b}$. All fields below the fixed size thresholds can be handled with $D=0$ by increasing $C$. $\square$

**Theorem 1.** The extra issue is whether any rank-one completion is needed. The counting theorem gives $\rho=\rho_0+O(q^{-1/2})$ with $\rho_0$ in a fixed finite set of rational numbers. Use zero for a lower-dimensional or empty edge set. Replacing $\rho$ by $\rho_0$ has operator cost $O(\sqrt{vw/q})$. Assume first that $a,b>0$. On each whole pair of pieces take

$$
H=1_E-\rho_0 1 _ {V\times W},
$$

with both indicators restricted to the block being considered and extended by zero. Apply Lemma 3 to both on the same open. We have $H=D+R$ with $\Vert R\Vert _ {\rm op}\ll q^{(a+b-1)/2}$ and bounded rank for $D$. Group the separable terms by geometric isomorphism class on this common open. Arithmetic lifts in the same class differ by a constant character. Its order is bounded here, by comparing the action of a rational Frobenius on the two bounded finite representations. Choose a single completion per geometric class. We obtain

$$
D| _ {U(k_0)}=\sum_j c_j\thinspace t _ {F_j}
$$

with geometrically pairwise nonisomorphic $F_j$ and $c_j$ in a fixed finite set. This last finiteness uses the indicator hypothesis.

For $d=a+b$, the trace formula gives

$$
\sum _ {u\in U(k_0)}t _ {F_j}(u)\overline{t _ {F_l}(u)}
=q^d\thinspace 1 _ {j=l}+O(q^{d-1/2}).
\tag{5}
$$

Indeed the top compact cohomology is the space of geometric coinvariants of $F_j\otimes F_l^\vee$ twisted by $(-d)$. Semisimplicity and Schur's lemma leave only the identity if $j=l$, fixed before the twist. Lower degrees are bounded by Weil II and the uniform total Betti bound. Duality costs bounded complexity since on the smooth open the lisse dual is the Verdier dual up to shift and twist.

If all coefficients are zero then $D=0$ with the chosen completions. Otherwise (5) and finiteness of the coefficient set give $\Vert D\Vert _ F\gg q^{d/2}$. Since its rank is bounded, $\Vert H\Vert _ {\rm op}\gg q^{d/2}$ for large $q$. Write $\sigma$ for this largest singular value and $u,z$ for corresponding unit left and right vectors. The entries of $H$ are bounded, so the two singular vector equations give $\Vert u\Vert _ \infty\ll q^{-a/2}$ and $\Vert z\Vert _ \infty\ll q^{-b/2}$. Splitting real and imaginary parts into positive and negative parts and integrating their level sets gives

$$
\sigma=|u^{\ast}Hz|\le16\Vert u\Vert _ \infty\Vert z\Vert _ \infty\mathrm{cut}(H).
$$

Thus $\mathrm{cut}(H)\gg q^d$. A rectangle in the extended matrix is evaluated by intersecting its sides with the original sets. Restoring $\rho$ costs $O(q^{d-1/2})$ in rectangle sums. This gives the second alternative of (1) already from one such pair of pieces. If no pair has a nonzero coefficient, summation and the exceptional-set estimate give the first.

If $a=0$ then $v$ is bounded. In each row the neighbor set and its complement have size either $\gg w$ or $O(w/q)$, by counting with the row as a parameter. A row with both parts large gives the second alternative by testing the row against one of the two parts. Two different majority values also give that alternative, since one is at distance at least $1/2$ from $\rho$. In the remaining case the matrix differs from a constant in $O(vw/q)$ positions. Subtraction of the mean minimizes Frobenius distance to constants, giving the first alternative. This includes bounded $w$, and transposition covers $b=0$. Increasing $C$ handles small $q$. $\square$

## 8. Regularity consequences

### 8.1. Definable bipartite graphs

Take the partitions in [Pillay–Starchenko, Corollary 1.3](https://arxiv.org/pdf/1310.7538#page=2). Their parts have bounded complexity, cardinalities at least a constant fraction of their respective sides, and normalized cut error $O_M(q^{-1/4})$. The same reasoning applies to the partitions in Tao's original large-characteristic result. Each block excludes the second alternative in (1) for large $q$. On every block of sizes $v_i,w_j$ and actual density $\rho _ {ij}$ we get

$$
\Vert 1_E-\rho _ {ij}J\Vert _ {\rm op}\ll_M\sqrt{v_i w_j/q},
\qquad
\left||E\cap(A\times B)|-\rho _ {ij}|A||B|\right|
\ll_M\sqrt{v_iw_j |A||B|/q}.
\tag{6}
$$

Here $A,B$ are arbitrary subsets of the two parts. The original partitions suffice. In particular the right side is at most a constant times $v_iw_j/\sqrt q$.

### 8.2. Non-abelian arithmetic regularity

Let $G$ be a definable group, including its group operations in the complexity bound, and $D_0\subset G$ definable. Take the definable normal subgroup $H$ of bounded index and complexity from [Pillay–Stonestrom, Theorem 1.1 and Fact 2.3, version 2](https://arxiv.org/pdf/2412.11206#page=3). Their $O_M(q^{-1/2})$ four-cycle error for every pair of cosets gives normalized cut error $O_M(q^{-1/8})$. In the following argument only a vanishing error is needed. Put $h=|H|$. For cosets $V,W$ write $M _ {xy}=1 _ {D_0}(xy^{-1})$, $\rho$ for its density, and $B=M-\rho J$. The coset representatives are just two more parameters. Theorem 1 gives

$$
\Vert B\Vert _ {\rm op}\ll_M h/\sqrt q .
\tag{7}
$$

Normality gives $xW^{-1}=VW^{-1}$ for every $x\in V$, and $Vy^{-1}=VW^{-1}$ for $y\in W$. Both degrees equal $\rho h$. Constants and their orthogonal complements therefore split. For ordered homomorphisms of the four-cycle, with repeated vertices allowed,

$$
0\le\frac{\mathrm{tr}((MM^{\ast})^2)}{h^4}-\rho^4
=\frac{\sum_j\sigma_j(B)^4}{h^4}
\le \frac{\Vert B\Vert _ {\rm op}^2\Vert B\Vert _ F^2}{h^4}
\ll_M\frac{\rho(1-\rho)}q.
\tag{8}
$$

For $g\in G$ take $V=H,\ W=gH$. Under $x=a,y=gb$, the matrix becomes $1_S(ab^{-1})$ for $S=H\cap D_0g$. For a unitary irreducible representation $\pi$ define

$$
\widehat{1_S}(\pi)=h^{-1}\sum _ {s\in S}\pi(s^{-1}).
$$

Decomposing the regular representation, or using the argument of Lemma 2.4 in the cited paper, yields

$$
\max _ {\pi\ne{\bf 1}}\Vert \widehat{1_S}(\pi)\Vert _ {\rm op}
=h^{-1}\Vert B\Vert _ {\rm op}\ll_M q^{-1/2}.
\tag{9}
$$

Taking inverses amounts to the adjoint in this norm. For the trivial group set the maximum to zero. There is no representation-dimension factor.

Whenever the preliminary result permits $H=G$, so do (7)–(9). See also [Pillay–Stonestrom, §6, in particular Proposition 6.5](https://arxiv.org/pdf/2412.11206#page=16) for its hypotheses on the group and characteristic. In large characteristic the additive and three-dimensional Heisenberg groups need only the observation that a proper subgroup of a finite $p$-group has index at least $p$. In characteristic two take $D_0=\lbrace z^2-z:z\in\mathbb F_q\rbrace$ in the additive group. This trace-zero hyperplane has normalized coefficient $1/2$ at the nontrivial trace sign. One cannot always take $H=G$ in fixed characteristic.

For sharpness take $G$ additive of odd prime order $q$, $D_0$ the nonzero squares. The normalized nonconstant Fourier coefficients have magnitudes between $(\sqrt q-1)/(2q)$ and $(\sqrt q+1)/(2q)$ by the quadratic Gauss sum. Their fourth powers sum to order $1/q$. Bounded index forces $H=G$ for these primes. Both exponents in (8) and (9) are therefore sharp in the uniform statements.

## 9. Limits and review questions

**High-order phases.** For $K _ {xy}=\exp(2\pi i x/p)$ over prime fields, (2) is exact with rank one. A bounded number of constant rectangles in a row and column partition cannot give vanishing relative cut error on every block. A row part of size at least $p/C$ contains points at phases away from any one fitting constant by at least $c/C$ on half its rows, for sufficiently small absolute $c$. This follows from uniform spacing around the circle. One of four sectors of the residuals captures at least one eighth of the rows. Testing these rows and the entire column part gives a positive normalized discrepancy. A multiplicative character of order $p-1$ gives the same obstruction.

**Arbitrary submatrices in higher dimension.** On two copies of $\mathbb F_p^2$ take the quadratic character $\eta(x_1-y_1)$. For any fixed $r$ choose $r+1<p$ distinct first row coordinates. The corresponding rows of the one-dimensional difference matrix are independent because their Gram matrix is the restriction of $pI-J$. Choose $r+1$ first column coordinates giving an invertible matrix $B$. Since the size is fixed and entries lie in $\lbrace 0,\pm1\rbrace$, its least singular value is bounded below in terms of $r$. Retaining all second coordinates produces $B\otimes J_p$ on a square block of side $(r+1)p$. Its $(r+1)$-st singular value is at least $c_r p$, even though the square root of the block side is only $\sqrt{(r+1)p}$. No rank $r$ correction can reduce the norm below that singular value. Thus an arbitrary-submatrix estimate at the intrinsic square-root scale in higher dimensions would be false.

**Scope of the proof.** All formulas are in the ordinary language of rings. No named automorphism or growing family of formulas is covered. The argument is global and gives no square-root law on arbitrary small subsets of a prime field. The steps most in need of an independent check are the uniform lissity reduction in Lemma 3, the use of the ordinary generic fiber in Lemma 4, the complexity bound under arbitrarily many alternating transforms in Proposition 5, and the descent of the slice factors in Lemma 6. Verification of those steps is separate from a literature search for prior results.
