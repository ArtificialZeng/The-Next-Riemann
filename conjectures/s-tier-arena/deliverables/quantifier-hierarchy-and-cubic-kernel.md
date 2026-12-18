# Existential Quantifiers Strictly Enlarge Polynomial Character Kernels over Prime Fields

**Research draft for independent scrutiny · 18 December 2026**

How far can one go by combining multiplicative characters of polynomials, with arbitrary functions of each coordinate as weights? A single cubic equation gives a test. Its unique-root kernel has vanishing relative correlation with the entire class of fixed-length sums, including sums whose individual terms have arbitrarily large norms. A second estimate gives a square-root lower bound on length when the weights have bounded average cost. All results below concern approximation over prime fields. They require no conjectural cancellation on submatrices.

## 1. The example and the scope of the separation

Let $p>3$ be prime. Extend all multiplicative characters by zero at zero, including the trivial character. Write $\eta$ for the quadratic character and $\Delta=-4x^3-27y^2$. Define

```math
K(x,y)=\begin{cases}
 \eta(w) & \text{if }\Delta\ne 0\text{ and }w^3+xw+y=0\text{ has exactly one root in }\mathbb F_p,\\
 0 & \text{otherwise.}
\end{cases}
```

This is the quadratic character of a total function with a fixed existential graph in the ring language with parameters. Here are explicit certificates for that assertion. For nonzero discriminant, Frobenius acts on the three roots with sign $\eta(\Delta)$ by the Vandermonde formula. A transposition fixes exactly one root. Supply a single field parameter $u$ restricted to nonsquares. The graph for output $z$ is the disjunction

$$
(\Delta=ut^2,\ t\ne0,\ z^3+xz+y=0)\quad\text{or}\quad(\Delta=t^2,\ z=0)
$$

with existential $t$. Inequality can be expressed by an inverse witness. The kernel itself is independent of the choice of $u$. Equivalently one can use a parameter-free first-order graph with unrestricted quantification.

Given a root $w$, the remaining quadratic has discriminant $-4x-3w^2$ and

$$
\Delta(x,-w^3-xw)=-(x+3w^2)^2(4x+3w^2).
$$

For each nonzero $w$ there are exactly $(p-1)/2$ choices of $x$ making the quadratic nonsplit. The value $x=-3w^2$ is excluded automatically. Each nonzero entry is counted once, so

$$
E:=\Vert K\Vert _ F^2=(p-1)^2/2.
$$

A term of degree budget $d$ is $a(x)b(y)H(x,y)$, where $a,b$ are **arbitrary complex functions** and $H$ is a product of characters of polynomials with sum of degrees at most $d$. Characters may vary and have unbounded order. Constants can be absorbed into the weights. Allow empty products and arbitrary bounded-rank corrections by charging one term per rank. Write $U$ for a sum of $R$ terms.

* **Unrestricted coefficients.** For fixed $R$ and even for $d=o(\sqrt p)$, uniformly in all data,

  ```math
  \sup _ {U\ne0}\frac{|\langle K,U\rangle_F|}{\Vert K\Vert _ F\Vert U\Vert _ F}=o(1).
    \tag{1}
  ```

  Consequently the optimal squared residual divided by $E$ tends to one. We also give a quantitative obstruction on a positive fraction of entries, insensitive to huge errors elsewhere.
* **Growing length.** For fixed $d$, uniformly in $H$,

  ```math
  \Vert K\circ\overline H\Vert _ {2\to2}\le C_d\sqrt p .
    \tag{2}
  ```

  Here $\circ$ denotes entrywise multiplication. If $\sum _ {\ell=1}^R\Vert a _ \ell\Vert _ 2\Vert b _ \ell\Vert _ 2\le B^2Rp$ and $\Vert K-U\Vert _ F\le\alpha\sqrt E$ with $\alpha<1$, then

  ```math
  R\ge \frac{(1-\alpha)(p-1)^2}{2C_d B^2p^{3/2}} .
    \tag{3}
  ```

  This follows by testing against $K$ and using (2) termwise. A squared residual at most $(1-\delta)E$ permits $\alpha=\sqrt{1-\delta}$.
* **Arbitrary recodings.** Even one term $a(x)b(y)\chi(\phi(x)-\psi(y))$ with arbitrary maps $\phi,\psi$ to the field and an arbitrary fixed-rank additive correction misses $K$ by a positive amount on a positive fraction of entries.

Thus allowing existentially specified **arguments of characters** strictly enlarges the fixed-length polynomial class with the same weight convention. We claim no separation between arbitrary single recodings and the polynomial class as sets, no general quantifier hierarchy for logic, and no logical separation of alternative cancellation conjectures. The unbounded-weight problem for growing $R$ is discussed at the end.

## 2. Two slice calculations

We use the standard tame character-sum bound on a smooth projective geometrically connected curve of genus $g$. Remove $s$ geometric points containing all zeros and poles. For a geometrically nontrivial rank-one Kummer product, the sum over remaining rational points has modulus at most $(2g-2+s)\sqrt p$. Indeed compact cohomology in degrees zero and two vanishes, the tame Euler characteristic gives the middle dimension, and the weight bound gives the estimate. See [Michel, §4](https://swc-math.github.io/aws/2016/2016MichelNotes.pdf#page=10) and [Deligne, Weil II, Theorem 3.3.1](https://www.numdam.org/item/PMIHES_1980__52__137_0/). A nontrivial inertia character at a single geometric point suffices. On pulling a base twist to two points with the same ramification index its tame inertia is the same at both.

Write $K_a(y)=K(a,y)$. Let $T$ be any product of multiplicative characters of nonzero univariate polynomials of total degree at most $D$. For $ab\ne0$ and $a^3\ne b^3$,

$$
\left|\sum_y K_a(y)T(y)\right|+
\left|\sum_y K_a(y)K_b(y)T(y)\right|\ll(1+D)\sqrt p.
\tag{4}
$$

**One row.** On $t=-y=w^3+aw$ away from zero and the branch values, sum $\eta(w)$ over all rational roots and multiply by $(1-\eta(-4a^3-27t^2))/2$. Each term after expansion is $\eta(w)$ times a twist from the $t$-line. Above $t=0$ there are three unramified points and $w$ vanishes simply at just one. The twist cannot cancel both inertia types. Remove the fibers over zero, infinity, the branch values and the twist zeros. This proves the first bound.

**Two rows.** The projective closure of

$$
w^3+aw=v^3+bv=t
$$

is a smooth plane cubic. Its three points at infinity are smooth and affine singularities would require $4a^3=-27t^2=4b^3$. It is geometrically integral by Bézout and has genus one. The degree-nine map to $t$ is unramified above zero. Of its nine points there, compare $w=0,v\ne0$ with $wv\ne0$. The parity of the order of $wv$ differs. In the product of the two indicator expansions each summand has $\eta(wv)$ times a twist from the base. The same argument proves (4), with at most $3+9+4\cdot6+9D$ points removed, giving $36\sqrt p$ for the pair without a twist.

**Two columns.** For $ce\ne0$, $c^2\ne e^2$, compare

$$
x=-w^2-c/w=-v^2-e/v.
$$

Each degree-three cover has three simple finite branch values given by $-4x^3=27c^2$ or $27e^2$. The two finite sets are disjoint. The second cubic stays irreducible over the first Galois closure. A root there would embed a degree-three field ramifying where the closure is unramified. Hence the normalized fiber product is geometrically connected. Each cover has poles of orders one and two. Over infinity the index pairs $(1,1),(2,1),(1,2),(2,2)$ give respectively one point of index one, one of index two, one of index two, and two of index two. Indeed in completed geometric local coordinates the last pair has equation $s^2=t^2$ after absorbing units, giving two branches. Riemann–Hurwitz gives $2g-2=-18+6\cdot3+4=4$.

At $(w,v)=(\infty,0)$ the orders are $-1,2$. At either branch over $(\infty,\infty)$ they are $-1,-1$. Both points have base ramification index two. Thus the parity discrepancy survives **any** Kummer twist from $x$, even one of order four that could cancel a single inertia test. The untwisted column inner product has modulus at most $45\sqrt p$, from $5+6\cdot6$ deleted points. With a degree $D$ twist the same proof gives $(45+9D)\sqrt p$.

**Exceptions.** Rows with indices $a$ and $\zeta a$ for $\zeta^3=1$ coincide by $w\mapsto\zeta^{-1}w$. Opposite columns differ by $\eta(-1)$. Column zero vanishes and we omit row zero when invoking (4). For $a\ne0$, $K_a^2=(1-\eta(\Delta(a,y)))/2$ off at most three points. Nonzero rows have squared mass $p/2+O(1)$ and nonzero columns $p/2+O(\sqrt p)$ by the quadratic and cubic character sums. The row Gram bound gives $\Vert K\Vert =O(p^{3/4})$ already. Likewise $\Vert K^{\circ2}-J/2\Vert =O(p^{3/4})$, since distinct discriminants with disjoint root sets give a squarefree quartic in the centered row products, with only boundedly many exceptional partners per row. Here $J$ is the all-ones matrix. Every rectangle with both side sizes proportional to $p$ therefore contains asymptotically half zeros.

## 3. Why arbitrarily large coefficients cannot rescue a fixed number of terms

The first proof gives a concrete fraction of large entrywise errors. A second argument controls the entire least-squares problem without a bound on the conditioning of any minor.

**Row selection and phases.** Absorb all factors involving only one variable into the weights, including any zeros. Drop identically zero terms. For each remaining polynomial factor consider its distinct geometric irreducible factors. They now involve both variables. Add $\Delta$ to the list. For any fixed $m>R$, select nonzero rows $x_i$ whose combined geometric root sets in $y$ are disjoint between rows. Exclude vanishing leading coefficients. Each chosen row creates $O_R(1+d)$ roots. At each such root a mixed factor restricts to a nonzero polynomial in the next row variable. Thus the number of excluded choices is $O _ {m,R}((1+d)^2)=o(p)$, and a uniformly random ordered set of $m$ distinct rows works with probability $1-o(1)$. In particular the $x_i^3$ are distinct. Remove all listed roots on these rows and $y=0$, leaving $Y$ of size $p-O _ {m,R}(1+d)$.

Normalize each specialized polynomial to be monic, absorbing its leading character value into the corresponding row weight. Each remaining phase $h _ {i\ell}(y)$ now has modulus one. Write the characters as powers of a common generator. Label each phase by its vector of weighted zero multiplicities modulo $p-1$ at all finite geometric roots. A product of integer powers of the phases with zero label is identically one on $Y$. Indeed after monic normalization the resulting rational function is a $(p-1)$-st power, with its monic root defined over the field by Frobenius invariance. A nonzero label gives a nontrivial inertia character. This distinction is exact even for characters of small order.

### 3.1. A quantitative error set

Take $m=R+1$, $L=m!$. On $Y$ the approximating column belongs to the span of the columns of $A(y)=(a _ {i\ell}h _ {i\ell}(y))$, with the adjusted row coefficients. Expand each minor by permutations, grouping terms by the tuple of row labels. Within a group the functions coincide. Take the largest order $t$ for which some grouped coefficient is nonzero, using the empty minor if necessary. Pick a minor attaining the largest absolute grouped coefficient $M$ at that order. Append one additional row and the corresponding target column. Divide the determinant by $M$ and expand along the last column:

$$
F(y)=\sum _ {i\in I}K _ {x_i}(y)C_i(y).
$$

Each signed cofactor has at most $t!$ grouped terms with coefficient moduli at most one. At least one coefficient has modulus one. Replacing the target column by the approximation gives zero, by maximality or because $t=R$. Hence

$$
|F|\le L,\qquad |F|\le L\max _ {i\in I}|K _ {x_i}-U(x_i,\cdot)|.
$$

Writing $c _ {i,\nu}$ for the grouped cofactor coefficients,

$$
\sum _ {y\in Y}|F(y)|^2
=\frac p2\sum _ {i,\nu}|c _ {i,\nu}|^2+O_R((d+1)\sqrt p)\ge p/3
$$

for sufficiently large $p$. Off-diagonal row terms use (4). Within one cofactor the distinct label tuples remain distinct on multiplication by disjointness of the root sets. For the factor $K _ {x_i}^2$ the discriminant part always has nontrivial inertia at the two simple roots on row $i$, missing from the cofactor. The constant part gives the displayed main term.

Put $\epsilon=1/(100mL^2)$. If fewer than $\epsilon p^2$ entries have absolute error at least $\epsilon$, select the rows among those with at most $2\epsilon p$ bad entries each. At least half the rows qualify. This bounds the last sum by $L^2(\epsilon^2+2m\epsilon)p<p/3$, a contradiction. The argument needs no lower bound on $M$.

### 3.2. Vanishing explained energy

The following argument removes the factorial loss for least squares. Fix any $m>R$ independently of $p$. We prove on every selected block, uniformly, that

$$
\sum _ {y\in Y}\Vert P_y k_y\Vert _ 2^2\le (R+o(1))p,\qquad
k_y=(K _ {x_i}(y)) _ {i=1}^m,\quad P_y=\mathrm{proj} _ {\mathrm{col}\thinspace A(y)}.
\tag{5}
$$

The issue is that a projector can jump discontinuously when a minor tends to zero. Small fixed regularization would lose the uniformity in the weights.

**The exact limiting group.** On an arbitrary sequence of instances pad to $R$ columns and consider $z_y=(h _ {i\ell}(y))\in\mathbb T^{mR}$. Pass to a subsequence so that for each integer exponent vector $v$, the statement that $z^v$ has zero label eventually stabilizes. The eventually trivial exponents form a subgroup $L_0$ of $\mathbb Z^{mR}$. Let $G$ be its annihilator in the torus. Since $L_0$ is finitely generated, **all** $z_y$ lie exactly in $G$ eventually. Smith normal form shows that $G$ has finitely many components, each a translated torus, possibly a point. For every fixed $v$ outside $L_0$ the average of $z_y^v$ is $o(1)$ by the curve bound with $O _ {m,R,v}(d+1)$ punctures. Thus the empirical measures converge weakly to Haar probability on $G$, by trigonometric approximation. Also, for $i\ne j$,

$$
\frac1{|Y|}\sum _ {y\in Y} K _ {x_i}(y)K _ {x_j}(y) f(z_y)\longrightarrow0
\tag{6}
$$

for every continuous $f$ on $G$, by (4) on each monomial. The coefficients in (6) have modulus at most one.

**Projectors on one component.** Regard $A$ as a matrix of coordinate monomials times constants on $G$. After passing to another subsequence the maximum rank on each component is a fixed $t$. For $t=0$ the projector vanishes there. Otherwise choose a fixed set of $t$ columns with a nonzero exterior product on the component, passing to a subsequence. Normalize that exterior product by its supremum norm on this component. Its entries belong to a fixed finite-dimensional space of trigonometric polynomials, so a subsequence converges uniformly to a vector of such polynomials of supremum norm one. The zero set of this vector has Haar measure zero on the component, by the one-variable polynomial zero bound and induction. This includes a component consisting of one point.

Away from this zero set the span of the selected columns gives the full column space. Its projector converges uniformly on compact subsets there. Indeed the projection depends continuously on the line of the nonzero decomposable exterior product, as can also be seen by solving in a chart with a nonzero minor. To pass to (6), discard where the limiting exterior norm is at most $2\tau$ using a continuous cutoff equal to zero up to $\tau$ and one above $2\tau$. By weak convergence the upper limit of the discarded fraction is at most the Haar measure of the closed $2\tau$ sublevel set. This tends to zero. All projector entries are bounded by one. Applying (6) to the cut-off limiting entries and then letting $\tau\downarrow0$ makes every off-diagonal contribution to (5) $o(p)$. The diagonal terms are bounded by $\sum_y\mathrm{tr}P_y\le R|Y|$. Every sequence admits this argument on a subsequence, which proves the uniform assertion by contradiction.

**Return to the full matrix.** The removed columns cost at most $m(p-|Y|)=o(p)$ in explained energy. The block residual is at least its target energy minus $(R+o(1))p$. Average over uniformly random blocks of $m$ rows. Bad blocks contribute at most $mp$ lost target energy each and occur with probability $o(1)$. Each entry occurs with probability $m/p$. Consequently

$$
\inf_U\frac{\Vert K-U\Vert _ F^2}{E}\ge 1-\frac{2R}{m}-o _ {m,R}(1).
$$

First let $p$ grow, then let the fixed integer $m$ grow. The zero approximation gives the matching upper bound. Optimizing over complex scalar multiples of any $U$ proves (1). This order of limits does not give a power-law rate in $R$.

## 4. A global square-root bound with no correction

Here we prove (2) for fixed $d$. A row Gram estimate alone gives an exponent of $3/4$. We instead need that **no fixed local system on one axis can occur on a dense family of parallel slices**. Pairwise disjointness of constituents proves exactly this. Irreducibility of the rank-three pushforward is unnecessary.

### 4.1. The two trace matrices

We use constructible $\overline{\mathbb Q} _ 2$-complexes with a fixed identification of coefficients with $\mathbb C$, geometric Frobenius, compact base change, the trace formula, Poincaré duality and the weight bound of Weil II. Work on the principal open of $\mathbb A^2$ where $xy\Delta$ and all polynomial arguments of $H$ are nonzero. Identically zero factors are trivial cases. The complement has $O_d(p)$ rational points. Let $\pi$ be the finite étale cubic cover adjoining $w$ there and $\mathcal L$ the Kummer line for $\eta(w)$. Let $\mathcal B$ be the Kummer product for $\overline H$. Use the two lisse sheaves

$$
F_j=(\pi _ {\ast}\mathcal L)\otimes\mathcal B\otimes\mathcal L _ \eta(\Delta)^{\otimes j},
\qquad j=0,1 .
$$

They have finite monodromy and weight zero. Extend by zero and call their trace matrices $P_j$. The matrix $(P_0-P_1)/2$ agrees with the desired twist on the open, by the root indicator. Restoring the omitted entries costs $O_d(\sqrt p)$ in Frobenius norm. It suffices to bound each $P_j$ separately.

**Pairwise disjointness.** Work geometrically on the line of the varying coordinate. For good distinct row parameters $a,b$ with $a^3\ne b^3$, the two restrictions of $F_j$ share no simple factor on any common dense open of lissity. Indeed the tensor of one with the dual of the other is the pushforward from the fiber product in §2 of a Kummer line with factor $\eta(wv)$ and a twist from the base. This follows by finite étale base change and the projection formula. That line has nontrivial inertia by the two points over zero. The fiber product is connected, so it has no invariant section of this line. Equivalently the two restrictions have zero Hom. Their finite monodromy gives semisimplicity. The same argument works for columns $c^2\ne e^2$ by the two index-two points over infinity in §2. Shrinking a nonempty open preserves connectedness of these smooth integral covers. The conclusion holds for the dual sheaves as well.

**Vanishing in families.** Fix either orientation, with output parameter $s$ and input variable $t$. Fix a constructible sheaf $A$ on the input line over the algebraic closure. Write $F^0$ for either kernel extended by zero, or for the zero extension of its lisse dual. Then

$$
H_c^2(\mathbb A^1_t,F^0(s,t)\otimes A(t))=0
\tag{7}
$$

for all but finitely many geometric $s$. To prove it, work on any dense open where both restrictions are lisse. The omitted points affect neither side in degree two, by the open-closed sequence. By duality, nonvanishing forces a nonzero map from the slice of $F$ to the dual of the lisse part of $A$ over this open, up to a geometric constant twist. Thus a simple constituent of the slice occurs among the finitely many constituents of that fixed representation. These constituents remain simple on every smaller dense open, since the fundamental group maps onto that of the larger smooth open (a connected finite étale cover remains connected there). The same constituent cannot occur for two parameters outside the exceptional pair relations. Each relation class has size at most three. The parameters on which the original open has empty slice form a finite set. This proves (7), without needing a bound on the number of exceptions as $A$ varies.

### 4.2. Iteration with controlled constants

We include the norm argument to specify exactly where uniformity in the character orders enters. We use geometric complexity $c$ in [Sawin, with Forey, Fresán and Kowalski, *Quantitative sheaf theory*](https://arxiv.org/pdf/2101.00635). In fixed affine embeddings, the facts needed are as follows.

1. [Theorem 6.8 (5), (8), (9)](https://arxiv.org/pdf/2101.00635#page=30) bounds complexity under tensor product by a constant times the product, and under pullback and compact pushforward linearly with a factor depending on the morphism. [Proposition 6.19](https://arxiv.org/pdf/2101.00635#page=38) bounds these factors in fixed finite-type families. Pullback to points bounds each total stalk dimension by $O(c)$ uniformly. Shifts and constant twists do not change geometric complexity.
2. [Proposition 7.5](https://arxiv.org/pdf/2101.00635#page=54) bounds Kummer complexity independently of the order. The trivial character uses the constant sheaf on the open. All maps in §4.1, including the open immersion and cubic cover, belong to finite-type families for fixed $d$, using the polynomial coefficients as parameters over $\mathbb Z[1/6]$. Hence the zero extensions and the zero extensions of the lisse duals have complexity $O_d(1)$. For the latter use inverse characters on the cover and on the base.

For a kernel $F^0$ with trace $P$, transform complexes on the input line to the output line by

$$
\mathcal T A=R\mathrm{pr} _ {s!}(F^0\otimes\mathrm{pr} _ t^{\ast} A)[1]\thinspace(1/2).
$$

The half twist is an unramified constant twist giving trace factor $p^{-1/2}$. Use the transposed lisse dual extended by zero for the return operation. The trace maps are $-P/\sqrt p$ and $-P^{\ast}/\sqrt p$. Each step multiplies complexity by at most $C_d$ on the **whole complex**, independent of the number of iterations.

Use the class of mixed complexes with ordinary cohomology sheaves $\mathcal H^i=0$ for $i>1$, $\mathcal H^1$ of finite support, and $\mathcal H^i$ of weights at most $i$. Both transforms preserve this class. Before shifting, the compact cohomology spectral sequence on fibers has degree at most one from the finite support in $i=1$, and at most one from every negative $i$. For $i=0$ the sole higher possibility is degree two, supported on finitely many parameters by (7). The shift brings this to degree one. In cohomological bidegrees $i,j$ the weight bound is $i+j$ by Weil II. Both degree and weight drop by one on applying the shift and twist. Consequently each output trace is bounded pointwise by $O(\sqrt p\thinspace c)$.

Starting at a rational skyscraper of weight zero and bounded complexity, $2h$ steps bound every entry of $(P^{\ast}P/p)^h$ by $C\sqrt p\thinspace C_d^{2h}$. Its norm is at most $p$ times that bound. Positivity gives

$$
\Vert P\Vert /\sqrt p\le C_d(Cp^{3/2})^{1/(2h)}.
$$

Let $h$ grow with the field fixed. This proves (2) and hence (3). It does not give the local estimate for arbitrary submatrices in [question 10](10-local-square-root.md).

## 5. One recoded difference and an additive low-rank term

Suppose, to the contrary, that along a sequence of primes

$$
K=D+\mathrm{diag}(a)H\mathrm{diag}(b)+o(1),\qquad
H _ {xy}=\chi(\phi(x)-\psi(y)),\qquad \mathrm{rank}D\le r,
$$

uniformly off $o(p^2)$ exceptional positions, for fixed $r$. Such a sequence follows by diagonal selection if no fixed positive error threshold and density work. Remove $o(p)$ rows and columns, including the zero indices, to make each remaining line contain $o(p)$ exceptions uniformly.

Each fiber of $\phi$ has size at most $3(r+1)$. Otherwise one can select $r+2$ rows of distinct cubes. On their common good columns their target Gram matrix is $(p/2)I+o(p)$ by §2. Their approximants have span of dimension at most $r+1$ because the recoded rows are proportional. A unit linear dependence would give a target combination of norm $o(\sqrt p)$, a contradiction. The same argument bounds fibers of $\psi$ by $2(r+1)$. Thus $H$ has only $O_r(p)$ zeros. For nontrivial $\chi$, the full difference matrix has Gram $pI-J$ by a change of variable in the character sum, and the two sampling operators have bounded norm by the fiber bounds. Hence $\Vert H\Vert \ll_r\sqrt p$.

**Trimming lemma.** On a rectangle of dimensions comparable to $p$, let $V$ be bounded with $\Vert V\Vert =o(p)$. If $V$ agrees to uniform $o(1)$ off $o(p^2)$ positions with a fixed-rank matrix $D'$, then $\Vert V\Vert _ F=o(p)$. Remove $o(p)$ rows to make every row have $o(p)$ exceptions. If the remaining rank is positive, choose a maximum-modulus minor of that rank. Cramer's rule expresses each row in its basis rows with coefficients bounded by one. Delete the exceptional columns of those basis rows. On the remainder $D'$ is bounded, so $\Vert V-D'\Vert _ F=o(p)$. Thus $\Vert D'\Vert =o(p)$, and bounded rank gives $\Vert D'\Vert _ F=o(p)$. Restoring omitted entries of $V$ proves the claim. Rank zero is immediate.

For the principal character one absorbs the separable term into $D$ away from the zeros, contradicting the lemma with $V=K$. Otherwise sort the two weights in decreasing modulus. The product of the two upper-quartile thresholds is bounded. If it diverged on a subsequence, divide by $a(x)b(y)$ on the two top quarters. The lemma applied to $H$ contradicts its near-full support. The product of the two lower-quartile thresholds is bounded away from zero. If it approached zero on a subsequence, apply the lemma to $K$ on the two bottom quarters, contrary to §2. On the middle halves the product of moduli is therefore bounded above and away from zero. One may rescale the two factors reciprocally to bound them individually there. Apply the lemma to $V=K-\mathrm{diag}(a)H\mathrm{diag}(b)$ on this rectangle. Its Frobenius norm cannot be $o(p)$ since half of $K$ vanishes there and almost every corresponding entry of $H$ has modulus one. This proves the recoding claim.

## 6. Two different projection questions

For each nonzero linear form $\ell$ the functions $\eta(\ell+b)$ as $b$ varies span all mean-zero functions of $\ell$, by the difference Gram identity. Every nonconstant additive Fourier mode belongs to one of these spaces. Moreover $K$ has mean zero by $(x,y,w)\mapsto(s^2x,s^3y,sw)$ with $s$ nonsquare. Hence projecting $K$ onto the space spanned by **all** linear translates leaves exactly zero residual.

For a dictionary of $J$ polynomial character products with scalar coefficients, fixed $J,d$, the maximum explained fraction is $O _ {J,d}(1/p)$ even with unbounded coefficients. Delete the union of their zero sets, of size $O _ {J,d}(p)$, first dropping identically zero terms. Group by weighted multiplicities on the geometric irreducible factors of the plane polynomials, as in §3. On the complement equal labels give proportional functions. Distinct labels have inner product $O _ {J,d}(p^{3/2})$. Indeed choose a line direction where every distinct factor has full degree. For sufficiently large $p$ it is separable in that direction, and the discriminants and pairwise resultants leave only $O _ {J,d}(1)$ bad parallel lines. The remaining lines preserve nontrivial inertia and the curve bound applies. The Gram matrix divided by $p^2$ is therefore $I+O _ {J,d}(p^{-1/2})$ after grouping. By the one-row estimate (4), the inner products against $K$ are $O_d(p^{3/2})$ before deletion and change by $O _ {J,d}(p)$. The projection formula bounds explained squared mass by $O _ {J,d}(p)$. Allowing arbitrary fit on the deleted positions adds only $O _ {J,d}(p)$.

## 7. Reproduction and open boundary

The [slice and projection checks](verify_12.py) with [record](verify_12.txt) cover 19 primes from 5 through 1009. The [twist checks](verify_13.py) with [record](verify_13.txt) enclose 56 values of $\Vert K\circ\overline H\Vert ^2/p$ at 11 primes through 67. Run each script with Python 3.13.5 and the standard library. There is no random input.

The second script tests $1$, $\eta(x-y)$, $\eta(xy+1)$, $\eta(x^2+xy+y^2+1)$ and, when they exist, order-three and order-four characters of $xy+1$. It stores entries in the Gaussian or Eisenstein integers with $z^2=ez-1$ for $e=0,-1$. For $G=MM^{\ast}$, positivity of $ptI-10^4G$ is tested by fraction-free Hermitian elimination. A nonpositive pivot fails Sylvester's criterion. Each division is checked exactly. Consecutive failing and passing integers bracket the value on a grid of width $10^{-4}$. For each prime the largest strict upper endpoint $u$ gives the finite lower bound

$$
R>(1-\alpha)E/(p\sqrt{pu})
$$

for the **listed twists only** with $\Vert a _ \ell\Vert _ 2\Vert b _ \ell\Vert _ 2\le p$. For instance at $67$ this test requires at least three terms for equality and at least two for residual norm at most half the target norm. These are lower bounds, with no assertion of attainability.

**What is still missing?** Can $o(\sqrt p)$ terms of fixed degree and completely unrestricted weights achieve residual $o(\sqrt E)$? The exterior-product limit in §3 uses fixed dimension. The estimate in §4 charges every large coefficient even when terms nearly cancel. Neither controls growing dimension and severe cancellation simultaneously. Any new argument for this regime must distinguish genuine information from arbitrarily ill-conditioned linear combinations. The full local conjecture remains open.

This is an AI-assisted proof draft. External mathematical priority and peer review are unestablished.
