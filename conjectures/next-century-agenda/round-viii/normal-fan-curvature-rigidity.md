# Normal-Fan Curvature Rigidity (NFCR)

> **STATUS CORRECTION (Round IX, 27 Dec 2026): WITHDRAWN.** The audited KKT construction has a polynomial-size oracle-independent control DAG. Taking the common normal fan of the support-polytopes of its control wires gives a polynomial-extension-complexity host refining every bounded-bit integral polytope in fixed dimension. In particular it defeats the conjectured superpolynomial COR and universal signed fan lower bounds. See [Round IX constructive refutation](../round-ix/audit.md#2-constructive-refutation-of-nfcr-oracle-independent-common-fan). This conclusion is conditional on the audited KKT proof mechanisms, not P=NP. The below historical conjecture and valid curvature-equivalence results are preserved, but NFCR is no longer nominated.

**Origin:** Original exact conjecture for an intrinsic geometric resource, prompted by the December 2026 breakthrough on virtual extended formulations. The parent theories of support functions, normal fans, and virtual extended formulations, including their known summand counterexamples, are inherited and explicitly credited. **Status:** Open; speculative SSS* impact nomination with a precise conditional reduction to a stronger nonuniform form of P versus NP. Not a proof of a separation or an established SSS+ result.

## 1. A canonical geometry of optimization responses, not a representation of feasible points

Let $P\subset\mathbb R^d$ be any nonempty compact convex polytope (lower-dimensional and translated polytopes are allowed). For an objective $c$, put
$$
h_P(c)=\max_{x\in P}c^\top x,\qquad
\mathsf W_P=D^2 h_P.
$$
The second derivative is distributional, a positive semidefinite symmetric matrix-valued Radon measure on objective space. Thus it records **where and in which directions the maximizer can jump**, not just the value of an optimum. For a codimension-one interface $F$ between adjacent maximal normal cones of vertices $v,w$, with $n_F=(w-v)/\|w-v\|$ oriented from the $v$-cone to the $w$-cone, its contribution is
$$
\mathsf W_P|_F=\|w-v\|\,n_Fn_F^\top\,\mathcal H^{d-1}|_F .
$$
Indeed the gradient of the continuous piecewise-linear support function equals its unique maximizing vertex in each open cone, and distributional differentiation integrates that jump through the interface; intersections of interfaces have codimension at least two and add no mass. The formula applies in the ambient objective space even when $P$ has lower-dimensional affine hull (all normal cones then share a lineality subspace). Translation changes $h_P$ by a linear function, leaving $\mathsf W_P$ unchanged. A change of coordinates gives the Hessian transformation under the dual linear map. This is a canonical positive curvature object, analogous to a piecewise-linear second derivative rather than an arbitrarily chosen arithmetic proof.

Define the domination order $\mathsf W_R\succeq\epsilon\mathsf W_P$ to mean that $D^2(h_R-\epsilon h_P)$ is positive semidefinite as a matrix-valued distribution; equivalently its pairing with any nonnegative smooth compactly supported scalar test function and any fixed vector quadratic form is nonnegative.

Let $\operatorname{xc}(R)$ be the smallest number of facets of a compact polytope in any finite dimension having $R$ as its affine image. Arbitrary real coefficients are allowed; all facets are counted relative to the affine hull. This is the strong, geometric, nonuniform measure, not an algorithmic bit-size proxy. Define
$$
\boxed{
\kappa(P)=\min\{\operatorname{xc}(R):\, R\subseteq\mathbb R^d
\text{ a nonempty compact polytope},\
\mathsf W_R\succeq\epsilon\mathsf W_P
\text{ for some real }\epsilon>0\}.}
$$
The minimum exists since $R=P$ is admissible, and facet count is a nonnegative integer. We will prove that $\kappa$ depends only on the normal fan of $P$, not support values, lengths, or coefficient encoding. What is being minimized is the cost of a positive geometric refinement of the fixed objective-response object. No arbitrary structure is to be hidden in a large host. The naturality and exact equivalences below are essential to the proposal.

Identify symmetric $n\times n$ matrices with their upper triangular coordinates in $\mathbb R^{d_n}$, $d_n=n(n+1)/2$, and let
$$
\operatorname{COR}(n)=\operatorname{conv}\{(x_ix_j)_{i\le j}:x\in\{0,1\}^n\}.
$$

**Conjecture (NFCR).** The curvature domination complexity of this canonical family of binary quadratic-energy response profiles is superpolynomial:
$$
\boxed{\quad \kappa(\operatorname{COR}(n))=n^{\omega(1)}.\quad}
$$
By this notation, for every fixed $C>0$ there exists $n_0$ such that $\kappa(\operatorname{COR}(n))>n^C$ for every $n\ge n_0$. The weaker assertion that the sequence has no polynomial upper bound would already suffice for the complexity separation proved below; eventual growth is used to make the target explicit. We do **not** assert an exponential exponent without evidence.

This differs from ordinary extension-complexity lower bounds and from virtual extension complexity. It asks for a lower bound even after forgetting the metric sizes of the jumps, allowing arbitrary positive scaling and refinements of the walls, and ignoring the complexity of the Minkowski cancellation partner. The old theories already note that considering only the host polytope loses information; we make the resulting fan invariant and its explicit correlation-family rigidity the conjectural subject. This is not a claim to have introduced extension complexity or Minkowski summands.

## 2. Exact canonical equivalence and functoriality (unconditional)

The following is the starting geometric calculus.

**Theorem.** For compact polytopes $P,R$ in the same ambient space the following are equivalent:

1. $\mathsf W_R\succeq\epsilon\mathsf W_P$ for some $\epsilon>0$.
2. The complete normal fan $\mathcal N(R)$ refines $\mathcal N(P)$: every normal cone of $R$ lies in one of $P$'s normal cones.
3. There exist $\epsilon>0$ and a compact polytope $Q$ with $\epsilon P+Q=R$.

Consequently $\kappa$ is an intrinsic invariant of the normal fan, and equivalently is the least extension complexity of any polytope having $P$, up to positive scale, as a Minkowski summand.

**Proof.** (1) says the piecewise-linear, positively homogeneous function $h_R-\epsilon h_P$ is convex. The Hessian criterion follows either by mollification and local uniform convergence, or by nonnegative directional second derivatives along lines. Such a convex homogeneous PL function is the support of the compact polytope given by the convex hull of its finitely many linear gradients: on each open cone its gradient is a global supporting linear form and their maximum is the function. Thus $h_R=h_{\epsilon P}+h_Q$, implying $R=\epsilon P+Q$ since supports determine compact convex sets. This proves (1)⇒(3); the converse follows by additivity of support functions and positivity of $D^2h_Q$. The faces for a common objective satisfy $R^c=\epsilon P^c+Q^c$. Equivalently the maximal cones of a Minkowski sum are the common refinement of the summands' maximal cones. Hence (3)⇒(2).

Conversely assume (2); $h_P$ is linear on each maximal cone of $R$. Across each oriented codimension-one wall of $R$, the gradient jump of $h_P$ is either zero or a nonnegative scalar multiple of the same normal as the jump of $h_R$ (continuity and convexity). The jump for $h_R$ is strictly positive in that oriented direction. There are finitely many walls. Choose $\epsilon>0$ smaller than the minimum of the positive ratios of jump weights, or arbitrary if all jumps of $h_P$ vanish. The explicit wall formula in §1 then implies $D^2(h_R-\epsilon h_P)\succeq0$. This proves (2)⇒(1), including the case of common lineality. QED.

These equivalences with fan refinement and Minkowski sums are classical in essence; the distributional Hessian records the precise positive-curvature order, and the new complexity target is their minimum plus the explicit lower-bound law. We do not confuse a real Hessian measure with the complex $(1,1)$-current of CSSC.

**Consequences.** Writing $\operatorname{vxc}(P)=\min\{\operatorname{xc}(Q)+\operatorname{xc}(R):P+Q=R\}$ as in the existing literature, we have
$$
\kappa(P)\le\operatorname{xc}(P),\qquad \kappa(P)\le\operatorname{vxc}(P).
$$
More importantly, there is a functorial calculus, with its own restrictions:

* Invertible affine changes of the target preserve $\kappa$, by the compatible transformation of the support function and by affine invariance of extension complexity.
* Every affine image $\pi(P)$ obeys $\kappa(\pi P)\le\kappa(P)$. For a linear projection apply it to $\epsilon P+Q=R$ and use $\operatorname{xc}(\pi R)\le\operatorname{xc}(R)$; translations do not matter. Thus it is monotone under restrictions of objective spaces.
* For every nonempty exposed face $F=P^{c_0}$, $\kappa(F)\le\kappa(P)$. The equality $\epsilon F+Q^{c_0}=R^{c_0}$ and the fact that an exposed face of a projection is the projection of an exposed face of the extension prove it; taking a face of a compact extension never increases its relative facet count. Hence every face/projection chain (polyhedral minor) is monotone for $\kappa$.
* $\max(\kappa(P),\kappa(Q))\le\kappa(P+Q)\le\kappa(P)+\kappa(Q)$, and the corresponding inequality holds for Cartesian product. For the sum lower bound use common refinement; for the upper bound scale the two dominating hosts to make both weights at least one and take their Minkowski sum (projection of the product of the extensions). For products the lower bound follows by projection and the upper bound by taking the product of dominating hosts. These are inequalities, not asserted additivity.

We use arbitrary real hosts as the strongest measurable target. For rational polytopal fans and rational hosts, the fan-refinement relation also gives a proper birational toric morphism in the standard toric dictionary; a separate rational version of $\kappa$ can be defined. We do not assert that an optimal real host has a rational realization of comparable cost.

## 3. Strict conditional implication: NP is not contained in P/poly

### 3.1 Exact December 2026 input

Kolman–Koreček–Tiwary, [Virtual extended formulations from efficient optimization](https://arxiv.org/html/2612.21167v1), posted 13 December 2026, Theorems 1.1, 1.2 and 5.1, prove the following in their preprint. For a rational polytope in dimension $d$ with vertex-coordinate encodings of at most $L$ bits, a Boolean circuit $C$ that returns its exact support value for integer objectives of at most $B$ bits per entry, with $B$ at least a certain universal polynomial in $d,L$, can be converted to a VEF circuit of size polynomial in $d,L,|C|$. In the integral case this is an ordinary $(\max,+,-)$ circuit computing the support function on **all real objective vectors** (Theorem 5.1(1)). Their Theorem 1.2 also establishes polynomial-size rational VEFs $P+Q=R$ for polynomial-time exact optimization over polynomial-bit rational vertex families. This is a recent preprint; we use its explicitly stated theorem as an external input, not a result independently re-proved or fully verified here. Concurrent results and the 2026 literature boundary are given in §8.

The elementary passage from the real circuit to our curvature inequality can be proved directly, without supposing that neural circuit complexity is identical to our invariant.

### 3.2 From a real circuit to a cheap positive-curvature dominator

Let a size-$s$ acyclic scalar $(\max,+,-)$ circuit with linear inputs compute $h_P$. If a convention also allows constant inputs, replace them by zero: divide the evaluation at $tc$ by $t$ and let $t\to\infty$ through positive values, using continuity and positive homogeneity of all gates and of $h_P$. Each line can be represented as $p-q$, where $p,q$ are convex positively homogeneous PL functions, each represented by DAGs of the same linear inputs and only $(\max,+)$.

**Proof.** For an input linear form take it for $p$ and zero for $q$. Addition uses pairwise sums, subtraction swaps the signs of the subtracted pair, and a maximum uses
$$
\max(p_1-q_1,p_2-q_2)=
\max(p_1+q_2,p_2+q_1)-(q_1+q_2).
$$
Store and reuse each pair, so the total DAG size stays $O(s+d)$, not the size of its unfolded formula. Max and sum preserve support-function structure (convex hull of union and Minkowski sum, respectively). At the output let $p=h_R,q=h_Q$. Then $P+Q=R$.

For completeness, each convex max-plus DAG of size $t$ with linear leaves has an extension of $O(t+d)$ inequalities. Direct all edges from its output toward its inputs. Set the total multiplicity at the root to one; at each addition gate duplicate the incoming multiplicity to both children, at each max gate split it arbitrarily into two nonnegative parts whose sum is the incoming multiplicity. At any shared node add all multiplicities arriving there. These are linear equalities and $O(t)$ nonnegativity inequalities; a DAG has finite unfolding, so the resulting feasible flow set is bounded. Project the flows to the sum of the leaf vectors weighted by their multiplicities. The possible projected points form exactly the support polytope: every parse tree obtained by choosing one branch at each max occurrence gives a feasible integral count flow, and arbitrary feasible real flows are the expected count flow of random finite parse trees (at each occurrence split according to the prescribed flow ratio at the corresponding gate; zero total needs no choice). The projection therefore equals their convex hull. Maximizing a linear objective over parse trees is precisely evaluation of the original max-plus DAG. The number of distinct parse trees is irrelevant to the linear formulation size. QED.

It follows that $\kappa(P)\le\operatorname{xc}(R)=O(s+d)$. Importantly, our curvature law does not require a lower bound on the cancellation partner $Q$. It would obstruct even this one positive host. The known virtual-EF conversion of Hertrich–Loho gives a related inequality; the above supplies an explicit elementary argument for the model used.

### 3.3 Reduction, including nonuniformity

**Conditional theorem.** NFCR, together with the stated Theorem 5.1(1) of Kolman–Koreček–Tiwary, implies
$$
\boxed{\quad\mathrm{NP}\not\subseteq\mathrm{P}/\mathrm{poly},\quad\text{hence }P\ne NP.\quad}
$$

**Proof.** Assume instead $\mathrm{NP}\subseteq\mathrm{P}/\mathrm{poly}$. For $n$, integer objective vector $z=(z_{ij})_{i\le j}$ and integer threshold $T$, consider the decision predicate
$$
\exists x\in\{0,1\}^n:\quad \sum_{i\le j} z_{ij}x_ix_j\ge T.
$$
It is uniformly in NP: the witness is $n$ bits and the verifier performs $O(n^2)$ exact integer operations on numbers of polynomial bit length in the input. All vertices have coordinates 0 or 1, so $L=O(1)$; the dimension $d_n$ is polynomial in $n$. Choose $B\ge\mathsf q(d_n,L)$ polynomial in $n$, where $\mathsf q$ is the polynomial in the 2026 theorem. For objectives whose entries are at most $B$ bits, the integral maximum lies in $[-d_n2^B,d_n2^B]$. Its encoding including sign uses $O(B+\log d_n)$ bits. By the $\mathrm{NP}\subseteq\mathrm{P}/\mathrm{poly}$ assumption the threshold predicate has polynomial-size Boolean circuits, with inputs padded to the relevant fixed polynomial lengths. Unroll binary search in a fixed number $O(B+\log d_n)$ of rounds, making a new circuit copy of the appropriate threshold predicate at each round and implementing interval updates by ordinary Boolean add/compare/select gates. This yields a polynomial-size Boolean circuit computing the exact maximum on **all** bounded-bit integer objective vectors; no uniform circuit construction is needed.

Apply Theorem 5.1(1) to $\operatorname{COR}(n)$. Its hypotheses hold with $d=d_n$, $L=O(1)$ and the chosen $B$; its conclusion gives a polynomial-size exact max-plus-minus circuit on all real objectives. Apply §3.2 to obtain a compact polytope $R_n$ of polynomial extension complexity dominating the objective curvature of $\operatorname{COR}(n)$. Therefore $\kappa(\operatorname{COR}(n))$ has a polynomial upper bound, contradicting NFCR. Finally $P\subseteq P/\mathrm{poly}$ gives $P\ne NP$. QED.

For the simpler uniform implication $P=NP\Rightarrow\kappa(\operatorname{COR}(n))\le\operatorname{poly}(n)$, Theorem 1.2 of the same preprint suffices directly: the binary search is then a deterministic polynomial-time algorithm and produces a polynomial virtual EF, whose positive host has a refining fan. Neither argument presumes any extension-complexity lower bound for the correlation polytope's host or that a hard optimization problem cannot have small $\kappa$. That latter converse is actually false, as §5 shows.

## 4. Unconditional nondegenerate models and a geometric lower bound

### 4.1 Exact asymptotic order for two different Coxeter fan families

**A-type.** Let $\Pi_n=\operatorname{conv}\{\sigma(1,\ldots,n):\sigma\in S_n\}$, the ordinary permutahedron of dimension $n-1$. Its normal fan has $n!$ maximal cones, ordered by the distinct coordinate comparisons of objectives. Any refining host has at least $n!$ vertices: each original open maximal cone contains a direction exposing a vertex of the host; no single vertex normal cone can meet two distinct original open cones if refinement holds. A polytope with $m$ relative facets has at most $2^m$ faces and in particular vertices (a face is determined by its incident facet subset); a projection has no more vertices than its source. Therefore
$$
\log_2(n!)\le\kappa(\Pi_n)\le\operatorname{xc}(\Pi_n)=O(n\log n),
\quad\text{so }\kappa(\Pi_n)=\Theta(n\log n).
$$
The upper bound is Goemans's compact sorting-network formulation using an $O(n\log n)$-comparator sorting network. This is an exact asymptotic calibration of a factorial chamber fan; it is not a count of small finite instances.

**B-type.** Let $\Pi_n^\pm=\operatorname{conv}\{(\pm x_1,\ldots,\pm x_n):x\text{ a permutation of }(1,\ldots,n)\}$. The maximal normal cones are the $2^nn!$ choices of coordinate signs and strict ordering of absolute values (rearrangement inequality). Thus
$$
n+\log_2(n!)\le\kappa(\Pi_n^\pm).
$$
For an upper bound, take $w\in\Pi_n$ in its sorting-network extension and impose $-w_i\le x_i\le w_i$ for each $i$. The image equals $\Pi_n^\pm$: if $w=\sum_j\lambda_j w^{(j)}$ is a convex combination of positive permutations, the box of vectors bounded coordinatewise by $w$ is the weighted Minkowski sum of their boxes, whose vertices are signed permutations. Conversely each signed permutation is such an image, and the formulation is convex. This gives
$$
\kappa(\Pi_n^\pm)\le\operatorname{xc}(\Pi_n)+2n=O(n\log n).
$$
Hence $\kappa(\Pi_n^\pm)=\Theta(n\log n)$. The signed fan has a different wall arrangement ($c_i=0,c_i=\pm c_j$) from type A.

More generally for any polytope whose edge directions lie among specified $M$ unoriented vectors, the zonotope generated by those vectors has a normal fan refining it: each codimension-one interface of the original fan is in an edge-orthogonal hyperplane, and each chamber of the full hyperplane arrangement stays inside an original cone. The zonotope is a linear image of the $M$-cube and has $\kappa\le2M$, giving the same upper bound on the original polytope. If a rational or integral polytope has only $e_i-e_j$ or only signed root directions $e_i,e_i\pm e_j$, it inherits the corresponding above fan upper bound, not a claim of ordinary small extension complexity.

### 4.2 Generic rational planar fans: an intrinsic lower bound

There exist rational convex $N$-gons with $\kappa(P)=\Omega(\sqrt N)$, a fan-sensitive analogue of the classical generic extension-complexity bound.

**Proof.** Use an open set of $N$ cyclically ordered nonparallel outward normal directions, in separate small angular charts avoiding vertical-as-slope coordinates, such that the associated circumscribed polygon about the unit circle is bounded and each direction defines a facet. Such an open set exists by starting with a regularly spaced set of directions and perturbing slightly; vertical directions can be avoided by rotation. Any finite polygon whose normal fan refines such a fan must include each of its $N$ specified rays.

Suppose a refining polygon $R$ has a compact extension with at most $m$ facets. Work in its affine hull; its dimension is at most $m-1$ (a positive-dimensional bounded polytope needs at least dimension-plus-one facets). In dimension $k\le m-1$, describe the extension by at most $m$ inequalities with $m(k+1)$ real coefficients and the projection to the plane by $2(k+1)$ coefficients. Every vertex of the lift is the unique solution of $k$ independent active facet equations, hence its coordinates on the corresponding determinant-nonzero parameter domain are rational functions of these coefficients. Every projected polygon vertex is the image of such a lift vertex. Each required normal direction is determined by the difference of two projected vertices on its edge, hence is a rational slope function in at most $(m+2)(m+1)=O(m^2)$ continuous parameters (use separate charts for direction signs; finitely many cases). There are only finitely many choices of $k$, active sets and pairs of vertices for all $N$ rays. The set of slope $N$-tuples realizable by such hosts is contained in a finite union of semialgebraic images of dimension $O(m^2)$, including their closures. If $N$ exceeds that parameter count by a fixed factor, the union has empty interior. Choose a rational slope tuple in the prescribed open set outside the closed union. Choose rational outward normals with these slopes and rational offsets sufficiently close to the unit-circle tangent offsets; the strict witness of each facet persists, producing a rational polygon with precisely these normals. No host with $m<c\sqrt N$ can have the required fan refinement, proving the lower bound. QED.

In contrast regular $N$-gons have $N$ walls and extension complexity $O(\log N)$ (reflection formulations, e.g. Fiorini–Rothvoß–Tiwary). Hence $\kappa(\mathrm{regular}\ N\text{-gon})=O(\log N)$, with matching $\Omega(\log N)$ by the chamber argument. Mere cardinality of walls does not decide curvature domination complexity; the **arrangement and geometry** matter.

## 5. Unconditional obstructions to naive stronger formulations

### 5.1 Cheap curvature does not mean efficient optimization

Every matroid base polytope has the edge directions $e_i-e_j$ (basis exchange characterization), hence $\kappa(P)\le\operatorname{xc}(\Pi_n)=O(n\log n)$ by §4.1. Yet [Hertrich–Loho](https://arxiv.org/abs/2411.03006), Theorem 4.7 in their earlier version, explicitly use these summands of the permutahedron to show that a polynomial-size positive host can have a summand of exponential ordinary extension complexity. More strongly, [Black–Hertrich–Kober–Loho, October 2026](https://arxiv.org/abs/2610.15909), Theorem 1.2, show that matroid base polytopes exist with exponential **virtual** extension complexity. Therefore even the polynomial equivalence $\operatorname{vxc}(P)\le\operatorname{poly}(n,\kappa(P))$ is false (using that theorem). This is a useful strict separation: our invariant discards substantial information, and proving its superpolynomial lower bound would be stronger than simply proving a virtual-EF lower bound on the same family.

In particular the tempting conjecture that polynomial $\kappa$ for polynomial-bit integral families always yields small support-optimization circuits is incompatible with the above matroid examples and the 2026 Boolean-to-VEF theorem. They need not be explicitly uniformly given matroids; the separation is nonuniform. Our direction is deliberately only **optimization easiness ⇒ cheap curvature**, not a false converse.

There are also explicit polynomial-time-optimizable polytopes with exponential ordinary extension complexity, notably perfect matching polytopes; December's theorem gives them polynomial $\kappa$. Their classical slack-matrix lower bound therefore cannot be reused uncritically for this new invariant.

### 5.2 Exact response geometry of the correlation family

The conjecture does not ask whether $\operatorname{COR}(n)$ has many walls (it does), but whether these walls jointly resist a small lift of *any* positive dominator.

Every binary vector gives a distinct exposed vertex, using the linear Hamming-distance polynomial in its diagonal coordinates. Every two distinct such vertices form an exposed edge: for $x,y\in\{0,1\}^n$ the polynomial $-d_H(x,z)d_H(y,z)$ on $z\in\{0,1\}^n$ is a quadratic expression (reduce squares by $z_i^2=z_i$); it is zero exactly at $x,y$, negative at all other binary points, and hence represents an objective on $\operatorname{COR}(n)$ up to a constant. Its maximizing face is precisely their segment. The affine dimension is $d_n$, because evaluations at $0,e_i,e_i+e_j$ span the constant, degree-one and square-free degree-two monomials.

In fact all $\binom{2^n}{2}$ resulting unoriented edge directions are distinct. An ordered difference $xx^\top-yy^\top$ has diagonal $x_i-y_i$. Whenever this is nonzero, it determines both bits at position $i$. For an index $j$ where the bits agree, choose one differing $i$; the $(i,j)$ entry of the difference is $(x_i-y_i)x_j$, recovering the common bit. Thus the difference determines the ordered pair. Its entries are in $\{-1,0,1\}$, and positive collinearity of two nonzero such vectors forces equality up to sign (use a nonzero diagonal entry). Consequently **any** refining host has every one of these edge directions. Indeed the relative interior of a codimension-one wall of $P$ must be covered by finitely many codimension-one walls of $R$ in its supporting hyperplane; at least one such wall has the same hyperplane, giving the corresponding edge direction.

This rules out, for example, a host built as a zonotope from a polynomial list of only local coordinate edge generators. But a small extension can project to a polytope with exponentially many edge directions: the edge count or ordinary correlation slack lower bound alone cannot prove NFCR. This distinction is a substantive geometric failure mode of the naive lower-bound strategy.

## 6. Further rigorous consequences and the universal kill target

### 6.1 Complexity flows through geometric minors

The cut polytope of the complete graph on $n+1$ vertices is affinely equivalent to $\operatorname{COR}(n)$: fix the root side and let the root edges be $x_i$; other cut coordinates are $x_i+x_j-2x_ix_j$, with inverse $(x_i+x_j-\mathrm{cut}_{ij})/2$. Face-projection reductions in [Fiorini et al., Exponential Lower Bounds for Polytopes in Combinatorial Optimization](https://arxiv.org/abs/1111.0837), Sections 3.3–3.4, express correlation polytopes as affine images of faces of stable-set and symmetric traveling-salesman polytopes with graph sizes polynomial in $n$. By §2, NFCR would imply superpolynomial curvature domination complexity for all those respective explicit families (polynomial reindexing does not change superpolynomial lower-bound growth). These are bounds on geometric refinement, not just the already known ordinary linear-extension lower bounds. The proof of the standard face/projection reductions is inherited; the new monotone invariant makes their implication immediate.

### 6.2 Universal signed subset-sum fan: strong falsification path

Let $U_d=\sum_{a}[0,a]$, where $a$ ranges over all nonzero ternary vectors in $\{-1,0,1\}^d$, one from each pair $\{a,-a\}$ (the choice of signs changes only translation). For every $0/1$ polytope $P\subset\mathbb R^d$,
$$
\kappa(P)\le\kappa(U_d).
$$
Its normal fan is the signed subset-sum hyperplane arrangement, containing the orthogonal hyperplane of every possible $0/1$-polytope edge. Thus it refines $\mathcal N(P)$, and refinement is transitive. In particular if one constructs polynomial-size compact extensions of a polynomial-complexity fan refinement of $U_d$, **the entire NFCR approach to $0/1$ families fails** (take $d=d_n$). This is a precise dangerous falsifier, not an empty caveat. The unsigned resonance arrangement and its topology are studied in [Kühne (2023)](https://link.springer.com/article/10.1007/s00493-023-00006-x). Its zonotope in dimension $2d$, projected by the map $(x,y)\mapsto x-y$, yields the universal signed arrangement as a support fan (repeated collinear generators only alter lengths). A polynomial refinement of the unsigned family would therefore suffice to kill the strategy as well.

One unconditional lower calibration: for $d=2k$, fix the first $k$ objective coordinates $1,2,\ldots,2^{k-1}$. Independently choose each of the remaining $k$ coordinates in one of the $2^k$ intervals $(-j-1,-j)$, $0\le j<2^k$. Its signs when added to all subset sums of the first $k$ coordinates identify that interval. The resulting $2^{k^2}$ sign patterns remain distinct under tiny generic perturbations away from all other walls, so the universal arrangement has at least that many chambers. As before every refining host requires at least that many vertices and every extension at least $k^2$ inequalities. Ignore an extra coordinate for odd $d$ or use projection. Hence
$$
\kappa(U_d)\ge\lfloor d/2\rfloor^2.
$$
This is only polynomial and is not evidence of the conjectured superpolynomial lower bound. It precisely explains why simply counting chambers is insufficient. The correct potential obstruction concerns joint geometric compatibility of the walls under all small polyhedral lifts.

## 7. The post-proof century test

If NFCR were proved tomorrow (and the 2026 conversion theorem verified), the consequence $\mathrm{NP}\not\subseteq\mathrm{P}/\mathrm{poly}$ would be the start, not the sole content. Three precise research programs then share a fixed intrinsic curvature object.

1. **Geometry of optimization walls.** Classify complete fans that admit polynomial-cost dominating curvature, and determine sharp $\kappa$ for natural families and products. The intrinsic order, minor monotonicity, Coxeter calibrations, generic planar lower bound, and strict gap from VEF give a new class of geometric resource problems rather than a catalog of individually hard polytopes. Seek geometric obstructions to a small positive host that do not depend on cancellation or on the values of $h_P$.
2. **Tropical/toric and arrangement topology.** For rational fans, the refinement relation corresponds to toric modifications; define and study the cost of such refinements via extensions. Investigate the signed resonance fan's intersection lattice, oriented matroids, characteristic polynomials and arrangement cohomology to find what constrains positive curvature lift complexity. NFCR would force superpolynomial $\kappa$ of the universal signed family (§6.2); that is a concrete prediction for arrangement geometry, not a claim that its present Betti-number formulas already prove lower bounds.
3. **Optimization and nonuniform computation.** The theorem would separate efficient computation from NP using only a canonical response object, yielding lower bounds for any exact max-plus-minus circuit for the listed support functions and for any virtual EF. It would replace the false program of inferring time hardness just from ordinary extension complexity. Develop complexity reduction tools using the face/projection order, characterize when curvature lower bounds lift to other proof or circuit models, and study how known efficient optimizers realize their positive hosts. In particular a lower bound on EF proof length is not asserted to follow without additional work.

Each starting object and each conditional implication has been specified now. The eventual classification of fans and cohomological/lift relations is a research program, not a mathematically guaranteed calendar of a hundred years.

## 8. Literature firewall and most dangerous falsification

* Hertrich–Loho, [Neural Networks and (Virtual) Extended Formulations](https://arxiv.org/abs/2411.03006), final [SIAM publication](https://epubs.siam.org/doi/10.1137/25M180130X): define virtual extension complexity, relating circuit expressivity to convex geometry. Their section on summands (Theorem 4.7 in the preprint) already observes that a cheap host can have a high-complexity summand. This is a critical antecedent, not something discovered anew here. We formulate the precise host-only normal-fan invariant and the correlation-family conjecture knowing that it deliberately discards information.
* [Black–Hertrich–Kober–Loho, Two Linear Programs are Better than One](https://arxiv.org/abs/2610.15909), October 2026: strong separations between ordinary and virtual EF and exponential matroid virtual-EF lower bounds. These claims make the strict-loss test especially relevant; the article is recent and not independently audited here.
* [Kolman–Koreček–Tiwary, Virtual extended formulations from efficient optimization](https://arxiv.org/html/2612.21167v1), December 13, 2026 Theorems 1.1, 1.2, 5.1: essential external theorem for the strict implication. §1.3 discusses concurrent integer-case results. We explicitly condition our new reduction on its validity and do not claim to have independently checked its long circuit construction.
* [Goemans, Smallest Compact Formulation for the Permutahedron](https://math.mit.edu/~goemans/PAPERS/permutahedron.pdf), [Fiorini–Rothvoß–Tiwary, Extended formulations for polygons](https://arxiv.org/abs/1107.0371), and [Fiorini et al., Exponential Lower Bounds for Polytopes in Combinatorial Optimization](https://arxiv.org/abs/1111.0837): inherited sorting-network construction, reflection formulations, and face/projection reductions. The recent [2026 lower bounds for linear and semidefinite formulations and approximations via bounded independence](https://arxiv.org/abs/2612.35578) concern formulations of the original feasible set/approximation families, not arbitrary positive curvature dominators; their lower bounds cannot be substituted for the new conjecture.
* [Kühne, Universality of the Resonance Arrangement and Its Betti Numbers](https://link.springer.com/article/10.1007/s00493-023-00006-x) supplies the relevant arrangement antecedent. Targeted search through 27 December 2026 did not locate the exact normal-fan refinement lower bound on the correlation family or its Hessian domination formulation as a named conjecture. Finding an exact antecedent requires reclassifying priority, not defending the Original label at all costs.

**Kill path:** construct a polynomial-size extended formulation (arbitrary real parameters allowed) of a host whose normal fan refines the correlation fan. A more structural kill is a polynomial-size host of the universal signed or unsigned subset-sum arrangement. The older positive permutahedron examples warn that a cheap host of a very complicated summand is possible. Counting walls, counting original feasible points, or exhibiting a slack-rank lower bound at the original polytope does not answer this question. Attack both primal directions: look for such a host via projections of compact high-dimensional polytopes; seek a new lower invariant of *all refinements* via positive curvature, oriented arrangements and geometric minors.

**Honest ranking:** speculative SSS* impact nomination. This round achieves the requested conjunction in the precise sense of a canonical geometric invariant plus a strict conditional implication to a stronger nonuniform separation than P≠NP. The core superpolynomial curvature lower bound is nevertheless completely open, and the December 2026 conversion theorem is an explicit external dependency. We have not proved a millennium result, established historical priority, or shown that the full post-proof program has the scale of Langlands; there is no SSS+ certification.
