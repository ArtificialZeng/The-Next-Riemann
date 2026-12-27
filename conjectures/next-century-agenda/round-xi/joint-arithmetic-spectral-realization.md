# Joint Arithmetic Spectral Realization (JASR)

**Original higher-dimensional conjecture, 27 December 2026.** Provisional SSS*-track research nomination, not a proved conjecture, a certified SSS achievement, or an SSS+ admission. No direct named Millennium-problem implication is claimed. The proposed independent structural bridge is between Galois arithmetic, multivariate potential geometry, and positive integral lattice spectral theory. The one-dimensional theorem is explicitly credited to prior work.

## 1. Canonical determinant-positive joint laws

Let K be a nonempty compact subset of R^d. For a Borel probability measure μ on K define tensor-log admissibility:

$$\forall k\ge1,\ \forall 0\ne F\in\mathbb Z[X_{j,i}:1\le j\le k,1\le i\le d],\qquad
\int_{K^k}\log|F(x_1,\ldots,x_k)|\,d\mu^{\otimes k}\ge0.\tag{1}$$

The integral is extended-valued; the positive part is bounded on compact sets. Write A(K) for these measures. It is not asserted that just k=1 suffices in higher dimensions, or that A(K) is a priori convex.

A totally real integral tuple a=(a_1,...,a_d) has algebraic integer coordinates, and every embedding of L=Q(a) has real images. Its uniform joint conjugate law is

$$\mu_a=[L:\mathbb Q]^{-1}\sum_{\sigma:L\hookrightarrow\mathbb R}\delta_{(\sigma a_1,\ldots,\sigma a_d)}.$$

Call a sequence generic if each fixed nonzero integral polynomial eventually does not vanish on its tuples (equivalently, on any conjugate). Let R(K) be the limits of generic single-orbit laws whose **every** conjugate eventually belongs to the δ-neighborhood of K for each δ>0. Degrees then tend to infinity by Northcott; this is not just approximation by mixtures or by a multiset allowing a few escaped conjugates.

**JASR conjecture.** For every compact K⊂R^d,

$$\boxed{R(K)=A(K).}$$

The inclusion R⊆A, the full d=1 case, the critical-box theorem, functoriality and the lattice equivalence are proved here. Only the converse for general d>=2 is new conjectural territory. In particular the formulation would characterize limiting joint arithmetic spectra by one intrinsic positivity law rather than by existence of possible unrelated scalar roots.

## 2. Exact unconditional necessary direction, including mixed laws

**Theorem 1.** If μ_1,...,μ_k are limits of bounded generic integral orbit sequences (the blocks may have different dimensions), every nonzero integer polynomial F in their blocks satisfies

$$\int\log|F|\,d(\mu_1\otimes\cdots\otimes\mu_k)\ge0.$$

For k=1 and orbit O_n, the product of F(a) over a∈O_n is a nonzero rational integer for late n: it is an algebraic integer invariant under the absolute Galois group. Hence the orbit-normalized log is nonnegative. Upper semicontinuity of log|F|, bounded above on the common compact support, passes the inequality to the limit.

Assume the claim for k−1 blocks. Regard F as a polynomial in the last k−1 blocks with coefficients in Z[x_1]; choose one nonzero coefficient g. By genericity g(a)≠0 for every a in a late first-block orbit O. Thus

$$G_O(x_2,\ldots,x_k)=\prod_{a\in O}F(a,x_2,\ldots,x_k)$$

is nonzero and its coefficients, invariant algebraic integers, are integers. Induction gives a nonnegative log integral of G_O against the other limit measures, exactly |O| times the log integral of F against μ_O⊗μ_2⊗...⊗μ_k. No undefined subtraction of infinite quantities occurs: positive parts are bounded, and the sum has finite negative part. Take the limit superior in the first orbit. This proves the result using independent Cartesian products, without assuming disjoint fields or equidistribution of coupled Galois suborbits.

In particular R(K)⊆A(K). Any sequence converging to an admissible μ is automatically generic: infinitely many f(a_n)=0 would put the limit entirely on the closed zero locus of f, contradicting (1). Every polynomial projection f_*μ for nonconstant f∈Z[x] has log energy >=0, by testing f(x)−f(y). Thus it is atomless and its support has univariate logarithmic capacity at least 1.

For distinct monomials m_1,...,m_N the generalized Vandermonde determinant det(m_i(x_j)) is a nonzero integer polynomial (linear independence of the functions allows choosing points with invertible evaluation matrix). Hence its joint log integral is nonnegative. In particular the supremum of its absolute value on K^N is >=1, giving multivariate determinant/transfinite-diameter constraints across monomial sets, in addition to scalar projection constraints. The tests also exclude support on even a real-coefficient algebraic hypersurface: approximate large scalar multiples of its finite coefficient vector simultaneously by integer vectors with error arbitrarily small (Dirichlet or pigeonhole on a torus). On that support the resulting nonzero integer polynomial has uniformly arbitrarily small absolute value, contradicting (1).

## 3. Exact critical-cube rigidity (all dimensions)

Let ρ be the arcsine law dx/(π√(4−x²)) on [-2,2].

**Theorem 2.** A([-2,2]^d)=R([-2,2]^d)={ρ^⊗d}. In particular no dependent joint law on this critical cube can pass all tensor tests, even when each marginal is arcsine.

Lift μ on the cube to ν on the torus T^d by x_i=z_i+z_i^{-1}, choosing the inverse signs independently and uniformly (at branch endpoints there is just one possibility). The lift is invariant under each coordinate inversion. Take any nonzero integral character χ=z^m, m∈Z^d\{0}, and t(z)=χ+χ^{-1}. The nonzero Laurent polynomial P(z,w)=t(z)−t(w) has a norm under the 2^{2d} independent inversions of all coordinates in both blocks. This nonzero norm is invariant and integral, therefore equals a polynomial in x_i=z_i+z_i^{-1}, y_i=w_i+w_i^{-1} with integer coefficients (the invariants of Z[z,z^{-1}] under inversion are Z[z+z^{-1}], by the monic Chebyshev recursion; iterate).

The k=2 test and invariance give

$$0\le 2^{2d}\iint\log|t(z)-t(w)|\,d\nu(z)d\nu(w).$$

Let η=χ_*ν; global inversion makes η inversion-symmetric. For u,v on the circle the elementary identity

$$|(u+u^{-1})-(v+v^{-1})|=|u-v|\,|u-v^{-1}|$$

shows the last integral is twice the circle log energy I(η). This energy satisfies

$$I(\eta)=\iint\log|u-v|\,d\eta(u)d\eta(v)=-\sum_{j\ge1}\frac{|\widehat\eta(j)|^2}{j}\le0.$$

For clarity, for 0<r<1 the integral of log|1−ru/v| equals the uniformly absolutely convergent Fourier sum −Σr^j|η̂(j)|²/j. Its limit is I: the upper inequality follows by the reverse Fatou inequality (kernels bounded above by log2), and the lower inequality by |1−rz|²=(1−r)²+r|1−z|²>=r|1−z|² on the unit circle. Equality holds only when every nonconstant Fourier coefficient vanishes, i.e. Haar measure.

Thus η is Haar for every nonzero character χ; all nonzero torus Fourier coefficients of ν vanish. Fourier uniqueness forces ν to be full product Haar, hence μ=ρ^⊗d. Conversely it is realized by the explicit orbits below. The theorem uses no recent conjecture and is an exact joint independence law from arithmetic positivity, not an assumption of independent coordinates.

## 4. Exact nondegenerate realizations

### A. Full-dimensional independent critical law

For every n choose distinct odd primes p_{i,n}→∞ and α_i=ζ_{p_i}+ζ_{p_i}^{−1}. The real cyclotomic fields for distinct prime conductors are linearly disjoint, by the Chinese remainder factorization of the full cyclotomic Galois group. Their joint orbit is exactly the product of scalar orbits, and its law tends by Riemann sums to ρ^⊗d.

Genericity follows from absolute continuity of the limit, since a proper polynomial zero set has Lebesgue measure zero and infinitely many vanishing entire orbits would force the limit onto that set. All conjugates stay in the cube. Independently, every integral polynomial test on independent copies of ρ lifts to a nonzero integral Laurent polynomial on a torus, whose log integral is its logarithmic Mahler measure and is nonnegative: iterate one-variable Jensen, first obtaining at least the Mahler measure of a nonzero leading coefficient Laurent polynomial, then induct to the integer scalar case. This is a second, purely positive derivation of tensor admissibility.

### B. Full-dimensional nonlinear correlated law

In dimension two take the preceding tuple (α,β), and apply T(x,y)=(x,y+x²). Its inverse is the integral polynomial (u,v)→(u,v−u²); it preserves the generated field, and a single joint orbit maps exactly to a single joint orbit. Its limit is the law of (X,Y+X²), X,Y independent arcsine. It has full-dimensional support and Cov(X²,Y+X²)=E X⁴−(E X²)²=6−4=2. In particular it is not a product measure or a law confined to an algebraic curve. The positivity survives a genuinely nonlinear coordinate change.

### C. Full-dimensional correlated, nonabelian Galois model

Let γ be a root of f(t)=t³−4t+1. Rational root test and discriminant 229>0 nonsquare show f irreducible, three distinct real roots, and S_3 Galois splitting field M. Its only nontrivial abelian Galois subfield is Q(√229), ramified at 229. Choose distinct large primes p,q both different from 229, with α=2cos(2π/p), β=2cos(2π/q). Their real cyclotomic fields have abelian compositum F, unramified at 229; hence M∩F=Q and the normal fields are linearly disjoint.

Set a=α+γ and b=β+γ². The sums α_i+γ_j of embeddings are all distinct: equality would make a cyclotomic difference equal to a γ difference in M∩F=Q. A nonzero γ difference is not rational, since a transposition switches its sign. Thus Q(a)=Q(α,γ) by degree and Q(a,b)=Q(α,β,γ), as b recovers β from γ. The uniform joint orbit consists exactly of the independent products of the p,q cyclotomic embeddings and the three real γ embeddings, transformed by (α_i,β_l,γ_j)→(α_i+γ_j,β_l+γ_j²). Its Galois closure contains M, hence has a nonabelian quotient S_3 for every p,q. As p,q→∞ the joint law is the mixture over γ roots of the translated product arcsines, with full-dimensional support and Cov(a,b) in the limit equal to Cov(γ,γ²)=Eγ³=−1 (trace γ=0, γ³=4γ−1). All test inequalities follow by Theorem 1 since the full-dimensional mixture is generic. This model is not an abelian-orbit-only construction. The operators in Section 6 are commuting; nonabelian descent does not mean noncommuting operators.

## 5. Unconditional obstacle: marginal positivity alone is false

Let X=2cos θ, Y=2cos(θ+δ) with θ uniform and 0<δ<1/4. Each marginal is arcsine but |X−Y|<=4sin(δ/2)<1. The polynomial x−y violates (1) for k=1. In fact any totally real integer tuple with every conjugate sufficiently close to this support must have a=b, since all conjugates of a−b have absolute value <1 and a nonzero integer norm is impossible. This cannot approximate the non-diagonal joint law. Thus a product of separately admissible marginal conditions cannot be the proposed theorem. The model addresses the dependence constraint rather than reducing the problem to d one-dimensional capacities.

## 6. Canonical integral lattice spectral dictionary (unconditional)

For a totally real integral tuple a generating L=Q(a), the ring O_L is a lattice with positive-definite integral trace form B(u,v)=Tr_{L/Q}(uv). Multiplication by a_i gives commuting lattice endomorphisms self-adjoint for B. In the embedding decomposition L⊗R≈R^[L:Q] their joint spectrum is exactly the single orbit, each embedding once. For a nonzero polynomial evaluation at k independent copies, the operator F on tensor powers is integral, so its nonzero determinant is an integer. The normalized log absolute determinant is exactly the empirical mixed test integral.

Conversely let commuting integral lattice endomorphisms be self-adjoint for some positive-definite rational form and have irreducible common Q-module. Their generated Q-algebra is commutative reduced by simultaneous real diagonalization, hence a product of number fields. Faithful irreducibility forces one field L and a one-dimensional L-module. All embeddings real by self-adjointness, and each element a_i is integral by its monic integral characteristic polynomial. Thus the joint spectral measure is exactly μ_a. This is an equality of arithmetic realizability and positive commuting integral lattice spectra, not necessarily of spectra of ordinary symmetric integer matrices with **fixed standard Euclidean form**; the latter is a stronger different problem (Estes/Guralnick).

The proposed converse therefore predicts which joint probability distributions are limits of irreducible positive integral lattice spectra, not merely a list of algebraic-number approximations.

## 7. Exact functoriality and conditional computation / classification implications

For any dominant integral polynomial map φ:R^d→R^e, its pushforward carries A(K) inside A(φ(K)): pull back any nonzero test under φ^×k, nonzero by dominance. It carries R(K) inside R(φ(K)): pushing a transitive orbit gives a uniform transitive image (all fibers equal size), dominance preserves genericity, and all conjugates approach the image compact by uniform continuity on bounded sets. For integral polynomial automorphisms both are equalities.

Theorem 1 shows all mixed tensor inequalities for any family of realized measures. **Conditional on JASR**, A(K)=R(K) is convex: any mixture of realized laws passes all tests by expanding its tensor power into mixed products; JASR yields one generic orbit sequence realizing it. This is not the trivial disjoint union of finite orbit lists.

A(K) is weakly compact, since probability measures on K are compact and product weak convergence and upper semicontinuity of log|F| make every nonnegative superlevel set closed. Enumerate all tensor tests (countably many) and let A_m impose the first m. These are nested compact sets. If A(K) is empty, some finite A_m is empty by compactness. Otherwise for any continuous cost c the minima over A_m increase to the minimum over A(K): take minimizing measures along a subsequence and pass to the compact limit, satisfying each fixed test. No computable convergence rate or finite-dimensional linear programming dual is asserted.

**Conditional on JASR**, this yields all the following exact consequences:
- the minimum of every continuous joint spectral cost over admissible measures equals the optimum asymptotic orbit average, attained as the limit of one generic arithmetic orbit sequence;
- failure of existence of a generic all-conjugate approximation in neighborhoods of K has a finite family of obstructing tensor positivity tests (infeasible on all probability measures on K);
- the same canonical constraints characterize the joint spectral laws of irreducible commuting positive integral lattice systems and remain compatible with polynomial changes of arithmetic observables.

The arithmetic and lattice descriptions are already unconditionally equivalent; the deep conjecture is their exact converse from intrinsic determinant positivity. This is a classification/variational principle, not an assertion that old Clay problems automatically follow from it.

## 8. Dimension one is known; literature firewall

Smith, [Algebraic integers with conjugates in a prescribed distribution](https://annals.math.princeton.edu/2024/200-1/p02), Annals 200 (2024), 71–122, [Theorem 1.5](https://arxiv.org/pdf/2111.12660v2), treats a compact real subset with capacity >1 and at most countably many components; single-variable integral-polynomial log tests characterize limiting root measures of distinct monic irreducible integer polynomials in the set.

For the neighborhood version here this settles d=1. The two-block test x−y gives cap(K)>=1. The closed δ-neighborhood K_δ is a finite union of intervals and has capacity >1: for R>=max_{x∈K}|x|>0, it contains the dilation (1+δ/R)K, and logarithmic capacity is homogeneous. Apply Smith on each K_δ and diagonalize with δ↓0 and degrees increasing (bounded conjugates and Northcott exclude bounded degrees for infinitely many distinct polynomials). Positivity of μ makes the resulting sequence generic. Conversely necessity is Theorem 1. Even single-block scalar tests imply all multi-block scalar tests, by applying Smith on a sufficiently large containing interval and then Theorem 1. More generally tensor polynomials that factor through one scalar integral polynomial observable per block already satisfy the mixed inequalities if their scalar pushforwards pass Smith's tests; this does not establish the general tensor constraints.

Thus the central new target is **d≥2**, simultaneous joint realization with all-block determinant inequalities and exact all-conjugate control. It is not a reassertion of the one-variable theorem, nor does it claim that multi-block tests are strictly stronger than k=1 in d≥2 (that is an open separation question here).

Nearby literature:
- Serre, *Distribution asymptotique des valeurs propres des endomorphismes de Frobenius* and the scalar logarithmic resultant framework in Smith's references.
- Levenberg–Londhe, [Around Fekete's Theorem](https://doi.org/10.1007/s11118-025-10262-9), 2025/26, treats conjugates near planar compact sets while controlling heights and limits; it does not formulate this single-orbit joint tensor-lattice converse.
- [A Dynamical Fekete–Szegő Theorem, 2026](https://arxiv.org/abs/2603.01684) concerns complex scalar compact sets, Julia sets and dynamical heights; these are not joint real integral-tuple spectra.
- [Mutually asymptotic Fekete sequences](https://doi.org/10.1007/s00208-024-03088-0) treats pluripotential Monge–Ampère equilibrium and determinant maximization, without the arithmetic single-orbit converse for *all* admissible laws.
- Estes and Guralnick, [Eigenvalues of symmetric integer matrices](https://www.sciencedirect.com/science/article/pii/0022314X92900946) and [minimal polynomials of integral symmetric matrices](https://www.sciencedirect.com/science/article/pii/002437959390237I): fixed standard Euclidean integral symmetric realization is distinct from the trace-lattice dictionary. No such fixed-standard-lattice converse is inferred.

A focused 2025–26 search found no exact matching higher-dimensional all-tensor orbit-realization statement; this is **not a global priority certification**. Classical arithmetic sectional/Fekete–Szegő capacity existence, point equidistribution, and scalar Smith realizability are not being claimed as inventions.

## 9. Four early-kill tests and most dangerous failure

1. **Abundance:** small sections and CRT are allies, not contradicted. Every bounded generic arithmetic orbit limit automatically satisfies positivity by norms. No degree-independent height gap is imposed.
2. **Oscillation/decoupling:** tests are upper semicontinuous norm inequalities, not pointwise limits of signed tensors. They include all independent tensor powers; the critical cube theorem explicitly excludes fake marginal mixtures.
3. **Degeneration:** d≥2 is genuinely joint, with full-dimensional correlated nonlinear and nonabelian Galois examples even on affine A^d inside P^d of Picard rank one. The critical cube's singleton law is a proved boundary phenomenon, not a collapse of the overall theory.
4. **Dual bridge:** the implication tree to convexity, variational completeness, finite-obstruction and positive-lattice joint spectral classification is self-contained conditional on the sole new converse. This creates a quantitative classification agenda across arithmetic, potential geometry, and operator spectra. **No named Millennium or Langlands-equivalent problem has been rigorously reduced**; that limits the present grade.

Most dangerous falsifier: a tensor-admissible μ with no generic all-conjugate single-orbit approximation, perhaps due to hidden congruences and integrality of Chow configurations, or conditions on *coupled Galois suborbits* not captured by independent-block tests. A particularly crisp target is two internally admissible laws μ,ν with a negative mixed tensor integral: at least one would fail realizability by Theorem 1, hence refute JASR. Another test is failure to keep every conjugate near the support despite approximating moments. Do not hide such failures by convexifying or allowing outliers.

## 10. Post-proof century programme

If the conjecture were proved tomorrow, the equality would not itself compute the admissible class. Three ensuing concrete research lines are:

1. **Arithmetic classification:** identify extreme joint spectral states, classify possible correlated laws, derive effective construction under number-field or Frobenius constraints, and identify relationships among independent versus coupled Galois suborbits.
2. **Multivariate potential theory:** determine which interpolation determinants, energies and polynomial projections actually suffice; develop the finite-obstruction hierarchy and estimates for rates, stability, and compact sets with mixed arithmetic-capacity regimes.
3. **Integral spectral computation:** compute optimal joint costs and associated lattice spectral approximants; distinguish intrinsic positive trace-lattice realization from fixed standard lattices; test extensions to noncommuting operators only as separate future problems.

These are specific research programmes implied or motivated by the new dictionary, not an assertion of guaranteed historic standing. The exact d>=2 tensor positivity converse is the only conjecture in this manuscript.

**Assessment:** third active flagship **SSS*-track candidate**, speculative and lower confidence than QLPE/CSSC. It earns continued flagship-track effort for the independent exact duality, proven necessity, sharp multivariate boundary rigidity, and nondegenerate nonabelian model. It does not yet earn an unqualified SSS* nomination or SSS+ certification: sufficiency, global novelty, and stronger independent major-problem consequences remain open.
