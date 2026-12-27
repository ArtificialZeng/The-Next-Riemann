# Fixed-rank holonomy atlas: uniform approximation is a theorem, not a new conjecture

The coupled object is a genuine finite cover (or finite group action) together with an arbitrary unitary flat coefficient system. Its large-rank boundary differs sharply from its fixed-rank regime. This is a positive theorem and a pre-flight anti-subsumption result; it does not nominate a new open flagship.

## 1. Typed definitions

Let Γ be finitely generated and X a finite connected CW complex with fundamental group Γ, and use cellular matrices over CΓ in chosen lifted cell bases. A finite transitive Γ-set Y_i=Γ/K_i of size d_i defines a genuine cover X_i. Write π_i for the permutation representation on C[Y_i] and π_i^0 for the orthogonal complement of the constant vectors. In all trace-limit assertions assume d_i→∞ and Farber convergence: d_i^{-1}#Fix(g,Y_i)→0 for every g≠e. The normal cofinal residual chains used below satisfy this assumption. We do not replace genuine actions by arbitrary partial maps when discussing topology.

Let σ be an arbitrary homomorphism Γ→U(r), with r finite, not necessarily irreducible. Its restriction to K_i is the coefficient system on X_i. For A=∑_g A_g g in M_{b×a}(CΓ) (finite support), define
$$ A_{i,\sigma}=\sum_g A_g\otimes \pi_i(g)\otimes\sigma(g),\qquad A_{\infty,\sigma}=\sum_g A_g\otimes\lambda_\Gamma(g)\otimes\sigma(g). $$
For the new part replace π_i by π_i^0. These matrices act between a and b cellular factors. Normalize finite traces by d_i r (or (d_i−1)r for new sector), keeping the cell-factor trace unnormalized; then the spectral measure of A* A has total mass a. The finite-cover identification is induced representation: Ind_{K_i}^Γ(σ|_{K_i})≅C[Y_i]⊗σ. Explicitly a choice of sheet lift identifies the coefficient fiber with C^r via σ of that lift; equivariance gives exactly the diagonal tensor action. Different choices are unitary gauges. Constants and their orthogonal complement split as invariant summands even after twisting. No exterior bundle construction or continuum limit is needed.

## 2. Exact universal absorption and rank-uniform moment convergence

**Theorem 1.** For every unitary σ the universal operator A_{∞,σ} is unitarily equivalent to A_∞⊗I_r. For any Farber sequence, normalized spectral measures of A_{i,σ}* A_{i,σ} converge weakly to the untwisted regular spectral measure, **uniformly over all σ and all ranks r**, even if σ is chosen after observing the cover.

Proof. Define the unitary on ℓ²Γ⊗C^r by U(δ_h⊗v)=δ_h⊗σ(h)^{-1}v. Then
U(λ(g)⊗σ(g))U^{-1}(δ_h⊗v)=δ_{gh}⊗v.
This conjugates every matrix coefficient simultaneously. The trace per unit cell is preserved (at δ_e, U is identity on the fiber), so normalized trace and spectral law are exactly independent of σ upstairs.

For the finite approximants every word has the exact scalar normalized tensor trace
$$ \operatorname{tr}_{d_i r}(\pi_i(g)\otimes\sigma(g))=\operatorname{tr}_{d_i}(\pi_i(g))\operatorname{tr}_r(\sigma(g)). $$
For g=e it is one, and otherwise its absolute value is at most d_i^{-1}#Fix(g,Y_i). Expanding any fixed moment of A* A into finitely many words proves convergence uniformly over all σ,r. The norm of A is at most ∑||A_g|| for every model, so all spectral measures are carried on one fixed compact interval. Polynomial approximation of each fixed continuous test on that interval proves the asserted uniform weak convergence. The new part has word trace (Fix(g)−1)/(d_i−1), with the same conclusion. □

This theorem already identifies every normalized finite-frequency trace moment or continuous spectral test of the coupled law. It does not control vanishing mass of exceptional small eigenvalues; replacing weak convergence by a determinant limit without a tail estimate is invalid.

## 3. Uniform all-holonomy fixed-rank approximation, even for moving parameters

**Theorem 2.** On a genuine Farber sequence, for every fixed r and fixed group-ring A, one has
$$
\sup_{\sigma\in\operatorname{Hom}(\Gamma,U(r))}
\left|\frac{\operatorname{rank}_{\mathbb C}(A_{i,\sigma})}{d_i r}-\operatorname{rk}_{\Gamma}(A)\right|\longrightarrow0.
$$
Consequently all normalized twisted cellular Betti numbers converge uniformly over Hom(Γ,U(r)) on such covers. This holds in characteristic zero; it is not a mixed-characteristic Lück assertion.

Two established inputs are used explicitly: [Boschheidgen–Jaikin-Zapirain, Twisted L²-Betti numbers for sofic groups, BLMS 2024](https://doi.org/10.1112/blms.13050), Theorem 1.1 (the rank of an arbitrary finite-dimensional complex GL_r twist scales by r), and their Theorem 2.1, the characteristic-zero sofic rank approximation of Jaikin-Zapirain 2019. The [authors' actual PDF](https://andreijaikin.wordpress.com/wp-content/uploads/2024/03/twistedl2bettinumbers24011.pdf), pp.2–4, gives these statements for arbitrary complex coefficients, not merely algebraic representations. Genuine Farber covers supply a sofic approximation of Γ. The following uniformity step is proved here.

Let V=Hom(Γ,GL_r(C)), identified with an affine algebraic subset of GL_r(C)^s for a finite generating set. Even for infinitely many relations the relation ideal is finitely generated by Noetherianity (one may use auxiliary inverse matrix variables). There are finitely many irreducible components V_j. For each finite i, rank A_{i,σ} is a function of σ whose upper rank strata are given by nonzero minors; entries are regular functions on V. On each V_j the maximum rank for that i is attained on a nonempty Zariski-open subset, hence on a Euclidean open dense subset of its smooth locus. Intersect these countably many sets for all i. The smooth locus of the irreducible complex variety is a nonempty locally compact Baire space (for a zero-dimensional component the assertion is direct); therefore one point σ_j^* in each component maximizes *every* finite rank simultaneously. It need not be unitary; this is why the arbitrary-complex result is essential.

For every σ belonging to V_j,
$$ \operatorname{rank}(A_{i,\sigma})\le\operatorname{rank}(A_{i,\sigma_j^*}). $$
For each one of the finitely many fixed σ_j^*, Theorems 2.1 and 1.1 above give normalized rank limit rk_Γ(A). Taking the finite maximum gives the desired uniform limsup bound. For the reverse inequality on unitary σ, Theorem 1 proves uniform weak spectral convergence. Approximate 1_{(0,∞)} from below by continuous nonnegative functions vanishing at zero, bounded by one (for example min(1,t/ε)). Their integrals converge uniformly to the regular integrals, which increase to rk_Γ(A) as ε↓0. Thus the liminf of the infimum of normalized ranks is at least that value. □

For cellular chains, rank-nullity gives b_j(X_i;σ|K_i)/(d_i r)=c_j−rk_i(∂_j)−rk_i(∂_{j+1}), with the above normalization for ranks. Apply the finitely many matrix estimates. The same fixed-rank statement for the new part differs by O(1/d_i), since the old summand dimension is bounded by c_j r. This argument relies on genuine Γ actions; no moving characteristic, nonunitary uniform lower bound, or unbounded rank is inferred.

**Corollary 2.1 (uniform unweighted near-zero tail).** For Δ=A* A (or a cellular positive Laplacian) the kernel masses converge uniformly at fixed rank. For a continuous nonnegative cutoff f_ε that equals one on [0,ε], zero on [2ε,∞), bounded by one,
$$ \lim_{\epsilon\downarrow0}\limsup_i\sup_{\sigma\in\mathrm{Hom}(\Gamma,U(r))}
\frac{\#\{0<\lambda(\Delta_{i,\sigma})\le\epsilon\}}{d_i r}=0. $$
Indeed bound the positive eigenvalue count by the trace of f_ε minus kernel mass, use the uniform limits and then dominated convergence. For full cellular Laplacians one can use A=(∂_j, ∂_{j+1}^*) as a stacked rectangular matrix with the relevant domains and apply the same theorem. This is an unweighted spectral tail, not logarithmic uniform integrability.

## 4. Uniform fixed-rank strong convergence

**Theorem 3.** Suppose a sequence of finite-dimensional unitary representations ρ_i (not necessarily covers) converges strongly to λ_Γ in the sense that for each scalar group-ring element a, ||ρ_i(a)||→||λ(a)||. Then for every fixed A and fixed r,
$$ \sup_{\sigma\in\operatorname{Hom}(\Gamma,U(r))}
\left|\left\|\sum_g A_g\otimes\rho_i(g)\otimes\sigma(g)\right\|-\|A_\infty\|\right|\longrightarrow0. $$
No independence of σ and ρ_i is required for bounded fixed rank.

First scalar strong convergence yields an isometric *-homomorphism of C*_r(Γ) into the product C*-algebra ∏ B(H_i) modulo its c₀-sum: on group-ring elements use (ρ_i(a)) and the quotient sup-limsup norm. Complete by continuity. An injective C*-homomorphism is completely isometric (apply injectivity and spectral permanence to each matrix algebra; the amplification kernel is zero entrywise). Fixed-size matrix amplification of the quotient is the same product/ideal quotient for the finite matrix blocks. Hence the limsup norm of every fixed matrix-coefficient polynomial equals its regular norm; applying the same argument to *every* subsequence gives actual convergence. Rectangular coefficients can be embedded as corners of square blocks. Absorption from Theorem 1 makes the limit ||A_∞|| independent of fixed σ.

Next Hom(Γ,U(r)) is compact, as a closed subset of a finite product of U(r). On its finite support coefficient images, the model norms differ by at most ∑||A_g||·||σ(g)−τ(g)||, uniformly over i. For each ε choose a finite net, use pointwise amplification at its finitely many centers, and then extend to the entire compact parameter space. This proves uniformity and applies also to moving σ_i chosen adversarially after ρ_i. □

The same proof works for any continuously varying fixed finite-size coefficient polynomials on a compact parameter set. If the untwisted regular positive operator B=A* A has a strictly positive lower spectral bound, fixed-rank strong convergence gives a uniform gap in the finite twisted models: choose C larger than all upper norms and apply the theorem to I−B/C; its regular norm is strictly <1. For Farber strong new parts, Theorem 1 then gives uniform normalized log determinant and inverse traces by continuous calculus on a compact interval avoiding zero. This is a rigorous theorem-level implication from a scalar strong-convergence program; adding bounded rank as a second open pillar would be double-counting.

No claim for the full old sector or unbounded matrix amplification is made. Both can fail sharply, as [correlated-holonomy-obstructions.md](correlated-holonomy-obstructions.md) proves.

## 5. Closed hyperbolic surfaces: all-rank topology is already determined

Let M be a closed oriented surface of genus g≥2 and M_i a connected cover of degree d_i. For every unitary σ of arbitrary rank r, including r depending on i, b_0(M_i;σ|K_i) is the dimension of the K_i-invariant subspace, in [0,r]; by oriented Poincaré duality and unitarity, b_2=b_0. Cellular Euler characteristic is rχ(M_i)=r d_i(2−2g), so
$$ b_1(M_i;\sigma|K_i)=r d_i(2g-2)+2b_0. $$
In particular the normalized rank error in degree one is at most 2/d_i, and degrees zero and two at most 1/d_i, **uniformly even in growing rank**. The regular L² surface Betti numbers are 0,2g−2,0 by nonamenability/infinite volume for b₀, duality for b₂, and Euler identity. If σ has dense image in connected SU(r) in its defining representation, restriction to any finite index subgroup stays dense: its closure has finite index in the closure of Γ's image and hence must be the whole connected group (finite union of closed cosets gives an open subgroup). For r≥2, no invariant vectors remain. Thus the exact twisted Betti formula becomes b₁=r d_i(2g−2), and b₀=b₂=0, not just an asymptotic. The nontrivial nonabelian SU(2) family in the companion proof supplies actual examples.

For a triangulated oriented surface the regular cellular degree-zero Laplacian has spectral gap by nonamenability of its periodic lifted graph; degree two is dual to the degree-zero Laplacian on the dual graph. The duality is the signed orientation correspondence between primal 2-cells/edges and dual 0-cells/edges with unitary local systems. On strong cover new parts of fixed rank the uniform gap for both degrees follows from Theorem 3. In a finite Hilbert chain complex the positive degree-one spectrum is the union (with multiplicity) of the positive spectra of the two adjacent degree-zero and degree-two Laplacians, by decomposing C₁ into im ∂₂, im ∂₁*, and harmonic space; the nonzero singular values agree on source and image. The corresponding regular decomposition holds on closures (gaps ensure closed relevant ranges). Hence all degrees have uniform new-part pseudodeterminant approximation on surfaces under scalar strong convergence, using continuous test log away from zero, set to zero at the kernel. This statement concerns cellular spectra, not an unproved analytic heat-to-determinant transfer.

The lesson is decisive for Gate 5: the natural surface-topological bounded-rank projection already has no independent open pillar. The general fixed-rank Farber theorem above reinforces this beyond surfaces.
