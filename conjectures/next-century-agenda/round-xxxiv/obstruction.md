# Sharp boundary obstructions and anti-collapse tests

## 1. No globally 1-Lipschitz retraction even for a Euclidean ball

For n≥2 take three equilateral interior points x₁,x₂,x₃ of side s in a Euclidean ball. Write u_i=J(x_i), which are pairwise at sup distance s. The function

    u=(max_i u_i + min_i u_i)/2

is continuous and has sup distance at most s/2 from every u_i. If a global 1-Lipschitz P fixed each profile, P(u) would lie in all three Euclidean closed balls of radius s/2 centered at the vertices. Their intersection is empty: the identity

    (1/3) Σ_i |y−x_i|²=|y−c|²+s²/3

at the centroid c proves max distance≥s/√3>s/2. More generally a global Lipschitz constant of such a retraction must be at least 2/√3 (use a regular n-simplex to get sqrt(2n/(n+1))). This countermodel is in a domain where the full n-volume retraction theorem is proved. It shows the calibration property is genuinely weaker than impossible metric injectivity, and that n-dimensional Jacobians, not raw norm contractions, are central to the architecture.

## 2. A reversible Finsler gauge wall even with exact contact action and volume

This theorem is a concrete structural obstruction to removing the Riemannian restriction or attempting to reconstruct the metric from unrestricted cotangent symplectic equivalence. General Finsler nonrigidity is classical (Burago–Ivanov and Ivanov); the following explicit homogeneous generator gives an exact small deformation witness.

Let D be the closed unit ball in R^n, n≥2, with Euclidean co-norm H₀(x,p)=|p|. On T*D minus zero choose a smooth compactly supported base cutoff χ with ∇χ(x₀)=e₁ at an interior x₀. Let G(x,p)=χ(x)p₁³/|p|², homogeneous of degree one and odd in p. Its Hamiltonian flow Φ_t exists for small t on the slit bundle, is homogeneous under positive fiber scaling, and fixes a neighborhood of the boundary. To see uniform small-time existence and smooth dependence, pass to directions p/|p| and logarithmic radius: the resulting vector field is smooth on a compact angular/base set with bounded radial log derivative; it vanishes in the base collar. Homogeneity extends from the bounded cosphere to the full slit bundle. Anti-symplectic reversal R(x,p)=(x,−p) sends G to −G, so its pushforward of X_G equals X_G; hence Φ_t commutes with R. Euler homogeneity gives λ(X_G)=G, and Cartan's identity implies L_(X_G)λ=d(λ(X_G)−G)=0. Thus Φ_t^*λ=λ exactly.

Define H_t=H₀∘Φ_t. It is positive away from zero, 1-homogeneous, even, and its fiberwise squared Hessian is positive definite for sufficiently small |t| (compactness of the normalized cosphere; at t=0 it is the Euclidean identity times 2). It is therefore the co-norm of a smooth strongly convex reversible Finsler structure. Its cosphere and Reeb flow are exactly conjugate via Φ_t to the Euclidean ones, with boundary identity and equality of λ-actions and travel times. Small C² perturbations of a smooth simple Finsler metric on a compact strictly convex ball remain simple; equivalently the no-conjugate, endpoint map and boundary transversality properties are stable on the compact direction bundle (near glancing directions the metric is unchanged). Consequently the unique minimizing boundary-to-boundary geodesics have exactly the original Euclidean boundary distance for every pair. The canonical symplectic volume of the unit co-disc is also unchanged, as the domains are related by a symplectomorphism (the zero section has Liouville volume zero). Thus their Holmes–Thompson volumes are identical.

Nevertheless H_t² is not a quadratic form in p. At x₀, with Hamiltonian equations using i_X dλ=−dG,

    (d/dt)|_0 H_t(x₀,p)² = −2p₁⁴/|p|².

For every quadratic form Q the parallelogram expression Q(e₁+e₂)+Q(e₁−e₂)−2Q(e₁)−2Q(e₂) vanishes. For the displayed derivative it is (−1)+(−1)−2(−2)−0=2. It follows by differentiability that for all sufficiently small nonzero t the parallelogram identity fails at x₀. The co-norm is not Riemannian; no diffeomorphism can pull a Riemannian co-norm to it. We have an exact strict contact conjugacy, identical marked boundary distances and identical HT volume, without base-metric isometry.

This is stronger than adding a nonreversible exact one-form to a norm. It directly defeats the claim that even exact symplectic action data and volume, with no restriction on fiber geometry, reconstruct the underlying metric. It is not a counterexample to Riemannian ACR, which deliberately requires quadratic co-norms and Riemannian probes. The equality criterion in RC is orthogonality of ordinary Riemannian tangent metrics, not some assertion about all Finsler volume functionals.

## 3. Unfiltered action information loss

For T*T² with θ_i of period one, the domains (p₁/a)²+(p₂/b)²≤1 have the same exact completion and hence equivalent unfiltered wrapped Fukaya categories; the fiber generator has endomorphism algebra k[Z²] up to quasi-isomorphism by the classical cotangent-loop correspondence and generation theorem. Their symplectic volumes are πab, but a closed Reeb orbit of winding n=(n₁,n₂) has action sqrt(a²n₁²+b²n₂²): Hamiltonian velocities are p₁/a²,p₂/b², and requiring their period T displacements to be n gives the formula. Thus D_(1,1) and D_(2,1/2) have the same volume and unfiltered categories but different shortest nontrivial actions, 1 versus 1/2. Marked quadratic chord energies E(n)=½(a²n₁²+b²n₂²) instead recover the metric by polarization. This is why ACR binds the full endpoint/mark action geometry, not an unmarked categorical rank or scalar spectral statistic. It does not assert that every filtered Fukaya equivalence induces an isometry.

## 4. Simplicity and global pinching are real boundaries

One can construct a smooth metric on a disk with an expensive interior region inaccessible to minimizing boundary-to-boundary geodesics: arrange a conformal bump so a small central closed subdisk has distance to the boundary greater than the maximal boundary-arc length. Every path from one boundary point to another that enters that subdisk costs more than a boundary arc. Alter the metric in its interior by a positive conformal factor ≥1; no new shorter path is created and all previously minimizing boundary paths are unchanged. The two metrics have the same boundary distances and different volume. This familiar Burago–Ivanov obstruction precludes a universal Riemannian finite-boundary law without a visibility/minimizing assumption. Similarly Zoll metrics give geodesic-flow action equalities without Riemannian isometry; negative curvature in the ideal compact-quotient reduction is not replaceable by arbitrary closed dynamics.

The reconstruction conjecture does not require simple metrics to be close to symmetric, does not assume unverified ordinary Gamma I, and never derives Hodge, mirror or Floer generation from closed action data. Its actual anti-collapse gate is more modest: it couples boundary filling and marked-length rigidity through one affine action object and an inherited local calibration, while the property is stronger in formulation than endpoint uniqueness. We have not proved a literal logical separation from the conjunction of all existing inverse-geometry conjectures, nor that global strict minimality forces the existence of these retractions. Those are Phase 2 questions.


## 5. Strongest model-category separation: strict minimal filling without any retraction

The distinction from the existing endpoint program is not merely philosophical. Let N be an ordinary smooth solid torus embedded as a closed sufficiently small round tubular neighborhood of a circle in R³, equipped with its intrinsic Euclidean length metric. Its boundary is connected. By the classical Burago–Ivanov [Annals 2010 theorem](https://doi.org/10.4007/annals.2010.171.2.10) for smooth connected-boundary domains with metrics sufficiently close to Euclidean (in particular the Euclidean metric itself), N is a strict orientable minimal filling and boundary rigid. The newer thin-band slicing theorem gives closely related examples as well; the classical theorem suffices for this test.

Nevertheless, no continuous retraction P:C(∂N)→N with P J_N=id can exist, regardless of Jacobians or even Lipschitz regularity. Indeed for any fixed u₀ in that vector space,

    H(x,t)=P((1−t)J_N(x)+t u₀)

would be a continuous homotopy from the identity of N to a constant map. A solid torus deformation retracts onto a circle and has π₁=Z, so this is impossible. In particular a genuine affirmative orientable strict filling and boundary rigidity theorem need not provide an action-space retraction at all. The example uses a nonsimple target and therefore does not falsify the stated ACR axiom. It proves an exact structural *model-category separation* from the single-pillar endpoint property, and explains why the restriction theorem must use convexity rather than arbitrary compact subdomains. A corresponding non-implication on the full simple-manifold class remains open.
