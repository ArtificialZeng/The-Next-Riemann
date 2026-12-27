# MEGA-macro — final Campaign VII statement

**Status:** Campaign VII final. Original moving-arc MEGA is refuted. The fixed-positive-arc repair below is admitted as Master Open Flagship #11, SSS* research track, provisional Open *. SSS+ anti-collapse unearned; no theorem certification.

The model is not stipulated to be Gaussian. The new mechanism is transport to a common *ergodic* planar Helmholtz germ model across shrinking volume patches and fixed-scale geometrically admitted curve patches. Shell geometry plus ergodicity, proved in [helmholtz-rigidity.md](../round-xlii/helmholtz-rigidity.md), then enforces the entire fourth current. This is distinct from merely imposing the desired Wick moment identities or asserting separate QUE and restriction limits.

## 1. Canonical spaces and test norm

Let (M,g) be any closed connected oriented smooth Riemannian surface of strictly negative curvature. We restrict the proposed law to dimension two. Set probability volume dV/Vol(M), and normalize real exact eigenfunctions by

$$
-h^2\Delta_g u_h=u_h,\qquad \int_M |u_h|^2\,dV/\operatorname{Vol}M=1.
$$

Here h is inverse frequency (if λ denotes the Laplace eigenvalue, h=λ^{-1/2}). No averaging over an eigenbasis is built into the axiom; every unit vector in the real eigenspace is tested.

Write E for the Polish space of real smooth entire solutions F of (Delta_R²+1)F=0, with its local smooth topology. On C(B_R) (continuous functions on the closed Euclidean ball with sup norm) define W_{4,R} to be fourth Wasserstein distance: the infimum over joint laws of (E||F-G||_sup^4)^{1/4}. Use restriction of fields to B_R; no arbitrary choice of test basis. Let E_iso be the set of laws of stationary, translation-ergodic, rotationally invariant real F∈E with E F(0)^2=1 and finite fourth moments. This class is well-defined and nonempty: the Gaussian random plane wave is a member. No unknown continuum construction or matching theorem is an input. An interior elliptic estimate, followed by stationarity and integration, gives finite fourth moments of supnorm on every B_R. In fact Theorem 1 of the companion manuscript fixes the fourth point moment at 3 for all members. Their two-point kernel is J0(|v-w|): rotation invariance makes the probability spectral measure on S¹ uniform. Theorem 2 gives the joint third moments.

For a smoothly specified oriented orthonormal frame e at x, form the germ

$$
\Psi_{h,u}(x,e)(v)=u_h(\exp_x(h e v)),\qquad |v|\le R.
$$

The pushforward of a normalized geometric sampling measure W, with its frame, is μ_{h,u,W,R}. It is an actual probability measure on C(B_R), not an asymptotic Wigner distribution.

## 2. Admissible samplers: geometry first

For each M fix a finite smooth atlas with relatively compact subcharts covering M, a smooth oriented orthonormal frame field on a neighborhood of each subchart, and a radius cap r0 below the injectivity radius with every point covered by a subchart containing a ball of radius r0. Frame rotations may be any fixed smooth ones; their derivatives are not permitted to vary with h. Fix δ∈(0,1) and a fixed lower arc length r1>0 (with r1≤r0). A volume sampler is normalized Riemannian measure on any geodesic ball within a framed chart, with radius r in [h^{1−δ},r0]. Fixed balls of positive radius in this range are included. Charts and frame choices can be varied through any fixed finite collection.

A curve mark is a fixed smooth embedded co-oriented closed geodesic or curve H satisfying the standard microlocal reflection asymmetry of Toth–Zelditch ([1104.4531v2](https://arxiv.org/pdf/1104.4531), Definition 1). In detail: on unit covectors based at H let r_H reverse the normal component, preserving the tangential component. With G^t the geodesic flow and T_j the j-th nonzero transverse return time to the cross-section, exclude the union of the positive-measure coincidence sets

$$
r_H G^{T_j(x,\xi)}(x,\xi)=G^{T_j(x,\xi)}r_H(x,\xi)
$$

(on their common domain, with the induced Liouville cross-section measure). The time is the j-th nonzero return time of the first ray; its reflected ray need only return at that same time, possibly with a different return index k. This is essential, as proved in [lifted-seams.md](lifted-seams.md). These equalities must occur on a null set. Glancing and undefined returns are not included. This is precisely the cited phase-space reflection condition; a mere absence of a *global* involution is not sufficient. In the core axiom no curve is tested merely because it is a geodesic. Use the tangent-normal oriented frame on H and normalized length measure on any connected embedded subarc of length r in [r1,r0] contained in a frame neighborhood. The complete curve is covered by finitely many fixed arcs; smooth rotations of the adapted frame may also be used. The finite family of curves and all charts are fixed before h tends to zero. There is no uniformity over growing families of curves, bundle ranks, or arbitrary state-dependent sampling weights.

Asymmetry is a classical input test, not the desired quantum conclusion. There exist eligible nontrivial curves, including distance circles on hyperbolic surfaces by Toth–Zelditch §8 (so even if one hesitates on a particular geodesic the mixed sector is nonvacuous). The law applies to geodesic marks precisely when they satisfy the test. On a given manifold the curve tests can also be empty; bulk conclusions do not need them. Reflected geodesics on symmetric doubles are explicitly excluded.

## 3. Single central axiom

For each fixed M, δ, R and fixed finite collection of admitted samplers as specified above (the centers and radii/arc endpoints move), define the coupled defect

$$
\mathcal D_{M,\delta,R,r_1}(h)=
\sup_{u\text{ real normalized eigenfunction at }h}
\inf_{\nu\in\mathscr E_{iso}}
\sup_{W\text{ admitted sampler}}
W_{4,R}(\mu_{h,u,W,R},\nu|_{B_R}).
$$

The outer supremum is only over nonempty actual eigenspaces. It is finite for fixed h, δ,R, by boundedness and smoothness of the functions and by using the Gaussian model. Charts, marks and frame choices are understood in the notation. **MEGA-macro:** for every such fixed data,

$$
\lim_{h\downarrow0\text{ through the spectrum}}\mathcal D_{M,\delta,R,r_1}(h)=0.
$$

Compare the infimum-once, supremum-over-all-samplers order: the same ergodic germ law must simultaneously fit all moving centers, widths, classical marks, and field values on the entire probe ball. Its covariance is fixed intrinsically; its law beyond fourth order is not specified. It may depend on u,h,R,δ; do not require compactness of the full class of ergodic laws or claim that a limit of such laws stays ergodic. No convergence rate is asserted; the nonnegative defect itself is the joint quantitative observable. This is a conservative core, rather than a conjecture of infinite-order moment rates or logarithmic maximum bounds.

## 4. Exact conditional multiscale reductions

For each u,h choose an approximate minimizer ν with error at most D(h)+o(1); write ε_h for this bound. A W4 coupling and the triangle inequality in L4 show uniformly for all W and all v in B_R that

$$
\|u_h(\exp_x(h e v))\|_{L^4(W)}\le3^{1/4}+\varepsilon_h.
$$

For 1≤m≤4 and any v_i∈B_R, telescope a product, apply Hölder with exponents four (and account for unused factors by constants on a probability space). The resulting moment error is at most

$$
m\,\varepsilon_h(3^{1/4}+\varepsilon_h)^{m-1}.
$$

Approximate optimal couplings suffice if the infimum is not attained. For m=1,3 the reference moments vanish, and m=2,4 are respectively J0 and its Wick sum. The exact formulas follow from the unconditional planar theorem, not from inclusion of each target in the definition. This one estimate is used in each reduction.

### Pillar A: general surface microlocal QUE, including nonarithmetic surfaces

Take a fixed smooth oriented local frame e on a chart. The two-point formula at v_1=0,v_2=v gives, uniformly over fixed-radius admissible balls, the local average

$$
u_h(x)u_h(\exp_x(h e(x)v))\longrightarrow J_0(|v|).
$$

Here "local average" means integration over each normalized ball, not pointwise convergence. For any compactly supported smooth a in the chart, the weighted integral tends to J0(|v|) times ∫a dV/Vol. To see the passage from balls, for each fixed small r integrate the ball averages against a(y). Interchange integrals and write the resulting weight as ∫_{B_r(x)} a(y)/Vol(B_r(y))dV(y). On a compact chart this differs from a(x) by O(r), using a's Lipschitz bound and Vol(B_r(y))=πr²(1+O(r²)). Extend a by zero inside the frame chart. The error in the original product integral is O(r) uniformly in h: the map x↦exp_x(h e v) is a smooth near-identity local diffeomorphism with Jacobian 1+O(h), so the product has bounded L¹ by Cauchy–Schwarz. First h→0, then r→0.

For completeness here is the standard semiclassical identification, with the actual symbol made explicit. Let μ be a semiclassical measure of a subsequence of normalized u_h. Standard order-zero semiclassical calculus gives its existence, positivity, total mass one, and support |ξ|_g=1 by the eigenfunction equation. These classical tools can be seen by testing bounded compactly supported symbols, using the positive anti-Wick regularization with O(h) symbol error, and microlocalizing away from the zero set of |ξ|_g²−1 by elliptic division of the symbol by that nonzero function. In particular with a fixed cutoff equal to one near the unit energy shell, high-frequency tails away from the shell are O(h) in L² locally (iterate the parametrix if preferred).

Use coordinates on the chart and let F_{h,v}(x)=exp_x(h e(x)v); in coordinates F_{h,v}(x)=x+h e(x)v+O(h²), with all fixed-order derivatives. After the above energy cutoff b the operator u↦u∘F_{h,v} has kernel
$$
(2\pi h)^{-2}\int e^{i(F_{h,v}(x)-y)\cdot\xi/h}b(F_{h,v}(x),\xi)d\xi.
$$
This is an order-zero local semiclassical PDO with principal symbol b(x,ξ)exp(iξ(e(x)v)); the remainder is O(h) in L² by standard compact-symbol operator bounds (Taylor expansion in h, all ξ on compact support). Boundary chart cutoffs are identically one near supp a. Consequently the weighted integral just computed equals in the limit
$$
\int_{S^*M} a(x)e^{i\xi(e(x)v)}d\mu(x,\xi)
=\int_M a(x)J_0(|v|)\,dV/\operatorname{Vol}M.
$$
The exponentials as v ranges over R² separate unit cotangent directions and form a self-conjugate algebra, with constants. Together with a and a partition of unity they determine a measure on S*M by Stone–Weierstrass. The right side is exactly the Liouville probability measure. Thus every subsequential microlocal measure of a real eigenfunction is Liouville. For completeness, on the stated negative-curvature domain this implies **full complex QUE** as well, even in degenerate eigenspaces. For a normalized complex eigenfunction ψ_h=a_h+i b_h, the real and imaginary parts are real eigenfunctions and their squared norms sum to one. Passing to a subsequence and applying the real result to the normalized nonvanishing parts gives, for the semiclassical measures, μ_ψ+μ_{bar ψ}=2μ_L: the cross terms cancel exactly when the two quadratic forms are added. If either part has vanishing norm its bounded-operator expectations vanish. Both measures on the left are positive. Hence μ_ψ is absolutely continuous with respect to Liouville with density bounded by two. It is geodesic-flow invariant by the classical semiclassical commutator identity for the eigenfunction equation. Hopf's ergodicity of Liouville geodesic flow on a compact negatively curved surface then forces this density to be constant almost everywhere; total mass one fixes it to one. Thus no imaginary off-diagonal assumption is needed. This is general negative-surface QUE, including nonarithmetic surfaces, not just real density-one sequences. Only the core moment-germ axiom and mixed field predictions are explicitly real.

### Pillar B: conjectural subpower supnorm and all fixed L^p growth on surfaces

For any δ>0 use a volume ball B_r(x) around each x with r=h^{1−δ}, taken in one of the finite covering charts. The m=4 estimate gives

$$
\int_{B_r(x)}|u_h|^4dV\le C_M r^2(3^{1/4}+\varepsilon_h)^4.
$$

Rescale by h in normal coordinates at x. The equation is a uniformly elliptic second-order equation on a fixed ball with coefficients uniformly controlled and bounded zeroth-order term; the usual interior L⁴-to-L∞ estimate gives
$$
|u_h(x)|\le C_M h^{-1/2}\|u_h\|_{L^4(B_h(x))}\le C_M h^{-\delta/2}(3^{1/4}+\varepsilon_h).
$$
For the first inequality one may use the interior W^{2,4} estimate followed by the two-dimensional Sobolev embedding on concentric fixed balls; uniform constants follow from smooth compact geometry. Since δ can be any small positive fixed number, for each ε>0 there is C_{M,ε} with ||u_h||_∞≤C_{M,ε}h^{-ε}. Interpolating with the L² normalization gives subpower bounds in every fixed L^p, and the same law yields the exact global real L⁴ limit 3 (cover fixed balls, integrate against partition weights as above). The power-loss supnorm also holds for complex eigenfunctions by decomposing into normalized real and imaginary parts and using their squared norm sum one. Another consequence, not double-counted as independent, is multiplicity O_ε(h^{-ε}): for a real orthonormal eigenspace basis the maximal squared point evaluation over all unit linear combinations equals the diagonal projector Σ|u_j(x)|². Apply the uniform supnorm estimate with ε/2 and integrate in probability volume. The power-loss conjecture, not a random-wave sqrt(log) maximum law, is the claimed open pillar: the known arithmetic surface subpower lower bounds are compatible.

### Pillar C: genuinely mixed geodesic-marked third/fourth prediction

On every admitted H, arc I (endpoints may move but length ≥r1), and adapted tangent-normal frame e, the exact same estimate implies
$$
\frac1{|I|}\int_I\prod_{j=1}^4 u_h(\exp_{\gamma(t)}(h e(t)v_j))dt
\longrightarrow\sum_{\{ij,kl\}}J_0(|v_i-v_j|)J_0(|v_k-v_l|).
$$
Third currents vanish and the pair law holds with the same uniform norm. Taking v_j=0 yields restricted normalized fourth moment 3 and second moment 1; taking all v_j tangent yields longitudinal wavelength correlations; taking normal components yields mixed off-curve normal/tangent probes. The v choices are not replaced by independent ensembles. This all-eigenfunction, all-admitted-macroscopic-arc fourth current does not follow from the classical density-one quadratic QER theorem or the interior-QUE weighted Cauchy-data theorem. For a fixed arclength chart on H and smooth real cutoff a(t), extend a u_h|H by zero. Its normalized semiclassical Fourier power has characteristic function at s equal, by Plancherel, to the translation pairing ∫ a(t)u_h(γ(t))a(t+hs)u_h(γ(t+hs))dt. For a geodesic the second evaluation is exactly the germ at tangent offset (s,0). For a smooth curve the positional difference from the tangent exponential is O(h²); the uniform gradient estimate ||∇u_h||∞≤C h^{-1}||u_h||∞ and Pillar B give O(h^{1−ε}) point error. Fixed interval averages (choose the fixed r1 below the length of every step interval before taking h→0) and approximation of the weight by step functions (the L² restriction norm is bounded by the m=2 formula) therefore give limit J0(|s|)∫a². Lévy continuity for finite positive measures gives the arcsine pushforward on tangential covectors (density 1/(πsqrt(1−ξ_t²))); varying a identifies the local quadratic microlocal measures. This is an all-sequence Dirichlet restriction statement on the specified marks. No full Gaussianity or quantitative rate for geodesic periods beyond these local tests is claimed.

This is the new coupled prediction: identical planar fourth currents linked to classical return-asymmetry marks on actual hypersurface probes. Both the supnorm result and the marked four-point law use a common law only after the new ergodicity/PDE theorem is applied. None is an extra term placed in a logical conjunction.

## 5. Scope and anti-wrapper

The usual weak local Berry conjecture asks for global spatial empirical germ convergence to a *specified Gaussian* measure. It is stronger than MEGA on full distribution if MEGA admits non-Gaussian ergodic plane laws, but weaker in its test scale/tail/curve quantifiers. Whether all isotropic ergodic atomless plane Helmholtz laws are Gaussian is not claimed solved. Ingremeau's local weak limit framework already notes that standard weak Berry does not bound the maximum. [Calibration/obstruction proofs](../round-xlii/models.md) construct exact deterministic torus eigenfunctions satisfying the proposed multi-scale fit in selected models, and sphere sequences satisfying global weak Berry and microlocal equidistribution while violating the needed tight microscopic tails, as well as a genuinely negative-curvature parity obstruction to unrestricted marks. Thus we prove structural separation in the geometric model category, **not literal ZFC independence of QUE and Berry on negative surfaces**.

The use of an infimum over an unconditionally defined nonempty ergodic field class is important: replacing it by independent fits to individual marginals (or covariance-only fits) loses the four-point result. Replacing W4 by ordinary weak distance loses rare peaks; including any geodesic regardless of return symmetry is false. No assumption that the fourth Fourier distribution is a finite measure or that all higher cumulants vanish is required.

## 6. Exact repair and logical scope

The Phase-1 moving-arc quantifier is false, including on a surface with trivial isometry group; see [moving-arc-refutation.md](../round-xliii/moving-arc-refutation.md). The new fixed lower length r1 is an additional *fixed data* quantifier: for every r1>0 the asserted convergence is uniform over admissible arcs of length at least r1; the limit h→0 is taken first. There is no diagonal uniformity for arbitrary r1(h)→0. The proof of all three pillars above uses precisely these fixed arcs and retains the original bulk zoom. The former shrinking-curve prediction is withdrawn, not silently retained. The asymmetric curve condition is necessary for this formulation's consistency with known obstructions, not proved sufficient for all-eigenfunction restriction.

The exact lifted-seam audit shows the original TZ condition already excludes all lifts of reflection seams in finite hyperbolic covers, even nonnormal covers with trivial isometry group. It excludes every closed geodesic on a hyperbolic surface on which an exact nonzero eigenfunction vanishes identically. Thus no second curvature restriction is required by this attack. Neither this geometric result nor the all-order mixing, explicit amplitude floor and higher-current rigidity of [reference-class.md](reference-class.md) and [higher-currents.md](higher-currents.md) proves the surviving axiom.

Additional conditional consequences (separate unweighted Dirichlet/Neumann derivatives and qualitative glancing tails, mesoscopic phase tests) are proved in [bulk-and-glancing.md](bulk-and-glancing.md). Model comparison and the final verdict are in [final-audit.md](final-audit.md). Full E_iso Gaussianity, existence of a non-Gaussian member, and full nodal geometry are not established. If E_iso is a singleton, the current law is exactly uniform-marked fourth-Wasserstein Berry. Even if a non-singleton, realization on compact negatively curved eigenfunctions and logical independence remain separate gates. The architecture is therefore admitted at SSS*, Open *, not at SSS+.
