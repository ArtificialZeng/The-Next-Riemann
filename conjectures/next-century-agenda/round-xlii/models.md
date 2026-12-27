# Exact models and failure boundaries for MEGA

## 1. Deterministic multiscale eigenfunction calibration on a flat torus

This is an existence theorem for a sequence of actual Laplace eigenfunctions on the *fixed* flat torus (R/2πZ)², not a claim that the torus satisfies MEGA for every eigenfunction. It tests the whole fitting mechanism including shrinking curve and bulk samples. Its integrable nature makes the result an especially useful calibration, not evidence for the negatively curved universal statement.

**Theorem.** There exists a sequence h_N→0 of exact torus eigenfunctions, normalized in probability volume, whose W_{4,R} germ laws converge to the isotropic Gaussian plane-wave restriction, uniformly for every fixed δ>0, R<∞, finite collection of smooth frame fields, normalized balls of radius h_N^{1−δ}≤r≤r0, and segments of any fixed finite collection of rational straight directions, lengths in the same interval and arbitrary starting points. Any fixed rational closed geodesic is thus included. The construction bypasses both random coefficients and averaging eigenstates.

### Step 1: generic rational directions

Enumerate the rational unit directions of straight closed geodesics as rational slopes (unit normalization may be irrational; equivalently choose integer direction vectors w). Choose N rational unit vectors v_1,...,v_N near N evenly spaced directions on a semicircle, with empirical symmetrized measure converging to uniform S¹. Require for all nonzero integer vectors a=(a_i) with Σ|a_i|≤N,
$$
\sum a_i v_i\ne0,\qquad w\cdot\sum a_i v_i\ne0
$$
for the first N integer direction vectors w in the enumeration. This is possible inductively. When choosing the last nonzero coefficient in any such relation, a vector equality forbids at most one unit vector and a linear projection equality at most two. There are finitely many relations and marks. Rational points parameterized by ((1-t²)/(1+t²),2t/(1+t²)) are dense; select each within a shrinking neighborhood of the target direction outside this finite set. The finite-resolution version is tested in the verifier.

Let q_N clear denominators, K_i=q_N v_i∈Z². Distinct signed frequencies are assured for N≥2. Define
$$
u_N(x)=\sqrt{2/N}\sum_{i=1}^N\cos(m_N K_i\cdot x),\qquad h_N=(m_N q_N)^{-1}
$$
for an integer multiplier m_N to be selected. Orthogonality gives ||u_N||²=1 and −Δu_N=h_N^{-2}u_N exactly. Its germ in a frame e(x) is the same trigonometric expression with phase m_N K_i·x+v_i·e(x)v. No local approximation to the Laplacian is involved.

### Step 2: all finite phase tests, uniform mesoscopic sampling

For a degree ≤N trigonometric monomial in the phases, zero net frequency corresponds exactly to all a_i=0. Independent uniform phases Θ_i have this same expectation (one for a=0, zero otherwise). On a ball of radius r<r0 fixed below the flat injectivity radius, integration by parts in the direction of the nonzero integer vector A=Σa_iK_i gives, for a C¹ multiplier b,
$$
\left|\int_{B_r(x)} e^{im_N A\cdot y}b(y)\frac{dy}{|B_r|}\right|
\le \frac{C(\|b\|_\infty+r\|\nabla b\|_\infty)}{m_N r |A|}.
$$
The boundary perimeter/area ratio is 2/r. On an arclength segment in a fixed unit rational direction w/|w|, direct one-dimensional integration by parts gives the identical bound with |A·w|/|w| replacing |A|. The constant phase from the starting point has modulus one. For the zero character the phase in x disappears, but the residual frame-dependent multiplier need not be constant; retain its actual average on W. This compares to independent phases at the *same* sampling point and frame.

For finite products of field values and v-derivatives of total number ≤N and probe size ≤N, coefficients are bounded by explicit finite constants: expand cos as two exponentials, each derivative in v costs at most one, a spatial derivative of the multiplier is bounded by the number of factors times probe size times ||∇e||. Choose m_N so large that these summed errors are ≤1/N for all r≥(m_N q_N)^{-1+1/N}, the first N rational directions, and frame derivative norms ≤N. This is possible since m_N r≥m_N^{1/N}q_N^{-1+1/N}→∞ as m_N→∞ with N fixed, and the minimum of the finitely many nonzero projections is positive. One can give an integer bound from these finite minima and the coefficient sums; the argument only needs existence. All fixed δ,R, directions and frame fields eventually fall in this family (δ≥1/N). The resulting moments across any moving window agree asymptotically with those of independent phases. There is no illicit order of limits: the integer m_N is chosen once at each N.

### Step 3: convergence as a field law and W4 tightness

For independent phases the auxiliary field is
$$
Y_N(v)=\sqrt{2/N}\sum_i\cos(\Theta_i+v_i\cdot e v).
$$
For each finite vector of evaluations and derivatives the summands are independent, centered, bounded by C/√N, with limiting covariance the derivatives of J0(|v-w|). The characteristic function of any linear combination tends to e^{−V/2}: expand the exponential through quadratic order, sum the O(N^{-3/2}) remainders, and use log(1+z)=z+O(z²). The limiting covariance follows by the direction Riemann sum, uniformly in the rotation e. Equivalently all fixed joint moments converge by independent-phase expansion: only pairings survive at leading order, with higher repeated-index terms O(1/N) for fixed even order (odd moments vanish). This is a Gaussian distribution, determined by its moments. The moment comparison in Step 2 therefore gives the same finite-dimensional limits for every moving sampler; all necessary moments are bounded uniformly.

For any R use a slightly larger ball. The exact same moments for |∂_v^α Ψ|^8, |α|≤2, show uniformly bounded expected W^{2,8} norm to the eighth power. Sobolev embedding on the ball gives bounded expected C⁰ supnorm to order eight, and compactness of bounded W^{2,8} balls in C⁰. Thus there is tightness in C(B_R) and uniform integrability of the fourth supnorm. All finite-dimensional limits determine the Gaussian law on continuous functions (evaluate on a countable dense set). Weak convergence plus uniform integrability of fourth distance to zero in this Polish Banach space implies W4 convergence: use a Skorokhod coupling for any weakly convergent sequence and Vitali for the fourth cost. This argument applies to every sequence of moving samplers, so the convergence is uniform in the indicated supremum. The Gaussian law is a permissible single reference in the infimum of MEGA. This proves the theorem.

The classical global deterministic Berry calibration on T² is due to Ingremeau using Bourgain/Buckley–Wigman ([1712.03431v3](https://arxiv.org/abs/1712.03431)); deterministic flat Helmholtz random-wave constructions also exist. Here the exact elementary diagonal construction includes simultaneous mesoscopic balls and rational-direction segments with W4 control, not a claim of first deterministic Berry examples.

## 2. Hyperbolic two-point calibration: stronger covariance is not enough

On a closed constant-curvature surface, let S_K(r) be sin(r) in curvature +1 and sinh(r) in curvature −1. Let u be an eigenfunction of −Δ with eigenvalue h^{-2}, normalized in probability volume. For radial spherical averaging M_r u(x)=∫u(exp_x rv)dσ_x(v), polar coordinates in the model lift give
$$
M_r u(x)=\phi_h(r)u(x),\quad
\phi_h''+(S_K'/S_K)\phi_h'+h^{-2}\phi_h=0,\quad \phi_h(0)=1,\ \phi_h'(0)=0.
$$
This follows by integrating the angular Laplacian (zero integral) and uniqueness of the regular radial solution. For r beyond injectivity, the same computation on the universal cover still applies. Let F_h(s)=φ_h(hs). The equation in divergence form reads
$$
F_h(s)=1-\int_0^s\frac{1}{S_K(h t)}
\int_0^t S_K(h v)F_h(v)dv\,dt.
$$
The kernels converge to the Bessel Volterra kernel (ratio v/t) uniformly after interpreting t=0 by continuity and are bounded by C_R v/t on 0≤v≤t≤R. Iteration (or Gronwall) yields uniform F_h(s)→J0(s). Consequently
$$
\int_M\int_{S_xM}u(x)u(\exp_x(hs v))d\sigma_x(v)dV/\operatorname{Vol}M\to J_0(s)
$$
for *every* eigenfunction, with no QUE, even on a positively curved sphere.

For pair offsets v,w in a random oriented orthonormal frame, use the isometry group of the constant-curvature model. The law of a random oriented frame on the quotient is induced by its invariant Haar measure. Moving the first offset to the frame base and rotating the relative line takes the second offset to a radial displacement of length d_h(v,w), the model distance between the two exponential points; this is right multiplication by a fixed group element, hence preserves Haar measure (the orientation-preserving model isometry group is unimodular). Thus the full randomly framed two-point kernel is φ_h(d_h(v,w)), and d_h/h→|v-w| uniformly locally. This is an exact covariance calibration on the entire hyperbolic surface class, but is incapable by itself of proving QUE or Gaussianity.

For a concrete contrast take a highest-weight real degree-l harmonic on S², u_l=A_l sin^l θ cos(lφ). Probability volume gives A_l²=4/I_{2l+1}, where I_s=∫_0^π sin^sθdθ. Direct integration yields
$$
E u_l^4=3 I_{4l+1}/I_{2l+1}^2\sim 3\sqrt{l/(2\pi)}.
$$
The asymptotic follows by the beta integral or Stirling. It tends to infinity, and the functions tend to zero in probability away from a shrinking equatorial band. Yet all their Haar-framed pair correlations have the same J0 limit. The spherical model is outside the proposed negative-curvature domain; the exact hyperbolic identity pins down why a covariance-only version of the mixed-sector law would be vacuous at this level.

## 3. Negative-curvature failure of unrestricted classical marks

Take a closed hyperbolic surface with a connected normal two-cover; its deck involution τ is free, stays a positive metric distance away from every point by compactness, and commutes with the Laplacian. In either parity eigenspace u(τx)=±u(x), so the correlation between the two uniformly separated τ-marked points is exactly ±1 after normalization. Each parity family admits a QE subsequence, by applying the ordinary quantum ergodicity theorem to the base Laplacian respectively with the trivial line bundle and with the sign flat line bundle (same principal Hamiltonian symbol, ergodic flow). Their microlocal lifts to the cover are Liouville: averaging any symbol on the cover over τ descends to the base and the invariant eigenfunction expectations agree with the average. Thus even genuine high-energy bulk QUE along a sequence cannot give *unrestricted* marked independence at separated points.

Similarly doubling a compact hyperbolic surface with geodesic boundary produces a closed hyperbolic surface with reflection symmetry; odd eigenfunctions vanish identically on the seam and the even normal derivatives vanish identically. These are actual eigenfunctions. The usual reflection-asymmetry obstruction for QER is classical; the proposed law excludes these sampler marks rather than asserting independence on all geodesics. Fixed bounded germ offsets are not arbitrary distant pairs. No assertion is made that every admissible curve on every negative surface has no further hidden obstruction.

## 4. Weak Berry does not imply the microscopic moment topology: true eigenfunctions

We provide a more stringent model-category separation than just a point spike pasted into a field. On the round sphere let E_l be the (2l+1)-dimensional real exact eigenspace, normalized with probability volume. The normalized zonal harmonic Z_l based at the north pole has Z_l(N)=sqrt(2l+1) by the addition theorem. Choose a Gaussian vector w_l in E_l orthogonal to Z_l, with coefficients independent N(0,1/(2l)) in an orthonormal basis. Then w_l(N)=0, its L² norm tends in probability to one, and its covariance is
$$
\frac{2l+1}{2l}P_l(x\cdot y)-\frac1{2l}Z_l(x)Z_l(y).
$$
For any basepoint away from the poles, spherical asymptotics P_l(cosθ)=O_θ(l^{-1/2}) away from θ=0,π show that Z_l(x)=O_x(1). On wavelength scales P_l(cos(s/l))→J0(s), also following from the Volterra proof in §2. Hence for almost every basepoint, finite-dimensional local germ distributions of the Gaussian field converge to the standard random plane wave. For almost every pair of basepoints x,y the cross covariance between their local germs tends to zero (distinct and nonantipodal); the removed rank-one term also tends to zero. For any bounded continuous finite-dimensional germ test its empirical spatial integral therefore has expectation tending to the reference value and variance tending to zero, by dominated convergence of the two-basepoint Gaussian expectations. Tightness in C_loc follows from local elliptic sup estimates, uniform expected L² mass in slightly larger rescaled balls after averaging over x, and higher interior derivative estimates on compact subsets; equivalently the covariance derivative local Weyl estimates on the sphere give the same tightness. A countable family of bounded cylinder tests and diagonal selection give deterministic samples with global weak local Berry and ||w_l||₂→1.

These samples can also be chosen microlocally equidistributed: for any fixed bounded order-zero semiclassical operator A, Gaussian quadratic-form variance is O(||A||²/l) by Wick and dimension. The expected normalized trace of the full eigenspace is rotation invariant after passing to semiclassical measures; by support on the unit cosphere and transitivity of SO(3) on it the limit is Liouville. Removing the single zonal direction changes the expectation by O(||A||/l). A diagonal choice over countable symbol tests simultaneously gives this microlocal convergence and the weak Berry law. No use of chaos of the sphere is made.

Let ε_l=l^{-a}, 0<a<1/2, and form the exact unit-normalized harmonic
$$
v_l=\frac{w_l+\varepsilon_l Z_l}{\sqrt{\|w_l\|_2^2+\varepsilon_l^2}}.
$$
Its L² difference from normalized w_l tends to zero, preserving microlocal equidistribution. Global weak germ law is unchanged: averaged over random basepoints, local supnorm of the added germ is O(ε_l) in L², by applying uniform scale-h interior estimates to Z_l and Fubini (each point contributes a bounded normalized volume of neighboring basepoints), with h=(l(l+1))^{-1/2}. Thus the perturbation tends to zero in probability on any compact germ region; Slutsky preserves weak Berry. However at the north pole,
$$
|v_l(N)|\sim\sqrt2\,l^{1/2-a}.
$$
For δ<1−2a, uniform fourth moments on balls of radius h^{1−δ} cannot hold: the interior L4-to-point bound used in the reduction would imply |v_l(N)|≤C h^{-δ/2}, contradicting the explicit power. Hence W4-uniform germ fitting to ANY law in E_iso fails. This is an actual exact eigenfunction sequence, not a synthetic independent outlier appended to arbitrary samples. It separates ordinary weak Berry plus microlocal equidistribution from the proposed multiscale tail requirement on a model manifold. It does not assert such zonal spikes exist on the domain of MEGA.

We used classical spherical addition theorem, fixed-angle Legendre asymptotics and elementary Gaussian moment identities (all predating 2025). The bounded-cylinder variance calculation and the rank-one perturbation argument are given here; no unverified recent theorem is needed.

## 5. Dimension and maximum obstructions: calibrated scope

Rudnick–Sarnak's [1994 paper, Comm. Math. Phys.](https://doi.org/10.1007/BF02099418) gives polynomially large supnorm examples on certain compact arithmetic hyperbolic 3-manifolds (their scale is λ^{1/4} for the Laplacian eigenvalue). Milićević's [Large values of eigenfunctions on arithmetic hyperbolic surfaces](https://doi.org/10.1215/00127094-2010-058) gives subpower lower bounds of exponential sqrt(log λ/loglog λ) type, exceeding Gaussian log scales (check the eigenvalue/spectral parameter convention). Neither supports a uniform Gaussian maximum bound. The core is strictly for surfaces and asserts only h^{-ε} at the microscopic extreme, with no bound of order sqrt(log(1/h)). On noncompact surfaces the cusp creates additional obstructions. Higher dimensional, noncompact, arbitrary arithmetic-mark and complex-field matching variants are not silently included. (The negative-surface complex QUE and subpower supnorm conclusions nevertheless follow from the real core; see the reductions.) The rigorous atom resonance formula also depends on planar geometry and cannot be generalized to S^{d−1}, d>2, without further hypotheses (e.g. four tetrahedral unit vectors sum to zero but are not antipodally paired).
