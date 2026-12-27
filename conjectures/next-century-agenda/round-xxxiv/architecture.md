# Action-Calibrated Retraction Architecture (ACR)

**Original exploratory synthesis, 27 December 2026. Campaign IV, Phase 1. Open *. SSS+ is a research target, not a certified tier.** The home is cotangent symplectic geometry, geometric inverse problems and hyperbolic dynamics. We do not claim a new Hodge, Gamma or homological mirror symmetry theorem. The precise central law below has strong classical predecessors in the projection/calibration method of Burago–Ivanov and the barycenter method of Besson–Courtois–Gallot; the proposed unification is the single universal action-space retraction property, including its finite-to-ideal interface, not a claim that those ingredients are new.

## 1. Observable spaces from cotangent actions

Let (X,g) be a connected smooth Riemannian n-manifold, n≥2, of one of the following types:
- a compact simple domain with smooth strictly convex boundary, all pairs joined by a unique minimizing geodesic smoothly depending on endpoints, and no conjugate points;
- a complete simply connected pinched negatively curved manifold, -b²≤sec≤-a²<0, with a specified group Γ of isometries acting freely, properly discontinuously and cocompactly; the trivial group is allowed even without cocompactness for the model theorem.

The compact boundary of probes B is ∂X in the first case, and the visual boundary ∂∞X in the second. Let H_g(x,p)=|p|_{g*} on T*X minus its zero section, with canonical one-form λ=p dx. Hamilton's equations with i_(X_H)dλ=−dH and Euler homogeneity give λ(X_H)=H. On H=1 its Hamiltonian flow is Reeb flow, and its λ-action is the elapsed unit-speed geodesic time. The minimal action from x to b∈∂X is d(x,b). At infinity renormalize the action along the unique unit-speed geodesic ray from a basepoint o to ξ by subtracting t and taking t→∞:
    
    a_b(x)=d_g(x,b)                                      (finite)
    a_ξ(x)=b^g_ξ(x)=lim_{t→∞}(d_g(x,γ_{o,ξ}(t))−t)        (ideal).

The limits exist by the ordinary triangle inequality, have unit gradient in the smooth Riemannian setting, and depend continuously on the ideal endpoint in pinched negative curvature. We use the classical Hadamard and Busemann facts, not an unverified new theorem. A change of ideal basepoint adds a continuous boundary function independent of x; it translates the action-space chart. The same translation convention can be used to normalize finite profiles if desired. Define the real affine Banach action space (model vector space C(B), uniform norm) and the profile embedding

    J_X(x)(b)=a_b(x),      ||u−v||_∞=sup_{b∈B}|u(b)−v(b)|.

This is distance-preserving: each coordinate is 1-Lipschitz. Conversely, extend the geodesic segment between x and y beyond one endpoint to a finite exit (in the simple case) or an ideal endpoint (in the complete case). The difference of its two action coordinates has absolute value d(x,y). At finite boundary endpoints one may simply use that endpoint. In particular J_X is closed, injective, and canonical up to the above chart translations and boundary relabelings. These are functions with absolute actions, not mod constants, not raw unmarked numbers or Floer ranks.

In the ideal case Γ acts by affine isometries

    (T_γ u)(ξ)=u(γ⁻¹ξ)+b_ξ(γo).

The cocycle identity for normalized Busemann functions verifies T_γ T_η=T_(γη) and J_X(γx)=T_γJ_X(x). The finite case has the ordinary pullback action of any boundary-preserving isometry. The action space is not presumed to be isomorphic to X; it is infinite-dimensional and contains non-geometric profiles. The action metric and marked affine group action are canonical. In the ideal case the associated kernel

    A_o(ξ,η)=inf_x [b_ξ(x)+b_η(x)] = −2(ξ|η)_o,    ξ≠η,

generates the additive cross ratio; the infimum is attained along the geodesic between the two distinct endpoints. The finite boundary kernel is d_g|_(B×B). The two kernels differ in normalization but not in the role of their action coordinates. Both are derived from the same cosphere Hamiltonian, not an asserted equality of unfiltered categories.

## 2. One structural axiom

For each such X, let C_X be the set of locally Lipschitz maps P from its full action space into X satisfying P∘J_X=id, and commuting with the specified Γ action (if present). Define the **rigid n-calibrated retraction locus** R_X⊂C_X by the following one intrinsic test:

For every n-dimensional smooth Riemannian manifold U, every open subset V⊂U, and every locally distance-nonincreasing map F:V→C(B), the composition P F satisfies, at almost every point where differentiated in target/source charts,

    |Jac_n(P F)| ≤ 1,
    |Jac_n(P F)|=1  ⇒  d(P F) is a linear isometry.                  (RC)

Use the Riemannian Jacobian with orthonormal source and target tangent spaces. A locally distance-nonincreasing map is Lipschitz with constant ≤1 on sufficiently small neighborhoods. The composition is locally Lipschitz; its ordinary finite-dimensional derivative exists almost everywhere. In the finite boundary case the derivative in a smooth target boundary chart is used as a map to the full tangent space of the doubled chart; if a derivative has image in a boundary tangent plane it cannot have rank n. We do not assume differentiability of C(B)-valued probes, which may have no Bochner derivative. The equality clause concerns only the finite-dimensional composition, and is part of the one sharp calibrated-volume property.

**ACR conjecture:** R_X is nonempty for every X of the stated types.

This is a universal local area inequality for a retraction of a canonical action-coordinate space, rather than a statement involving the unknown competing metric or its volume. It is not a map preserving distances on the entire space; that stronger version is false even in a Euclidean ball. P is not required unique, and the canonical object is the full locus R_X together with its marked action space. The conjecture asks for existence of a rigid calibration, not selection of a canonical arbitrary auxiliary measure. Isometries and chart translations identify the loci by conjugation. No smoother regularity or uniform modulus of P is claimed across X. For the compact case it is enough to take Γ trivial; the equivariance requirement in the complete case is essential to obtain quotient metrics rather than only local assertions.

## 3. Exact interface between finite and ideal observers

This is not just two unrelated inequalities labelled the same. Let X be a complete simply connected pinched negatively curved manifold, and Y⊂X a smooth compact geodesically convex domain with strict convex boundary; identify its metric with the restricted one. For an action profile u∈C(∂Y), define

    E_YX(u)(ξ)=inf_{z∈∂Y} [u(z)+a_ξ^X(z)].

For finite-to-finite convex inclusions use the same formula with b an exit point of X and a_b^X(z)=d_X(z,b); require Y⊂interior X. The formula is a well-defined continuous action function, since the functions of z,ξ are continuous on compact sets (the fixed compact ∂Y suffices at ideal infinity). Taking infima proves ||E_YX(u)−E_YX(v)||≤||u−v||. For actual x∈Y, triangle inequality for finite a_b, or the 1-Lipschitz Busemann inequality, gives E_YX(J_Y(x))(b)≥a_b^X(x). Equality follows by following the geodesic from x towards probe b until it exits Y at z (Busemann decreases exactly at unit speed along that ray). Therefore

    E_YX ∘ J_Y = J_X|_Y.

The infimum extension commutes with the common isometries preserving the inclusion, and is associative for nested compact convex domains: inf_z inf_w [u(w)+d(w,z)+a_b(z)] equals inf_w[u(w)+a_b(w)] by the same geodesic exit argument. Thus these are actual nonexpanding morphisms of action spaces, not asserted functors on unfiltered Fukaya categories.

If P_X∈R_X, then

    P_Y = π_Y ∘ P_X ∘ E_YX,

where π_Y is nearest-point projection in the complete Hadamard metric, belongs to R_Y for the inherited action of symmetries preserving Y. Nearest projection onto a closed convex subset of a Hadamard space is nonexpanding (the projection angle inequalities or CAT(0) quadrilateral inequality give this). The composition fixes J_Y. For a test F, E_YX F is nonexpanding, so G=P_X E_YX F has |Jac|≤1 and rigid equality. At differentiability points of both G and π_Y G, nonexpansion gives |d(π_YG)v|≤|dG v| for every vector v, even without differentiability of π_Y. Hence its absolute determinant is bounded by that of G; if one it forces both determinants one and all singular values one by the quadratic-form comparison. This proves RC. The argument works when X is Euclidean Hadamard as well, or on nested convex subdomains with a known nonexpanding nearest projection.

The **same** ideal retraction therefore supplies compact convex filling certificates without any additional conjecture. This is a material cross-sector link between two classical rigidity problems. A fully natural choice of P consistent across every possible ambient extension is not claimed.

## 4. What would count as falsification

A single simple metric with a strictly cheaper orientable Riemannian filling, or a pair of negatively curved metrics with the same marked lengths but unequal volume or no marked isometry, would refute ACR by the reductions. More subtle failure is possible even if all named endpoint conjectures are true: a local or global obstruction to a retraction satisfying RC for arbitrary n-probes. The 1-Lipschitz retraction obstacle and reversible Finsler gauge example in obstruction.md show that removing the volume-only and Riemannian restrictions is not safe. We have no proof of literal non-equivalence to the conjunction of known conjectures and no historical-tier certification. The precise novelty burden is set out in the literature audit.


## 5. Canonical calibration distortion (quantitative interface)

One can evaluate the architecture without asserting its truth. For every equivariant locally Lipschitz retraction P define d(P) as the supremum of the essential upper absolute n-Jacobian over all local nonexpanding Riemannian n-probes. Put d_cal(X)=inf_P d(P) (infinity for an empty class). This is an intrinsic extended real invariant of the marked action profile, unchanged by affine chart translations. It is at least 1 because the probe J_X has identity composition. ACR asserts the budget 1 is attained by a retraction with the rigid equality property; it does not follow from a mere equality of infima. For each convex restriction in §3, the same composition proof gives d_cal(Y)≤d_cal(X) for the corresponding compatible groups. For simple compact X the unmarked budget is finite: choose a smooth bi-Lipschitz diffeomorphism to a closed Euclidean ball, extend its coordinate functions from J_X(X) by the scalar infimum Lipschitz extensions, and compose with Euclidean nearest projection and the inverse diffeomorphism. The Lipschitz constant is finite (not asserted to be 1). The distortion bound supplies experiments and a falsifiable quantitative diagnostic even if the exact law fails; it is not itself a substitute for the rigid equality clause.
