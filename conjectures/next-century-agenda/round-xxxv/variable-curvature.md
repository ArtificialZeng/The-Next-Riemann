# Variable negative curvature: conformal variation of the Riccati tensor and retraction jets

The infinitesimal isotropy theorem in infinitesimal.md is conditional on ambient differentiability of P. A genuine ACR retraction can be nondifferentiable on the entire sheet even in a Euclidean ball. This section separates necessary smooth jet identities from an actual unconditional perturbation analysis of the geometric Riccati data; it neither assumes nor proves a global variable-curvature retraction.

## 1. Exact conformal vector field and curvature

Let (Σ,g₀) be a closed oriented hyperbolic surface of curvature −1. Fix a smooth real function f on Σ, with lift to its universal cover, and put g_ε=e^{2ε f}g₀. For uniformly small |ε| the metrics remain negatively curved, with uniform pinching close to −1. Identify their unit tangent bundles with S_(g₀)Σ by (x,v) ↦ (x,e^{−ε f(x)}v). Use J for the oriented rotation by π/2 and V for the vertical rotation vector field. Let G₀ be the g₀ geodesic vector field and Δ₀=div grad.

The exact geodesic vector field on the fixed bundle and curvature pulled back from the base are

    G_ε=e^{−ε f}(G₀+ε df(Jv)V),
    K_ε=e^{−2ε f}(−1−εΔ₀ f).

For the first identity, the conformal connection formula is ∇^ε_XY=∇⁰_XY+ε[df(X)Y+df(Y)X−g₀(X,Y)grad₀f]. Substituting velocity e^{−εf}v in ∇^ε_{dot x}dot x=0 gives base velocity e^{−εf}v and ∇⁰_{dot x}v=ε e^{−εf}df(Jv)Jv. The second identity is the usual two-dimensional conformal curvature formula (also follows from the connection difference and Gauss curvature). Hence parameter derivatives at zero are

    G₁=−fG₀+df(Jv)V,       G₂=f²G₀−2 f df(Jv)V,
    k₁=2f−Δ₀f,            k₂=4 f Δ₀f−4f²,

where G_j=∂_ε^jG_ε|₀ and k_j=∂_ε^j(K_ε+1)|₀. These terms need not be constant.

The Liouville volume form on the fixed bundle pulls back to e^{2εf} times the original Liouville volume (unit angular coordinates are unchanged). One can check invariance without invoking any conjecture: div₀ G₀=div₀ V=0 and V[df(Jv)]=−df(v); therefore div₀ G_ε=−2ε e^{−εf}df(v) and div₀ G_ε+2ε G_ε f=0. Thus the exact angular transport law remains satisfied at variable curvature; first-order isotropy/transport cannot by itself force local symmetry.

## 2. First and second-order Riccati calibration (actual metric perturbation)

At v on the unit bundle let κ_ε(v)>0 denote the Hessian of the Busemann function of the *backward* endpoint in the unit direction perpendicular to v. The sign of the ray matters: ∇b is pointing along v away from that endpoint. Along the g_ε geodesic flow φ_t^ε the scalar Riccati equation is

    G_ε κ_ε+κ_ε²+K_ε=0.

This follows by restricting the Jacobi-field Riccati equation to the one-dimensional perpendicular direction; Hessian comparison for Busemann functions bounds κ_ε between the positive pinching constants. At ε=0, κ₀=1. Put q_ε=κ_ε−1 and k_ε=K_ε+1. The unique bounded solution of the linear inhomogeneous equation along each entire orbit gives the exact nonlinear integral equation

    q_ε(v)=−∫₀^∞ e^(−2s)
                     [k_ε(φ^ε_{−s}v)+q_ε(φ^ε_{−s}v)²] ds.             (1)

Indeed integrate G_ε q_ε+2q_ε=−k_ε−q_ε² from time −T to zero and let T→∞. The initial term tends to zero by boundedness. Comparison gives ||q_ε||∞=O(|ε|).

The following derivatives hold at ε=0 in the uniform topology on the fixed compact unit bundle (no transverse differentiability of κ_ε for nonzero ε assumed). Let φ^0_t be the hyperbolic flow and let Z_s(v)=∂_ε φ^ε_{−s}(v)|₀. Then

    q₁(v)=−∫₀^∞ e^(−2s) k₁(φ^0_{−s}v) ds,
    q₂(v)=−∫₀^∞ e^(−2s) [
              k₂(φ^0_{−s}v)+2 dk₁|_(φ^0_{−s}v) Z_s(v)
              +2 q₁(φ^0_{−s}v)² ] ds.                             (2)

To justify this, smooth finite-time dependence gives the Taylor expansion of k_ε(φ^ε) on bounded time intervals. The first difference quotient of (1) is dominated by a uniform constant times e^(−2s), so q_ε/ε→q₁ uniformly, first on bounded intervals then in the tail. For the second difference quotient, the only extra issue is parameter derivative of φ^ε_{−s}: uniformly for small |ε| it is bounded by C exp(αs) for some α<2. One way to obtain this estimate is the transverse variational Jacobi matrix in parallel orthonormal frames [[0,1],[−K_ε,0]], whose operator norm is at most max(1,sup|K_ε|)<2 for a sufficiently small conformal perturbation; the flow direction has uniformly bounded derivative and the fixed bundle identifications have bounded distortion. Duhamel's parameter variation formula integrates this exponential derivative against the uniformly bounded ∂_εG_ε. Thus differences of k₁ along varying flows divided by ε are dominated by C exp(αs), and e^(−2s) makes the bound integrable. The squared q_ε term divided by ε² converges by the uniform first derivative just proved. Taylor expansion in (1), dominated convergence and a compact-interval/tail split prove q_ε=εq₁+(ε²/2)q₂+o(ε²) uniformly.

Equivalently, (2) is the bounded-orbit solution of the transport equations

    (G₀+2)q₁=−k₁,
    (G₀+2)q₂=−k₂−2G₁q₁−2q₁².                                   (3)

Here q₁ is C¹ in v by differentiation under its integral (the g₀ flow derivative grows at most C e^s). The second equation can be read weakly or along G₀-orbits: insert the uniform expansion of q_ε into the exact Riccati equation in distributions, differentiating the smooth vector field and coefficients on test functions. Its right side is continuous, and the bounded orbit integral gives its unique continuous solution. No claim is made that q_ε has the same transverse smoothness for all small ε.

For a concrete nonconstant perturbation choose any nonconstant Laplace eigenfunction f with Δ₀f=−λ f, λ>0. Then k₁=(2+λ)f is nonconstant, so q₁ cannot be constant by its first transport equation. In contrast, constant f=c gives exact uniform scaling κ_ε=e^(−εc), and (2) returns q₁=−c and q₂=c². This is an exact positive and nontrivial calibration of the variable Riccati equations, not an obstruction to ACR. The angular residual example in infinitesimal.md shows that naively integrating the optimal first derivative is already false in constant curvature.

## 3. Necessary parameter identities for smooth retractions

The following additional equations require a smoothly varying family of retractions and action charts. Fix the marked boundary B through the natural equivariant boundary homeomorphisms; assume the indicated parameter and profile derivatives of J_ε, P_ε exist in these charts. Such transverse regularity is NOT part of the conjecture. Fix x and let S=P₀, T=DP₀(J₀x); dots are ε-derivatives at zero. Use the fixed metric g₀ connection in target derivatives. Differentiating P_ε J_ε=id at this fixed x gives

    dot P(J₀x)+T dot J(x)=0,
    ddot P(J₀x)+2 D(dot P) dot J+∇²P₀[dot J,dot J]+T ddot J=0.

For γ∈Γ, write A_γ f=f(γ⁻¹·) and C_γ^ε(ξ)=b^ε_ξ(γo). Differentiating P_ε(A_γ f+C_γ^ε)=γ P_ε(f) gives, at u=A_γ f+C_γ^0,

    dot P(u)+DP₀(u) dot C_γ = dγ dot P(f),
    ddot P(u)+2∇_(dot C_γ) dot P(u)+∇²P₀(u)[dot C_γ,dot C_γ]
               +DP₀(u) ddot C_γ = dγ ddot P(f).

Deck transformations are isometries of g₀, so covariant second derivatives on the right obey this equation without an extra connection defect. All parameter statements are necessary, not sufficient, and cannot be imposed on an arbitrary Lipschitz P.

In the normalized g_ε orthonormal frames the differentiable optimal T_ε is represented by n·u_ε(b) σ_ε(db). Differentiating the isotropic measure constraint yields the first-order relation

    ∫ (dot u uᵀ+u dot uᵀ)dσ + ∫ uuᵀ d(dot σ)=0.

The second relation has ∫(ddot u uᵀ+2 dot u dot uᵀ+u ddot uᵀ)dσ, plus twice the first integrand against dot σ, plus ∫ uuᵀ d(ddot σ), equal to zero; derivatives of σ have total mass zero. These equations are the moment constraints, interpreted weakly if the measure derivatives only act as distributions on the needed test fields. For actual tangent vector fields V_ε,h=T_ε h, smooth-sheet first variation gives div_(g_ε) V_ε,h=0 (infinitesimal.md). Since div_(g_ε) V=div₀ V+2ε df(V), the first and second parameter equations are

    div₀ dot V_h=−2 df(V₀,h),
    div₀ ddot V_h=−4 df(dot V_h).

The exact Liouville invariance calculation in §1 satisfies the corresponding transport conditions regardless of f. Thus neither the first nor the displayed second-order compatibility identities provide a genuine nonconstant-curvature counterexample. Conversely they do not supply a global calibrated P on C(B). The nonlinear arbitrary-profile Jacobian constraint, rather than a single Riccati trace or perturbative isotropy, remains the decisive gate.

