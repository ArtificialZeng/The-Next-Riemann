# ACR infinitesimal optimality, compatibility and a failed canonical extension

Use the ACR notation J(x)(b)=a_b(x), with u_b(x)=∇a_b(x) a unit vector at each interior point. Thus Q₀=dJ_x is the map v↦〈u_b,v〉 into C(B). The full conjecture requires only a locally Lipschitz P and the almost-everywhere RC test on finite-dimensional probes. All smooth derivative identities below are explicitly conditional; they must not be read as necessary ambient differentiability of an arbitrary conjectural P.

## 1. Exact linear optimality theorem

Suppose P is Fréchet differentiable at J(x), and T=DP(J(x)):C(B)→T_xX. Since P J=id, TQ₀=I. Every continuous field of covectors a_b with |a_b|≤1 defines an admissible affine n-probe Q(v)(b)=〈a_b,v〉. The Jacobian bound gives |det(TQ)|≤1. Although RC is an almost-everywhere assertion, this last inequality holds at a point of differentiability: if its derivative had determinant greater than one in modulus, the rescaled Lipschitz map on a small cube converges uniformly to the linear derivative, and degree implies the image covers an arbitrarily slightly shrunken image cube. The area formula and the a.e. Jacobian bound contradict its volume. The same argument applies in Riemannian normal coordinates with vanishing metric distortion as the cube shrinks. This promotes the upper bound, not the pointwise rigid-equality clause.

Convex interpolation Q_t=(1−t)Q₀+tQ is also admissible, with determinant one at t=0. Differentiating the determinant from the right gives tr(TQ)≤n. By the vector-valued Riesz representation theorem, T(h)=∫_B h dμ, with μ a finite regular R^n-valued measure. Write dμ=v dν where ν=|μ| and |v|=1 ν-a.e. The supremum of ∫ a·dμ over continuous fields |a|≤1 equals ν(B). Therefore ν(B)≤n. On the other hand

    n = tr(TQ₀) = ∫ u_b·v_b dν ≤ ν(B) ≤ n.

All inequalities are equalities, forcing v_b=u_b ν-a.e. Consequently

    T(h)=n∫_B h(b)u_b dσ(b),
    σ(B)=1,  ∫_B u_b⊗u_b dσ=I/n.

Conversely every such probability measure gives a left inverse T with the full pointwise optimality and rigidity test: for |a_b|≤1, the nuclear norm of TQ=n∫u_b⊗a_b dσ is at most n. Its absolute determinant is at most one by AM–GM on singular values, and equality makes all singular values equal to one. This characterizes the possible bounded linear optimal tangent maps exactly, not a chosen barycenter formula. It allows singular measures, notably atomic frames. Isotropy alone does not force the angular Liouville measure.

## 2. Ambient differentiability is not implicit in RC

There is an explicit nonsmooth retraction satisfying the whole RC test even on an allowed simple Euclidean ball. First on ideal Euclidean linear profiles j(x)(v)=−〈v,x〉, v∈S^{n−1}, set

    Q₁(f)=−max{f(e₁),−f(−e₁)},
    Q_i(f)=−[f(e_i)−f(−e_i)]/2   (i≥2).

Then Qj=id. Each scalar coordinate Q_i composed with any nonexpanding probe is a 1-Lipschitz real function: the maximum of two 1-Lipschitz functions is 1-Lipschitz, as is the signed half-difference. Thus every derivative row has norm at most one, Hadamard's inequality gives |Jac|≤1, and determinant equality forces orthonormal rows. This proves RC without assuming Banach-valued differentiability. The two linear branches have atomic isotropic measures (one sign of e₁ with mass 1/n, both signs of each other basis vector with mass 1/(2n)).

For a Euclidean ball Y, extend finite profiles by E(f)(v)=inf_{z∈∂Y}[f(z)−〈v,z〉]. This is nonexpanding and E J_Y=j. Compose Q E with Euclidean nearest-point projection onto Y, which preserves RC by the argument in the architecture. At an interior x, E(J_Y(x)+t)=j(x)+t, since inf commutes with a constant. Therefore Q₁(j(x)+t)=x₁−|t|, Q_i=x_i for i≥2. Nearest projection is inactive for sufficiently small t. The resulting valid P is not differentiable at any interior geometric profile. Thus even existence of a differentiable tangent projection cannot be inferred from Rademacher on ambient slices. At a finite boundary profile differentiability is in fact impossible for any retraction into Y: a smooth nonnegative boundary defining function composed with P has a local minimum there, whereas composition with J along an inward curve has nonzero first derivative.

## 3. Conditional C² first variation and Liouville transport

Assume now P is C² on an open neighborhood of the interior geometric sheet. Write T_x=DP(Jx), H_P=∇DP for the covariant second derivative (the source C(B) has its flat connection). For a fixed h∈C(B) let V_h(x)=T_x h. Consider φ_t=Jx+t h with affine probe derivative Q₀ fixed. Write A(t)=DP(φ_t)Q₀, transporting the target tangent space back to T_xX along p(t)=P(φ_t). Then |det A(t)|≤1 and A(0)=I, so tr A'(0)=0. Symmetry of the Hessian gives

    A'(0)e_i=H_P(h,Q₀ e_i)=∇_{e_i}V_h;
    div_X V_h=0.                                  (1)

By §1, V_h=n∫ h(b)u_b(x)dσ_x(b), with σ_x isotropic. In weak form (1) says div_x(u_b(x)σ_x(db))=0 as a measure-valued transport law.

This condition does NOT force constant curvature. The angular Liouville choice σ_x is a solution for every smooth metric in the stated interior domains. In the coordinates (x,b) on the unit tangent bundle given by the direction u_b, its Liouville measure is dvol_g(x)dσ_x(b). The geodesic flow is locally the vector field u_b in the x variable with b held fixed (the eikonal equation gives ∇_{u_b}u_b=0 and the boundary endpoint along the backward ray is fixed). Liouville invariance is precisely the weak transport identity. This argument does not require a smooth density in the ideal endpoint coordinate. For a C² equivariant P in the closed negative-curvature setting, the measure-valued law descends to an invariant measure on the compact unit tangent bundle. If that lift is absolutely continuous relative to Liouville, classical ergodicity of the latter gives normalized Liouville; singular invariant measures are not excluded by isotropy alone.

For tangent h=Q₀v at x, the first compatibility is also automatic directly: differentiating the retraction identity yields H_P(Q₀ v,Q₀ w)=−T_x Hess J(v,w). Taking the trace in w and using Hess a_b(u_b,v)=0 (eikonal) gives zero. Thus there is no first-order curvature-rigidity mechanism in this calculation.

## 4. Conditional C³ second variation

Assume P is C³ near the interior sheet. Define W_h(x)=H_P(Jx)[h,h]. Let R(U,V)Z=∇_U∇_VZ−∇_V∇_UZ−∇_[U,V]Z and Ric(v,v)=Σ_i〈R(e_i,v)v,e_i〉. The sign conventions are important. Write S_h=A'(0)=∇V_h and D(h,k,l)=∇_h H_P(k,l). This tensor is symmetric in the last two slots and satisfies

    D(h,k,l)−D(k,h,l)=R(T_x h,T_x k)T_x l.

Therefore, with e_i orthonormal,

    A''(0)e_i = D(h,h,Q₀e_i)
               = D(Q₀e_i,h,h)+R(V_h,e_i)V_h,
    tr A''(0) = div W_h − Ric(V_h,V_h).

Since t↦log det A(t) has a local maximum at 0 (det positive near identity), the exact necessary condition is

    div W_h−Ric(V_h,V_h)−tr[(∇V_h)²] ≤ 0.          (2)

For h invariant under the linear boundary relabeling action, e.g. a constant profile, the relevant fields descend to a closed negatively curved quotient. Integration by parts gives ∫ tr[(∇V_h)²]+Ric(V_h,V_h)=∫(div V_h)²=0 by (1): explicitly commute ∇_i∇_j V^i=∇_j div V+Ric_{jk}V^k in the integral of ∇_i V^j∇_j V^i. The divergence term integrates to zero. Thus (2) is pointwise equality for such h by continuity. This does not apply to an arbitrary fixed h that fails equivariance.

One also has a mixed second-variation condition. Vary the affine probe derivative by choosing continuous w_b⊥u_b and setting a_b(t)=normalize(u_b+t w_b); the resulting Q(t) has Q'(0)=Q_w (rows w_b), Q''(0) rows −|w_b|²u_b. Put U_h(Q_w)=H_P(h,Q_w·). The second derivative of log det yields (2) plus

    2tr U_h(Q_w) − 2tr(S_h T_x Q_w)
      − n∫|w_b|² dσ_x − tr[(T_x Q_w)²] ≤ 0,

where (2)'s left side is included in this inequality. For a descending invariant h the base term vanishes; scaling w by arbitrary real λ forces the linear term to vanish. These constraints are meaningful smooth jet conditions, but they do not currently yield a contradiction for any curvature metric. In particular a shift-invariant P can accommodate the constant-profile case with V_h=0. The existence of a smooth P, let alone an arbitrary Lipschitz P, has not been deduced from these necessary conditions.

## 5. A second-order obstruction to the angular linear-residual projection

The natural first-order compatible formula

    G(φ,x)=∫_B (φ(b)−a_b(x))u_b(x) dσ_x(b)=0,

with angular Liouville probability σ_x, might suggest a canonical local retraction P(φ)=x. At φ=Jx, D_xG=−I/n, so the implicit function theorem supplies such a local map whenever the density and action have the required differentiability. Its tangent derivative is exactly the optimal map of §1. Nevertheless it fails RC even arbitrarily near a geometric sheet in constant-curvature hyperbolic space (every n≥2) and at the center of a finite Euclidean ball.

For H^n of curvature −1, at a fixed o use visual angular density dσ_x/dσ_o=e^{−(n−1)b_ξ(x)}. Also Hess a_b=I−u_b⊗u_b. At x=o, let h(b)=u_{b,1}²−1/n under angular parametrization. It is even, of mean zero, and ∫ h u_b=0. At φ_t=J(o)+t h the unique nearby root of G remains o. Differentiating G in x there,

    D_xG = −I/n + t L,
    L = ∫ h(b)(I−n u_b⊗u_b)dσ_o.

The matrix L is real symmetric, trace zero, and nonzero: its (1,1)-entry is −n Var(u_1²)<0. The derivative in the profile variable along the fixed tangent Q₀ is I/n. Implicit differentiation gives

    DP(φ_t)Q₀=(I−nt L)⁻¹.

For every sufficiently small nonzero t the eigenvalues of I−ntL are positive, sum to n, and are not all equal. Its determinant is strictly less than one by AM–GM, so the probe Jacobian is strictly greater than one. The affine probe F(y)=φ_t+Q₀ y is coordinatewise 1-Lipschitz, and the strict violation persists on an open neighborhood by continuity. It is thus an actual a.e.-RC violation, not merely an exceptional derivative.

For a finite Euclidean ball of radius R centered at o, the angular measure on the boundary has density proportional to 〈b−x,n_b〉/|b−x|^n relative to boundary area. At the center ∇_x log density=−(n−1)u_b/R and Hess a_b=(I−u_b⊗u_b)/R. Hence the same computation gives L=R⁻¹∫h(I−n u_b⊗u_b)dσ_o, again nonzero symmetric traceless and again a strict violation. This does not contradict the independent valid Euclidean projection calibration in §2.

A variable-curvature version holds under the local regularity needed to differentiate the angular density: assume σ_x has a positive C¹ density in x with respect to a fixed boundary measure and the quantities below are continuous in the boundary coordinate (automatic at interior points of a smooth finite simple domain). Write w_b=∇log σ_x(b), K_b=Hess a_b+u_b⊗w_b. Liouville transport gives tr K_b=0. Since Hess a_b(u_b,·)=0, K_b is upper triangular in the decomposition span(u_b)⊕u_b⊥, with diagonal blocks −Δa_b and Hess a_b restricted to u_b⊥. In pinched negative curvature this tangent block is positive definite by Hessian comparison for Busemann functions; the same holds for finite distances in nonpositive curvature. Pick a nonnegative even function h of angular direction supported in small opposing caps, normalized to integral one. Then ∫ h u_b=0. The matrix L=∫h K_b can be made arbitrarily close to (K_{b+}+K_{b−})/2. These two matrices share the same axis, their tangent diagonal blocks sum to a positive definite matrix, and the axial diagonal sum is negative. Hence tr(L²)>0 for sufficiently small caps. Since tr L=0,

    det(I−ntL)=1−(n²t²/2)tr(L²)+O(t³)<1

for sufficiently small t≠0. The implicit projection has precisely the same fixed-tangent Jacobian violation. In the ideal variable-curvature case, the transverse C¹ regularity of visual density must not be presumed; this extension is conditional on it. The constant-curvature and finite nonpositive-curvature examples do not require that extra unresolved regularity.

This is an obstruction to an especially natural local extension of the exact tangent calibration, not a contradiction to abstract ACR. In particular it explains why a successful nonlinear projection (such as the hyperbolic n≥3 BCG-type construction) cannot simply integrate linear residuals against the geometrically natural angular measure.

## Source and status

Classical backgrounds: Burago–Ivanov, [Boundary rigidity and filling volume minimality of metrics close to a flat one](https://annals.math.princeton.edu/2010/171-2/p10); [Area minimizers and boundary rigidity of almost hyperbolic metrics](https://arxiv.org/abs/1011.1570); ordinary Liouville invariance, Hessian comparison, and ergodicity of closed negatively curved geodesic flows. No proof of ACR for variable curvature or smooth existence is claimed. The precise new work is the linear characterization, the smooth compatibility audit, the explicit valid nonsmooth sheet example, and the strict near-sheet failure of the linear angular-residual candidate.
