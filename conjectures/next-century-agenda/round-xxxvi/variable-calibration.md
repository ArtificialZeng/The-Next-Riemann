# Global equivariant quadratic calibration for almost hyperbolic surfaces

Let (Σ,g₀) be a closed hyperbolic surface, f∈C∞(Σ), and g_ε=e^(2εf)g₀. Let X be its universal cover, Γ its deck group, B=∂∞X and o a basepoint. All quantities below refer to g_ε unless specified. Write b_ξ(o)=0 and v_ξ=grad b_ξ pointing away from ξ.

**Theorem.** For sufficiently small |ε| there is a globally Lipschitz retraction P_ε:C(B)→X fixing J_ε(x)(ξ)=b_ξ(x), equivariant for the exact affine deck action, and satisfying on every locally nonexpanding Riemannian two-probe F

    |Jac(P_ε F)|≤1/(1−C₄² ε²)≤1+Cε²                  (1)

almost everywhere, with constants independent of the profile and location. In particular 1≤d_cal(X,g_ε)≤1+Cε². At every J_ε(x) the exact infinitesimal calibration is DP(h)=2∫ v_ξ h dμ_x with uniform angular visual measure μ_x, so the sheet equality test is rigid. By the envelope theorem in this round the same existence and budget bound hold on arbitrary bounded profiles.

**Priority scope.** The equation and trace cancellation are established Burago–Ivanov ideas, not a new local projection method: [arXiv:1011.1570](https://arxiv.org/abs/1011.1570), Definition 4.3, Lemma 3.8, Lemma 4.7, Proposition 5.1, proof of Proposition 6.1 (equation (6.10)) and Lemma 6.5. Their almost-hyperbolic setting extends a compact perturbation by the standard metric, treats a bounded profile region and uses a centered compression for exact local filling. Here we verify elementary angular regularity, uniform properness and the global periodic equivariant quadratic estimate on the entire profile space, with no compression. This is a geometric extension of their projection, not a claim of invention or previous unavailability of all such estimates.

## 1. Uniform angular regularity from finite-horizon Riccati

The conformal formula K_ε=e^(−2εf)(−1−εΔ₀f) and compactness imply

    ||K_ε+1||∞+||grad K_ε||∞≤C₀|ε|.

Choose a≤1≤b with −b²≤K≤−a², |a−1|+|b−1|≤C₁|ε| and b<2a for small ε. For the positive horosphere curvature κ of the Busemann Hessian, Riemannian comparison gives

    Hess b_ξ=κ(I−v_ξ v_ξᵀ),  a≤κ≤b.

In a local oriented orthonormal frame v=(cosθ,sinθ), let J denote a quarter-turn. We show that κ(x,θ) is continuously differentiable in the angular variable, its angular derivative is jointly continuous, and

    |κ−1|+|κ_θ|≤C₂|ε|.                                (2)

Along a ray γ toward ξ with velocity −v, κ satisfies κ'=κ²+K. Approximate by κ_T solving this equation with terminal value κ_T(T)=1. Backward comparison keeps κ_T in [a,b]. The difference of any two solutions obeys a linear equation with coefficient κ_T+κ≥2a, so

    |κ_T(t)−κ(t)|≤(b−a)e^(−2a(T−t)).

Let Y(t) be the Jacobi field of the angular variation, with Y(0)=0 and |∇_tY(0)|=1. The curvature bounds give |Y(t)|≤sinh(bt)/b by Rauch comparison. Differentiate the finite terminal-value equation (its terminal derivative is zero) and solve the resulting linear ODE:

    ∂θ κ_T(0)=−∫₀ᵀ exp(−2∫₀ᵗ κ_T(s)ds) <grad K(γ(t)),Y(t)> dt.

Its norm is at most

    ||grad K||∞∫₀∞ e^(−2at)sinh(bt)/b dt
       = ||grad K||∞/(4a²−b²).

This is O(|ε|) uniformly. On any fixed t interval the Riccati approximation converges uniformly, and the tails are uniformly integrable by b<2a. In compact sets of initial conditions, the ray and Jacobi field depend smoothly on initial data; the displayed integrals therefore converge uniformly. Uniform convergence of κ_T and its angular derivatives proves (2). In the universal cover the estimates are uniform by periodicity. This is an elementary surface-level proof; no transverse foliation smoothness is assumed merely from sectional pinching.

## 2. Exact visual-density derivative

Let μ_x be pushforward of normalized angular measure on T_x¹X to the backward ideal endpoints. We prove that it has positive continuous density ρ_x with respect to μ_o, continuously differentiable in x with derivative jointly continuous, and

    grad_x log ρ_x(ξ)=−κ v_ξ+κ_θ Jv_ξ.                 (3)

Choose any smooth path x(t) with an oriented orthonormal frame parallel along it. Hold ξ fixed, let θ(t) be the angle of v_ξ(x(t)) in that frame. The Busemann Hessian gives the ODE θ'=κ(x,θ)<x',Jv>. By (2) its vector field is C¹ in θ, with jointly continuous derivative. Thus the angular map from the initial visual circle to the terminal visual circle is a C¹ diffeomorphism with positive angular Jacobian. Take paths starting at o; the density of μ_x relative to μ_o is precisely this positive Jacobian, since both measures are uniform in their own angular coordinates. Differentiating its logarithm along the path gives

    d_t log ρ_x(ξ)=∂θ(κ<x',Jv>)=κ_θ<x',Jv>−κ<x',v>.

Continuity in x,ξ follows by choosing geodesic paths from o to x and the continuous dependence of the differentiated ODE on these paths. At endpoints the equality for arbitrary smooth continuations yields the x-derivative and (3). In particular

    ||grad logρ+v||≤C₃|ε|,       div_x(ρ v)=ρ(κ−κ)=0.

This is the exact Liouville transport cancellation. The choice of orientation does not affect (3); under orientation reversal both κ_θ and J change sign. On a nonorientable quotient the proof runs in local oriented frames on the universal cover and all identities are isometry-natural.

## 3. The global angular barycenter

For φ∈C(B) set

    G_φ(x)=∫ exp(2(b_ξ(x)−φ(ξ))) v_ξ(x) dμ_x(ξ),
    s_φ(x)=∫ exp(2(b_ξ(x)−φ(ξ))) dμ_x(ξ)>0,
    dν=s_φ(x)^(-1) exp(2(b_ξ(x)−φ(ξ)))dμ_x.

With the convention (v⊗w)z=v<w,z>, differentiate using (3). The normalized covariant derivative is

    A=s_φ^(-1) ∇G_φ
     =∫[Hess b_ξ+v_ξ⊗(2v_ξ+grad logρ)]dν
     =I+E,
    E=∫[q(I−2vvᵀ)+q_θ v⊗Jv]dν,   q=κ−1.             (4)

Every summand of E has trace zero, and (2) implies ||E||op≤C₄|ε| uniformly in φ,x, because ν is a probability measure. Thus tr A=2 exactly. This is stronger than an uncontrolled first-order determinant estimate.

**Unique zero.** For small ε, the symmetric part of ∇G_φ dominates (1−C₄|ε|)s_φ I. If two zeros existed, integrating the derivative of <G_φ,γ'> along their unit-speed connecting geodesic would give a strictly positive difference, impossible.

**Existence at arbitrary profiles.** For any unit ray γ from o, focus on the angular hemisphere of ξ with <v_ξ(o),γ'(0)>≥0. It has μ_o mass 1/2. The function w=<v_ξ(γ(R)),γ'> satisfies w'=κ(1−w²)≥a(1−w²), so w≥tanh(aR). Integrating gives b_ξ(γ(R))≥(log cosh(aR))/a≥R−(log 2)/a. Also (3) and ρ_o=1 give ρ_{γ(R)}≥e^(−(1+C₃|ε|)R). Consequently

    s_φ(γ(R))≥(1/2)e^(−2||φ||∞−2log2/a) e^((1−C₃|ε|)R).

This bound holds uniformly in all ray directions. Along each ray the derivative of <G_φ,γ'> is at least (1−C₄|ε|)s_φ, which grows exponentially; the initial value is bounded in absolute value by e^(2||φ||∞). Hence G_φ points strictly outward along the boundary of every sufficiently large metric disk about o. In the exponential chart its outward radial component is positive on the Euclidean coordinate sphere (Gauss lemma); the vector field has a zero inside by Brouwer: a nonzero vector field on the disk would give a map from the disk to its boundary by the normalized negative vector field, with no fixed point on the boundary because it points inward there, contradicting Brouwer. Thus the unique zero exists on the whole X, with radius possibly dependent on φ but with all derivative estimates uniform.

Define P_ε(φ) as this zero. At φ=J_ε(x), weights are one and ∫v dμ_x=0, so P_ε J_ε=id. For the affine action (γφ)(ξ)=φ(γ⁻¹ξ)+b_ξ(γo), the Busemann cocycle and μ_{γx}=γ_*μ_x give G_{γφ}(γx)=dγ G_φ(x), hence exact equivariance. This is a global periodic construction, not a radial compression at a distinguished point.

## 4. The quadratic budget and exact sheet tangent

The density and Busemann regularities just proved imply G is C¹ in x and Fréchet C¹ in the bounded continuous profile variable by dominated differentiation of the exponential. At each zero the x-derivative s_φ A is invertible. The implicit function theorem and uniqueness give P_ε globally C¹ and

    DP_ε(h)=A^(-1) 2∫ v h dν,
    ||DP_ε||≤2/(1−C₄|ε|).

The uniform derivative bound along line segments in the Banach domain gives global Lipschitz continuity. For any local nonexpanding two-probe F, scalar Rademacher and Fubini give gradients a_ξ with |a_ξ|≤1 at almost every probe point for μ_o-almost every ξ. The finite-dimensional composition P_ε F is Lipschitz locally and differentiable a.e. Differentiating the implicit equation at these points by dominated convergence (bounded scalar difference quotients, compact location/neighborhood) gives

    D(P_ε F)=A^(-1)B,   B=2∫ v⊗a_ξ dν.

The nuclear norm of B is at most 2, hence |det B|≤1 by AM–GM on singular values. Since A is 2×2, tr E=0 and ||E||≤C₄|ε|, the exact identity det A=1+det E gives det A≥1−C₄²ε². This yields (1); no Banach-valued Rademacher theorem is used.

On the geometric sheet ν=μ_x is uniform angular measure. The integrand in E is d_θ(q v⊗Jv), since (Jv)(Jv)ᵀ−vvᵀ=I−2vvᵀ. Its integral vanishes, hence A=I and DP(h)=2∫v h dμ_x. It has the full optimal infinitesimal bound and rigid equality by isotropic covariance (Round XXXV). This sheet result alone does not control every off-sheet profile.

## 5. Sharp algebraic warning: second-order expansion cannot be discarded

Even trace zero and exact isotropic covariance of ν do not force det A≥1. For a pointwise angular model choose q(θ)=δ cosθ and ν=(1+α cos3θ)dθ/(2π), |α|<1. First moments vanish, and second moments give I/2 by Fourier orthogonality. In (4) the off-diagonal entries integrate to zero by parity; the first diagonal integrand equals −δ cosθ/4−3δ cos3θ/4, so E=diag(−3δα/8,3δα/8). For a_θ=v(θ), B=I. The modeled Jacobian is

    |det(A^(-1) B)| = 1/(1−9δ²α²/64)>1

if δα≠0 and |δα| is small. This is an exact algebraic countermodel to claiming exact contraction from the trace estimate and covariance alone. We do not assert that this prescribed entire angular Riccati curvature is realized by a closed perturbed metric. Hence it is not even a demonstrated geometric counterexample to this specific barycenter, much less an all-retraction no-go.

## 6. Literature boundary and conclusion

Burago–Ivanov 2013 already wrote the exponential visual-measure formula and the key first-order trace cancellation, including the quadratic matrix estimate; their exact near-hyperbolic strict filling result uses a further origin-centered compression on a bounded-profile domain. Ruan [2201.09175](https://arxiv.org/abs/2201.09175) develops the corresponding rank-one symmetric/near-symmetric determinant machinery. Neither the global equivariant domain nor the angular regularity for a periodic perturbation should be assumed simply by dropping a compact-support condition. Our proofs above supply those ingredients directly for surfaces with specified smooth curvature perturbations, rather than asserting them from pinching alone. The result is a global nonconstant-curvature quantitative calibration theorem, not exact budget one, not a proof of the general Burns–Katok conjecture, and not a proof of novelty of its classical barycenter mechanism.

The exact critical probe from the envelope theorem now supplies the unconditional global comparison Vol(X/Γ)≤(1+Cε²)L² Vol(Y/Γ) for these targets. It is an upper distortion estimate; no equality rigidity is inferred at a budget greater than one.

## 7. Explicit curvature-derivative budget beyond a chosen conformal path

The proof in fact uses only the following uniform conditions in dimension two, after normalizing a reference constant curvature to −1: −b²≤K≤−a², 0<a≤1≤b<2a, smooth bounded geometry from cocompactness, and

    D = max(1−a,b−1) + ||grad K||∞/(4a²−b²) < 1.

The norm of the matrix integrand in E in (4) is at most |q|+|q_θ|≤D, because I−2vvᵀ is an orthogonal reflection and v⊗Jv has norm one. The visual-density deviation in (3) is also at most D. Thus the same monotonicity and properness arguments give the completely explicit uniform certificate

    d_cal(X) ≤ 1/(1−D²).

This yields the quadratic conformal estimate in (1), and applies without a specified conformal parametrization to every smooth closed surface satisfying these normalized conditions. The quantity d_cal is invariant under constant scaling of the Riemannian metric: multiply every action profile by the length scaling, conjugate the retraction by that multiplication and scale the probe source metric correspondingly. The two Jacobian scaling factors cancel, and the same argument with inverse scaling gives equality of the infima. One may therefore optimize the explicit bound over the reference curvature scale. This is not a bound in terms of sectional pinching alone: control of the curvature derivative is genuinely used for (2).
