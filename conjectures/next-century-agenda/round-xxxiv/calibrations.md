# Exact calibration theorems for the rigid action retraction

The two primary models below establish the full RC property, not merely endpoint volume rigidity. The hyperbolic projection is explicitly due to Burago–Ivanov (2013, arXiv:1011.1570, §4, Definition 4.3); we rederive its universal probe inequality and equality case to lock normalizations. The finite Euclidean formula is an explicit directional extension/projection proof using the classical area-projection mechanism. No novelty priority is claimed for the general projection technique.

## A. A common elementary determinant lemma

Let (Ω,μ) be a probability space, and v,w measurable vector-valued maps into Euclidean n-space with |v|,|w|≤1. Set H=∫vvᵀ, K=∫wwᵀ, C=∫vwᵀ. Then

    |det(n C)| ≤ 1,
    |det(n C)| = 1  ⇒ n C is orthogonal.                         (2)

The block matrix [[H,C],[Cᵀ,K]] is positive semidefinite because its quadratic form is the integral of a square. If H is singular, C has range in im H, hence det C=0. Otherwise its Schur complement gives K≥CᵀH⁻¹C; determinant comparison of positive semidefinite matrices follows by diagonalizing after K^(−1/2) conjugation when K>0, and otherwise by continuity. Thus det C²≤det H det K. Since tr H,tr K≤1, arithmetic–geometric mean bounds each determinant by n^(−n). Equality forces both H=K=I/n and CᵀH⁻¹ C=K; then (nC)ᵀ(nC)=I. This lemma captures the calibrated n-volume condition, not an operator-norm contraction.

For local 1-Lipschitz maps F from Riemannian probes into C(B), individual scalar coordinate functions or uniformly 1-Lipschitz scalar functionals of F have gradient norm≤1 almost everywhere. When integrating a continuously parametrized family, Rademacher and Fubini give this for almost every pair of point and parameter. Directional difference quotients are uniformly locally bounded, so differentiation of the integrals is justified by dominated convergence at almost every point. This avoids differentiability claims for arbitrary Banach-valued Lipschitz maps.

## B. Finite boundary: every Euclidean convex body

Let K⊂R^n be a compact convex body with nonempty interior, in particular any smooth strictly convex Euclidean domain. For each v∈S^(n−1) and u∈C(∂K) define the real functional

    l_v(u)=min_{b∈∂K}[u(b)+v·b].

It is 1-Lipschitz in the sup norm and varies continuously in v. Define the unprojected map Q:C(∂K)→R^n by

    Q(u)=n ∫_(S^(n−1)) v l_v(u) dσ(v),

with σ normalized round angular measure, and P(u)=nearest_K(Q(u)). For u=J_K(x), triangle inequality gives |x−b|+v·b≥v·x. Along the ray x−t v until it meets the boundary equality holds. Thus l_v(J(x))=v·x. Since ∫ vvᵀ dσ=I/n, Q(J(x))=x and P is a retraction. The formula is globally Lipschitz (constant at most n for Q) and coordinate invariant under Euclidean rigid motions, including translations since the integral vvᵀ is I/n. For an intrinsic Euclidean domain isometry, this also gives equivariance.

Let F be any allowed n-dimensional probe, w_v=gradient of l_v∘F at a differentiability point. The derivative of QF is n∫ v w_vᵀ dσ. Lemma A proves the calibrated determinant and equality. Nearest_K is 1-Lipschitz by the elementary convex projection angle inequality. At common differentiability points of the finite-dimensional composites, |d(PF)t|≤|d(QF)t| for every vector t; hence |Jac(PF)|≤|Jac(QF)|≤1. Equality gives d(QF) orthogonal and d(PF) contraction with all singular values one. This proves RC in every dimension.

This is not a globally nonexpanding projection on action space: in dimension at least two such a retraction cannot exist, as shown in obstruction.md. The valid contraction is exactly the n-dimensional Jacobian. The model also proves the full Euclidean minimal filling comparison by the reduction theorem without reconstructing a competing metric directly.

## C. Ideal boundary: hyperbolic space in all dimensions n≥2

Work in the hyperboloid model H^n={x:<x,x>_L=−1,x_0>0}, with Minkowski inner product diag(−1,1,...,1), and basepoint o=(1,0,...,0). For ξ∈S^(n−1) set l_ξ=(1,ξ), a future null vector. Then

    e^{b_ξ(x)} = −<x,l_ξ>_L,

and grad b_ξ is unit, Hess b_ξ=g−db_ξ⊗db_ξ, so Hess(e^{b_ξ})=e^{b_ξ}g. These formulas follow by differentiating the restriction of the Lorentz-linear functional to the hyperboloid, whose second fundamental form is the metric. In particular b_ξ(o)=0. The visual angular probability at x is

    dν_x(ξ)=e^{−(n−1)b_ξ(x)}dν_o(ξ).

For example in the unit ball model b_ξ(x)=log(|x−ξ|²/(1−|x|²)); the boundary conformal scale of the Möbius map taking x to the origin is its inverse exponential, so the (n−1)-dimensional surface measure changes by precisely the displayed density. This also establishes the normalization ∫dν_x=1.

Define (Burago–Ivanov's hyperbolic projection)

    V(u)=∫ e^{−n u(ξ)} l_ξ dν_o(ξ),
    P(u)= V(u)/sqrt(−<V(u),V(u)>_L).

The vector V is strictly future timelike: its positive time component strictly exceeds the Euclidean norm of its spatial component, by strictness of the triangle inequality for positive full-support weights. Thus P is defined and smooth as a map on all continuous bounded u, and locally Lipschitz in the uniform norm. Equivalently it uniquely minimizes

    y ↦ ∫ e^{b_ξ(y)−n u(ξ)}dν_o(ξ)
      = −<y,V(u)>_L,

because this is a positive constant times cosh d(y,P(u)). At u=J(x), the first derivative at x is ∫grad b_ξ(x) dν_x(ξ)=0 by angular symmetry. Hence P(J(x))=x.

For an isometry γ, write c(ξ)=b_ξ(γo). Under ξ=γη the objective at (γy,T_γ u) has exponent b_η(y)+c(γη)−n[u(η)+c(γη)]. Change of angular measure multiplies by exp((n−1)c(γη)), by the visual density identity. All c terms cancel, so the unique minimizer is γP(u). This establishes full equivariance, not just equivariance under one deck lattice.

At y=P(F(x)) the critical-point equation is ∫e^{b_ξ(y)−nF(x)(ξ)} grad b_ξ(y)dν_o=0. Normalize this positive measure to probability μ. Differentiating with respect to the finite-dimensional probe at almost every x, using the Hessian identity and the critical-point equation, gives

    d(PF) = n∫ v_ξ w_ξᵀ dμ(ξ),

where v_ξ=grad b_ξ(y) has norm one and w_ξ=grad(F(·)(ξ)) has norm ≤1. Indeed, the y-derivative of the weighted gradient is e^{b_ξ} times the metric identity, and the x-derivative of the weight alone is −n e^{b_ξ−nF} w_ξ; division by the total mass gives the formula. Lemma A yields the absolute Jacobian bound and equality forces orthogonal differential. This proves the full ideal RC axiom for H^n in *every* dimension n≥2. Constant curvature −κ² follows by scaling the metric and action coordinates with factor κ⁻¹ (Jacobian comparison is dimensionless).

Moreover architecture.md's exact finite-to-ideal extension implies RC for every smooth strictly convex compact hyperbolic domain, via P and nearest-point projection. This is a genuine mixed observer calibration, not an appeal to boundary distance rigidity as a black box.

## D. Independent hyperbolic barycenter comparison, and a sharp normalization warning

A superficially similar Besson–Courtois–Gallot-type map uses the measure e^{−(n−1)u}ν_o and minimizes the average of b_ξ itself. It is also an equivariant retraction: the visual density above gives P(J(x))=x. The objective is strictly convex, since its Hessian is I−H with H=∫vvᵀ and the measure has full support. It is proper: outside a fixed small boundary cap about the radial direction of y, b_ξ(y)≥d(o,y)+C, whereas everywhere b≥−d(o,y); the cap can be chosen to have uniformly small mass because the density is bounded. Thus it has a unique minimizer. The Hessian is positive definite, giving a locally Lipschitz barycenter map by the implicit function theorem (also for parameter u in C(B)).

On a unit-Lipschitz test F its derivative is (n−1)(I−H)⁻¹ C, with H,C,K as in Lemma A under the normalized positive measure. We obtain

    |Jac| ≤ (n−1)^n n^(−n/2) sqrt(det H)/det(I−H).

For n≥3 this is ≤1, with equality only if H=K=I/n and C=O/n. To see the required elementary optimization write λ_i>0, Σλ_i=1, and maximize f=sqrt(∏λ_i)/∏(1−λ_i). At an interior constrained critical point the derivative 1/(2λ)+1/(1−λ) is constant. Distinct values a<b then satisfy (1−a)(1−b)=2ab, or a+b+ab=1; the derivative equation has at most two positive solutions. There cannot be two occurrences of b (because a+2b≤1 would imply b≤ab). With one b and n−1 occurrences of a, substitution gives (3−n)a−(n−1)a²=0, impossible for n≥3. Thus the only critical point is uniform. At a boundary with no λ_i→1 the value tends to zero. If λ_1→1 with ε=1−λ_1, AM–GM gives f=O(ε^((n−3)/2)); for n=3 limsup≤1/2, below f(1/3,1/3,1/3)=(√3/2)^3. This proves the maximum at 1/n and the asserted equality. Equality in the determinant covariance bound then makes the derivative orthogonal.

But this **particular** barycenter formula fails RC in dimension two. At o take four directions v=(±cosθ,±sinθ) of equal weights, 0<θ<π/4, and set test gradients w=(±1/√2,±1/√2) with matching signs. Gradients have norm one, ∫v=0; H=diag(cos²θ,sin²θ), C=diag(cosθ,sinθ)/√2, so the barycenter derivative has determinant 1/(2cosθ sinθ)>1. Smooth positive even densities concentrating in small arcs around the four points, and continuous norm≤1 test gradients agreeing there, give genuine continuous action-space inputs and the same strict inequality by continuity. Namely choose u=−log(density) in this dimension, so the center is o by symmetry, and F(z)(ξ)=u(ξ)+w(ξ)·z for a small Euclidean probe. The e^{b−nu} projection in §C does not suffer this failure. This exact comparison makes the calibrating exponent and objective substantive rather than a cosmetic normalization.

