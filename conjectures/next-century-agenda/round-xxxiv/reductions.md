# Three century-pillar reductions from ACR

All deductions below use the same sharp retraction property. Classical metric geometry, Rademacher, area formula and basic degree/Hadamard theory are used in their standard forms. No 2025–2026 conjectural theorem is a load-bearing input. The constructions and comparison arguments are supplied explicitly.

## 1. Strict volume comparison via one local law

Lemma (volume-rigid comparison). Suppose f:N→M is a locally Lipschitz map between compact connected n-dimensional smooth Riemannian manifolds, possibly with boundary, carrying boundary to boundary. Suppose it has mod-two degree one (or oriented relative degree ±1), and |Jac f|≤1 a.e., with equality implying df is a linear isometry. Then Vol(N)≥Vol(M). If equality holds and f is one-to-one on the boundary, f is an isometry.

Proof. Nonzero degree ensures each interior point belongs to the image. By the area formula the integral of the absolute Jacobian is at least the volume of M, since the multiplicity is ≥1 almost everywhere. It is at most Vol(N). In the equality case the Jacobian is one a.e., the multiplicity is one a.e., and df is an isometry a.e. A Lipschitz map with operator norm of its differential ≤1 a.e. is globally nonexpanding for the length metrics: in local smooth charts approximate the Riemannian norms uniformly by constant inner products and integrate along almost every straight segment, pass to all segments by continuity, then use partitions of paths. The area formula with |Jac|=1 and multiplicity one gives preservation of the volume measure under pushforward. An interior point cannot map to the boundary: the preimage of a small radius-r boundary ball would contain a full radius-r interior ball, whose asymptotic volume is twice the boundary half-ball volume. Two distinct interior points cannot have the same image, since two disjoint small balls about them would map into one ball of asymptotically half the required volume. Boundary injectivity and degree now give a homeomorphism.

To see the inverse is also length-nonincreasing, work on compact subsets of the interiors. If along a sequence x_i,y_i with d_N(x_i,y_i)=s_i→0 one had d_M(fx_i,fy_i)≤(1−ε)s_i for fixed ε>0, the two open source balls of radius s_i/2 would be disjoint; their images lie in target balls of the same radii which overlap in volume at least c(ε,n)s_i^n, compared to the two Euclidean leading ball volumes. Uniform small-ball asymptotics contradict measure preservation. Hence the inverse has local length-distortion at most 1+o(1), uniformly on compact interior sets. Subdivide interior paths and take the limit; then approximate boundary paths by interior paths. Thus the inverse is nonexpanding as well. Metric isometry between smooth Riemannian interiors is smooth by the standard Riemannian isometry theorem; near smooth boundary it extends by normal collar coordinates. This proves the lemma. The same proof applies to closed manifolds, omitting boundary statements. ∎

## 2. Pillar A: strict minimal fillings and Michel boundary rigidity

Let (M,g) be a simple compact manifold. Let (N,h) be ANY compact connected smooth Riemannian n-manifold with boundary identified with B=∂M and with d_h(x,y)≥d_g(x,y) for x,y∈B. Define a simultaneous McShane action extension

    F(y)(b) = inf_{z∈B} [d_h(y,z)+d_g(z,b)].

Each coordinate is 1-Lipschitz in y, and the infimum is jointly continuous because B is compact. This is a single 1-Lipschitz map into C(B), and at y∈B, F(y)(b)=d_g(y,b): the upper bound follows from z=y, while the lower bound is the assumed boundary inequality followed by the triangle inequality in M. Thus P_M F restricts to the prescribed identity on the boundary. Since M is simple it is diffeomorphic to a ball via geodesic polar coordinates at an interior point. The connecting homomorphism in relative homology mod 2 identifies its fundamental class with that of the boundary, and naturality gives degree one of P_MF. RC plus Lemma 1 gives Vol(N,h)≥Vol(M,g), with equality only if there is a boundary-preserving Riemannian isometry. In particular this proves the classical strict minimal filling conjecture even in comparison with unrestricted topology (and at least for orientable fillings as usually stated).

If two simple manifolds have the same boundary distance, apply this comparison in both directions. Their volumes agree, and equality yields an isometry extending the boundary marking. This is Michel's problem in all dimensions, particularly the still-interesting dimensions n≥3. No minimization over a guessed competing metric or volume was assumed in the axiom.

## 3. Pillar B: Burns–Katok marked length spectrum rigidity

Let g,h be two negatively curved metrics on the same closed smooth manifold M, dimension n≥2. Their simply connected universal covers with these metrics are X,Y; Γ=π₁M acts by deck transformations. The identity lifts to a quasi-isometry (compactness makes the two lifted length norms uniformly equivalent), inducing an equivariant homeomorphism of their visual boundaries by the classical Morse lemma for pinched negative curvature. Identify them as B.

Assume the lengths ℓ_g(γ), ℓ_h(γ) of the marked closed geodesics agree for every γ≠1. We now explain how this identifies the two affine action spaces in a genuinely equivariant way.

### 3.1 Extracting the additive cross ratio

For either metric, define A(ξ,η)=inf_x [b_ξ(x)+b_η(x)] as in architecture.md. Put c(γ,ξ)=b_ξ(γ⁻¹o). The Busemann change-of-base identity gives

    c(γη,ξ)=c(γ,ηξ)+c(η,ξ).
    A(γξ,γη)−A(ξ,η)=−c(γ,ξ)−c(γ,η).

If a≠1 is a deck transformation, its two ideal fixed points a⁺,a⁻ are the endpoints of its axis, and c(a,a⁺)=ℓ(a), c(a,a⁻)=−ℓ(a). This follows by evaluating the cocycle on an axis point (basepoint changes cancel at a fixed point). Hence

    c(a^n,ζ)−nℓ(a)=A(ζ,a⁻)−A(a^nζ,a⁻).

Choose a,b with disjoint endpoint sets. By the north–south action on B, the attracting fixed point ξ_n of a^n b^n tends to a⁺ and b^nξ_n tends to b⁺. Indeed disjoint neighborhoods of the four endpoints can be chosen so that for all large n the product sends the complement of the b⁻ neighborhood into the a⁺ neighborhood, and its inverse has the reverse property. In a torsion-free cocompact negative-curvature deck group, nontrivial elements have axes. Shrink the neighborhoods to obtain the limits. The cocycle formula at ξ_n and the last identity yield

    lim_(n→∞) [ℓ(a^n b^n)−nℓ(a)−nℓ(b)]
    = A(b⁺,a⁻)+A(a⁺,b⁻)−A(a⁺,a⁻)−A(b⁺,b⁻).       (1)

All kernel arguments on the right stay off the diagonal, so continuity suffices; no rate or smoothness of the boundary identification is required.

The ordered endpoint pairs of deck axes are dense among distinct ordered boundary pairs. This is the classical density of closed geodesics in the unit tangent bundle for cocompact negative curvature, lifted to the boundary; alternatively the convergence action and ping-pong of independent hyperbolic elements supply density. It is a standard geometric-dynamics fact, not a hypothesized length-rigidity result. Approximate any four distinct boundary points by two disjoint axis pairs in (1). Equality of all lengths says that D=A_Y−A_X obeys

    D(x,z)+D(y,w)=D(x,y)+D(z,w)

for all distinct quadruples, and by relabeling, every pairing sum is equal. This proves the usual marked-length to cross-ratio bridge directly via the fixed-point cocycle (classically due to Otal).

For completeness this identity is equivalent to D(ξ,η)=v(ξ)+v(η) for a continuous v:B→R. Pick three distinct reference points a,b,c. Define v(a)=(D(a,b)+D(a,c)−D(b,c))/2, cyclically for the others, and for x distinct from them set v(x)=D(x,a)−v(a). The four-point identities imply D(x,b)=v(x)+v(b), D(x,c)=v(x)+v(c); for two further points use the pairing involving a,b to get D(x,y)=v(x)+v(y). Choosing a different reference away from any given point proves continuity there. Uniqueness follows since a function w with w(ξ)+w(η)=0 whenever ξ≠η vanishes if there are at least three boundary points.

### 3.2 Common equivariant action space

Translation S(u)=u+v is a sup-norm affine isometry between X and Y action spaces. Write C_i(γ,ξ)=b^i_ξ(γo_i). The kernel covariance identity equivalently reads

    A_i(γξ,γη)−A_i(ξ,η)=C_i(γ,γξ)+C_i(γ,γη).

Subtract and use D=v⊕v. Since decomposition as a sum of two identical one-variable functions is unique, one gets

    C_Y(γ,ζ)−C_X(γ,ζ)=v(ζ)−v(γ⁻¹ζ).

This is exactly S T^X_γ = T^Y_γ S. In particular S is not merely an unmarked isometry of Banach spaces; it respects the full deck action.

### 3.3 Rigidity by the same calibration

Consider the equivariant compositions

    f: X→Y,  f=P_Y S J_X,
    k: Y→X,  k=P_X S⁻¹ J_Y.

The inputs to P are distance-nonincreasing, hence RC applies. These maps descend to the compact quotients. The lifted identity map between the universal covers is Γ-equivariant; joining its images to f(x) by the unique target geodesic gives a continuous Γ-equivariant homotopy. The resulting quotient map is homotopic to the identity, so has degree one. The same holds for k. By Lemma 1, each quotient volume is ≤ the other, so equality holds. Each map is therefore an isometry inducing the given marking. This is Burns–Katok marked length spectrum rigidity in all negative-curvature dimensions, including the still-open global higher-dimensional regime.

The proof is not a use of an unproved assertion that a time-preserving flow conjugacy is smooth or that tangent fibers are intrinsically identical. Those conclusions would beg the rigidity question. The Banach-space map from the cross ratio is explicitly affine and equivariant; the retraction supplies the missing geometric information.

## 4. Pillar C: Gromov hemisphere filling-volume problem

Let N be any compact orientable Riemannian n-manifold with boundary marked by the unit round S^(n−1), with induced interior distances between marked boundary points at least the angular spherical distances. For 0<r<π/2 take M_r to be a spherical cap of radius r on the unit S^n, a simple compact domain. Mark its boundary by the unit directions v∈S^(n−1). The interior boundary distance of the cap is

    d_r(v,w)=arccos(cos²r+sin²r ⟨v,w⟩) ≤ arccos⟨v,w⟩.

The shorter great-circle arc lies in the cap (strict geodesic convexity, proved from its representation as x_(n+1)≥cos r in the sphere). Since d_h≥angular distance≥d_r, Pillar A gives Vol(N)≥Vol(M_r) for every r. Taking r↑π/2 yields Vol(N)≥Vol(S^n)/2. Hemisphere itself realizes equality. For n=2 this is Gromov's filling-area conjecture, with exact lower bound 2π for length 2π, regardless of orientable filling topology. The argument is a genuine limiting deduction; it does not assert existence of a calibrated retraction for the *closed hemisphere*, which is outside the strict-convexity domain. The mod-two proof in fact would yield the same comparison for nonorientable competitors if the axiom holds as stated.

These are two independent traditional rigidity settings (finite boundary and closed Anosov dynamics) plus a limiting sharp filling problem. Minimal filling and Michel rigidity are not counted as separate independent pillars; the hemisphere result is a further topological consequence in the same finite-boundary branch.


## 5. Further structural consequences

The finite comparison is not restricted to the ordinary one-sheet filling conjecture. For a boundary map p:∂N→∂M with d_g(p(x),p(y))≤d_h(x,y), use inf_{z∈∂N}[d_h(y,z)+d_g(p(z),b)] instead of the earlier extension. The identical argument gives P_MF|∂N=p, so for oriented relative degree k, the signed Jacobian formula proves Vol(N)≥|k|Vol(M). This is a stable degree-volume consequence of the same universal local law (compare the stable minimality discussed by Burago–Ivanov). We do not infer equality rigidity for |k|>1 from the degree-one lemma without another argument.

Even without ACR, whenever d_cal(M) is finite the same proof with any retraction budget d(P) gives Vol(N)≥|k|Vol(M)/d(P); take infimum of d(P) to replace it by d_cal(M). For negatively curved quotients with the same marked lengths, analogous maps yield
     
    1/d_cal(X) ≤ Vol(Y/Γ)/Vol(X/Γ) ≤ d_cal(Y),

using the association of the denominator to the target (infinite budget gives a vacuous bound). The equal-volume rigidity still needs attainment and rigid equality for both. Thus the action-space distortion is a genuine cross-sector invariant, not a renaming of a scalar isospectral condition.
