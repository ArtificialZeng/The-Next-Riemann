# Rank-one symmetric calibration, exact exponent intervals, and anisotropic failure

The constant-sectional-curvature restriction is removed for the symmetric models. We explicitly credit Yuping Ruan's [2201.09175](https://arxiv.org/abs/2201.09175): Definition 4.5, Lemmas 4.4, 5.2, 5.6, Proposition 5.13 and Appendix A in the primary manuscript construct the exponent-two projection and the corresponding symmetric-space determinant machinery. The proof here recovers the global ACR formulation at symmetry and adds an elementary valid range of exponential weights and a sharp counterexample to unrestricted weights. No priority claim is made for Ruan's projection or the basic symmetric-space result. His near-symmetric finite-region theorem does not prove a global equivariant variable-curvature retraction.

## 1. Common geometric normalization

Let X be a simply connected negatively curved rank-one symmetric space, normalized to sectional curvature in [−4,−1] (some low-dimensional types have a single curvature). Let N be its real dimension and d the real division-algebra dimension: d=1 real, 2 complex, 4 quaternionic, 8 Cayley (N=16). In this normalization entropy h=N+d−2. For unit v=grad b_ξ at a given point and Π_v the orthogonal projection onto the real d-dimensional distinguished line containing v, the Busemann Hessian is

    Hess b_ξ = I + Π_v − 2 vvᵀ.

For complex Π_v=vvᵀ+Jv(Jv)ᵀ (eigenvalues of Hess 0,2,1,1 in CH²), and quaternionic add the three quaternionic complex structures. For real Π_v=vvᵀ. The Cayley version uses the octonionic line, not a fictional globally fixed set of seven complex structures. These are standard rank-one Hessian and visual-density formulas, with the normalization explicitly checked in Ruan.

For a>0, define the exponential retraction candidate

    P_a(f)=argmin_x ∫ exp(a b_ξ(x)−(h+a) f(ξ)) dμ_o(ξ).

Here μ_o is normalized angular visual measure, dμ_x=e^(−h b_ξ(x)) dμ_o. The objective is strictly convex since the Hessian of e^(a b)/a is e^(a b)(Hess b+a vvᵀ), positive definite. It is proper: the hemisphere of directions at o pointing at angle at least π/2 from x has μ_o mass 1/2, and by curvature comparison K≤−1 its normalized Busemann function is at least log cosh(dist(o,x))≥dist(o,x)−log2. The objective is bounded below by (1/2) exp(a(dist−log2)−(h+a)||f||∞), going to infinity. Thus the minimizer is unique and the implicit-function theorem gives local smoothness in bounded continuous f (indeed in bounded measurable profiles modulo visual nullsets). At f=J(y) the critical-point equation reduces to ∫grad b_ξ(y)dμ_y=0, so P_a J=id. Under natural affine isometry action, b_(gξ)(gy)=b_ξ(y)+b_(gξ)(go) and the exponent difference a−(h+a)=−h produces exactly μ_(go)=g_*μ_o. Hence P_a is equivariant under all isometries, for every a>0. Equivariance and the identity on the sheet alone do not ensure calibration.

For a nonexpanding Riemannian N-probe F, at a.e. point set x=P_a(F), use probability ν proportional to the objective weight there, and write v=grad b_ξ(x), w=gradient F(·)(ξ). Then |v|=1, |w|≤1. Fubini, scalar Rademacher and bounded difference quotients justify differentiation as in Round XXXIV; no Banach-valued differentiability of F is presumed. Define

    H=∫ vvᵀ dν; W=∫ wwᵀ dν; C=∫ vwᵀ dν; S=∫ Π_v dν.
    d(P_a F) = (h+a) [I+S+(a−2)H]⁻¹ C.                          (1)

Block covariance positivity gives |det C|≤sqrt(det H det W)≤N^(−N/2)sqrt(det H). Equality when H=W=I/N and C=O/N means the derivative in (1) is orthogonal.

## 2. Exponent a=2: all four rank-one types

For a=2, (1) contains I+S. For complex/quaternionic spaces S=H+Σ_{α=1}^{d−1}J_α H J_αᵀ. It commutes with the relevant structures and has eigenvalues λ_j≥0 each of multiplicity d, j=1,…,m=N/d, with Σ_j λ_j=1 (trace S=d). For real the statement uses d=1. By concavity of logdet under the d orthogonal conjugations, det H≤det(S/d). Thus

    Jac ≤ (N+d)^N (Nd)^(−N/2) ∏_j [λ_j/(1+λ_j)²]^(d/2).

The function log λ−2log(1+λ) is strictly concave on (0,1] since −1/λ²+2/(1+λ)²<0. Hence the product is maximized at λ_j=d/N, where substitution gives exactly 1. Nonzero determinant equality forces H=S/d=I/N by strict logdet concavity, W=I/N, C=O/N. Then (1) gives O. Singular cases have zero determinant. This includes all CH^m and HH^m, notably CH² where true anisotropic Hessian values are present.

### Cayley plane without illicit associative matrices

Use Ruan Appendix A.5 and Lemma 5.6 for the Cayley line. For v=(p,q)∈O² unit, p≠0, its line is {(z,z(p⁻¹q)):z∈O}; vertical if p=0. Denote R_c(z)=zc. Norm multiplicativity and the octonionic inner-product identity give R_c* = R_(bar c), R_c* R_c=|c|² I. The orthogonal rank-eight projector onto the graph is therefore

    Π_v = [[ |p|² I, R_(bar q p) ],
           [ R_(bar p q), |q|² I ]].

The formula follows by graph projection using c=p⁻¹q and 1/(1+|c|²)=|p|²; it extends at p=0. We use only inverse property of the normed division algebra (p(p⁻¹q)=q), not associativity of arbitrary triple products.

Let A=∫|p|², z=∫bar p q. Then S has block form [[A I,R_(bar z)],[R_z,(1−A)I]]. Its two eigenvalues
     
    λ_±=(1±sqrt((2A−1)²+4|z|²))/2

each occur eight times, with λ_++λ_−=1 and 0≤λ≤1. For z≠0 this follows by orthogonally identifying the two blocks via R_z/|z|; the zero case is immediate. The inner-product identity ⟨p z,q⟩=⟨z,bar p q⟩ gives

    tr(HS)=∫⟨v,Sv⟩ = A²+(1−A)²+2|z|² = λ_+²+λ_−².

With tr H=1, this forces traces of H on the distinct eight-dimensional eigenspaces of S to be λ_±. Fischer's block determinant inequality and AM–GM give det H≤(λ_+/8)^8(λ_−/8)^8=det(S/8). If the two coincide, trace 1 gives the same inequality directly. Equality at the isotropic optimizer implies H=I/16. Apply the previous determinant proof with d=8,m=2,N=16. This gives a globally well-defined, equivariant rigid Jacobian retraction for the Cayley plane using the actual octonionic block algebra.

## 3. A different exponent interval, not just Ruan's calibrated a=2

For real, complex and quaternionic types take a≥1. Put c=a+d−2≥0. Now the denominator in (1) is

    I+(a−1)H+Σ_(α=1..d−1)J_α H J_αᵀ.

For c>0 this is a convex combination of the orthogonal conjugates of I+cH with weights (a−1)/c and 1/c; logdet concavity bounds its determinant below by det(I+cH). When c=0 the same is the identity. Write the N eigenvalues of H as x_i≥0, Σx_i=1. Equation (1) gives the upper bound

    (N+c)^N N^(−N/2) ∏ sqrt(x_i)/(1+c x_i).                      (2)

There is an elementary smoothing proof throughout 0≤c≤2+2sqrt2. For a pair of eigenvalues with sum t≤1 and product p∈[0,t²/4], the pair factor equals sqrt(p)/(1+ct+c²p), increasing in p as long as c²p≤1+ct. This always holds in that range of c since c²t²/4≤1+ct. It is strictly increasing on the open interval (even at the threshold). Thus replacing any unequal pair by its average strictly improves the product unless the product was zero (zero cannot be a maximum). The unique maximizer is x_i=1/N. Evaluation of (2) gives exactly 1. Equality H=W=I/N and C=O/N implies d(P_aF)=O. This proves entire valid exponential intervals:

    real:       1 ≤ a ≤ 3+2sqrt2,
    complex:    1 ≤ a ≤ 2+2sqrt2,
    quaternion: 1 ≤ a ≤ 2sqrt2.

This proof does not exhaust the possible parameter range and does not apply the fixed-J argument to Cayley. In particular a=1 in CH^m gives derivative (N+1)(I+JHJᵀ)⁻¹ C and a correct retraction, rather than a real-hyperbolic formula with the wrong entropy. These simple weighted covariance estimates supply a broader positive calibration than one isolated exponent. The claim is not that no such inequality appeared previously.

## 4. Anisotropy is a real test: a=12 on CH² fails

Take a=12 (h=4). Let H=diag(1/3,1/3,1/6,1/6) in J-pairs. Choose the equally weighted sixteen antipodal sign vectors v=(±sqrt(x_i)) and w=(±1/2) with matching signs. Then W=I/4, C=diag(sqrt(x_i)/2), and S=2H. The eigenvalues of the denominator in (1) are 5,5,3,3. An exact computation gives

    |Jac(P_12 F)| = 2048/2025 > 1.

More generally if H has pairs (1±t)/4 the ratio is (1−t²)/[1−(a/(a+4))² t²]², which for small nonzero t is strictly bigger than one whenever a>4(sqrt2+1). The counterexample does not use a singular or signed probability: approximate the sign-vector distribution by smooth positive even densities on the visual sphere, choose f=−log(density)/(h+a), so symmetry fixes P_a(f)=o, and continuous vectors w of norm≤1 matching the sign choices near their atoms. Then F(y)(ξ)=f(ξ)+⟨w_ξ,y⟩ is nonexpanding, with strict violation at o stable under the approximation. By smoothness and continuity the determinant exceeds 1 on an open probe neighborhood, an a.e. violation. This defeats the unrestricted exponent family, not the a=2 or interval models. It is not a counterexample to abstract ACR.

### Standard entropy-weight BCG also survives CH²

The usual BCG linear Busemann barycenter with a=0 limit (weight e^(−4 f), objective ∫b) is not destroyed by complex-line concentration in CH². It has derivative 4(I−H+JHJᵀ)⁻¹ C. Strict convexity and coercivity of the average b follow by full support and the hemisphere/cap argument, as in Round XXXIV. The symmetric matrix D=H−JHJᵀ anticommutes J, so its eigenspaces pair as ±s_j. Choose orthonormal paired eigenvectors and write t_j for the sum of corresponding diagonal entries of H, with Σ t=1. The two diagonal entries in the pair are (t_j±s_j)/2 (since J interchanges them). Hadamard gives det H≤∏(t_j²−s_j²)/4; the denominator determinant is ∏(1−s_j²). Thus

    Jac ≤ 4 ∏_(j=1,2) sqrt(t_j²−s_j²)/(1−s_j²).

For t≤1/sqrt2 the factor is maximal at s=0 with value t; for t>1/sqrt2 the unique interior maximizer s²=2t²−1 gives 1/[2sqrt(1−t²)]. These follow by differentiating in s². If both t_j≤1/sqrt2 the bound is ≤4t₁t₂≤1. Otherwise it is ≤2sqrt((1−t)/(1+t))<1. Equality needs H=I/4 and the usual covariance equality, yielding an isometry differential. This checks even the anisotropic regime where the measure concentrates near a complex line. Directly importing the **wrong real-hyperbolic entropy N−1** into CH² is inconsistent: at the origin the derivative of the resulting linear barycenter along J is (3/4)I (the Hessian of the average b is I), so it already fails the retraction test.

## 5. Exact convex and measurable extensions

Round XXXIV's min-plus exit extension and nearest-point projection pass each valid ideal calibration to every smooth compact geodesically convex domain in the corresponding rank-one symmetric space. Moreover the exponential minimizers above work for every bounded Borel profile using the same normalized measure, with the same coercivity and Jacobian argument for nonexpanding jointly measurable probes. This fact is important for the critical marked-length envelope in dominance.md: the symmetric model survives even if that envelope is discontinuous in ξ. It emphatically does not grant the abstract C(B) conjecture an extension to all bounded functions.

