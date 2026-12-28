# Cylindrical three-window Jacobi selection and finite-domain transport

## 1. Weighted product spectrum

Let E⊕F=R^{n+1}, dim E=k+1, dim F=q=n−k, 1≤k≤n. Shrinker Σ=S^k(√(2k))×R^q, x=(s,z), S=1/2, weighted probability product of uniform sphere and variance-2 Gaussian on F. This differs from unnormalized Gaussian area by constant; Hilbert traces unchanged. Signed operator J=−Δ_S−Δ_F+(z/2)·∂_z−1. Sphere harmonics degree l and Hermite total degree m have eigenvalues
$$
\lambda_{lm}=l(l+k-1)/(2k)+m/2-1 .
$$
Sphere formula from homogeneous harmonic polynomials; drift Laplacian symmetric, triangular on polynomials with leading m/2, thus orthogonal Hermite basis. Completeness by harmonic polynomial decomposition and density; Gaussian polynomial density follows if orthogonal to all, finite measure has entire Fourier–Laplace transform with all derivatives zero, hence vanishes. Cutoffs in Gaussian tails put eigenfunctions in Friedrichs domain. Complete spectrum discrete with finite multiplicities below fixed threshold, separated levels by ≥1/(2k). For q=0 ignore m>0. Established classical spectrum/weighted theory e.g. [Bernstein–Wang 1511.00387](https://arxiv.org/pdf/1511.00387), [Guang–Zhu 1603.09435](https://arxiv.org/abs/1603.09435), not itself new.

Let P_λ eigenprojector. For a ambient vector M_a multiplies by f_a(x)=⟨a,x⟩. Unbounded multiplication here only on finite eigenspaces with polynomial images, hence traces defined. Define real symmetric PSD transition tensor
$$
T_\lambda(a,b)=\operatorname{Tr}(P_{-1/2}M_a P_\lambda M_b P_{-1/2}).
$$
Hilbert–Schmidt pairing of marked transitions.

## 2. Exact three-window law

Put v=2k/(k+1), a_E=pr_E a, a_F=pr_F a. Then
$$
T_{-1}(a,b)=v\langle a_E,b_E\rangle+2\langle a_F,b_F\rangle,
$$
$$
T_0(a,b)=qv\langle a_E,b_E\rangle+2(n+2)\langle a_F,b_F\rangle,
\qquad T_{1/k}(a,b)=\frac{2k^2}{k+1}\langle a_E,b_E\rangle ,
$$
and zero on every other spectral level. Thus positive-transition tensor reconstructs E by range, F by kernel, k by rank minus one. For individual quadrupole,
$$
\|P_{>0}(f_af_b)\|^2=\frac{4k^2}{(k+1)(k+3)}
\left(|a_E|^2|b_E|^2+\frac{k-1}{k+1}\langle a_E,b_E\rangle^2\right).
$$
Entire positive projection lies at λ=1/k, including when other degrees coincide spectrally.

Proof. First eigenspace at −1/2 exactly coordinates (l,m)=(1,0),(0,1). Products: sphere×sphere constant and degree2 tracefree harmonic λ=1/k; axis×axis constant and degree2 Hermite λ=0; sphere×axis λ=0. Positive projection of f_af_b=(a_E·s)(b_E·s)−v⟨a_E,b_E⟩. Sphere dimension p=k+1, radius √(2k): E[s_i s_j]=vδij, fourth moment 4k²/[p(p+2)] times sum of three pairings. By sign symmetries, π/4 rotation gives fourth diagonal=3 off-diagonal; sum of (Σs_i²)² gives coefficient. Variance subtraction yields quadrupole. Evaluate T(a,a) with normalized basis s_i/√v,z_j/√2 then polarize. Constant projection gives v|a_E|²+2|a_F|². Positive projection sum on sphere basis gives (4k²/[p(p+2)v])(p+(p−2)/p)|a_E|²=2k²/(k+1)|a_E|². Zero projection: sphere mark×axis basis qv|a_E|²; axis mark×sphere basis 2p|a_F|²; axis×axis gives 2(q+1)|a_F|² using centered E[((a_F·z)z_j−2a_j)²]/2=2(|a_F|²+a_j²). These add 2(n+2)|a_F|². If q=0 axis absent. QED.

Consistency Σ T=v(n+1)pr_E+2(n+3)pr_F, also integrating f_af_b against Σ_i u_i². Rotating E leaves scalar spectrum unchanged but rotates tensor covariantly: scalar spectrum cannot recover axis in ambient coordinates. It is a genuine marked directional statement, not a literal independence theorem. Plane k=0 has different potential and excluded.

## 3. Quantitative Dirichlet exhaustion

For q>0 Ω_R=S^k(√(2k))×B_R^q, Dirichlet in axial ball, same weighted density restricted. P_{I,R}=1_I(J_R) extended by zero to full Hilbert space; fixed interval I centered at one of λ=−1,−1/2,0,1/k with halfwidth1/(8k). For q=0 full compact sphere.

**Theorem.** For fixed n,k/windows and large R ranks agree and
$$
\|P_{I,R}-P_\lambda\|_{HS}\le C R^h e^{-R^2/8}.
$$
Local two-window tensor formed with P_{-1/2,R},P_{I,R} differs from exact one by ≤C′R^{h′}e^{-R²/8}|a||b|. Thus directional axis recovery from finite probes with explicit Gaussian exponential rate at fixed dimension/windows, not arbitrary perturbed flows.

Proof. Smooth radial cutoff χ_R=1 on |z|≤R−1/R, zero near R, derivatives O(R),O(R²). Fixed finite polynomial eigenmodes and gradients polynomially bounded, so removed norm and [J,χ_R]u norm ≤ε_R=C R^h e^{-R²/8} using ∫_{r≥R−1/R}r^d e^{-r²/4}dr≤C_d(1+R)^{max(d−1,0)} e^{-R²/4} (integration by parts). Commutator −(Δ_fχ)u−2∇χ·∇u. Uniform on fixed finite span. Dirichlet min–max lower bound λ_j(J_R)≥λ_j(J). Cut off first j modes: Gram matrix near identity so dimension j, J_Rχu=χJu+[J,χ]u implies Rayleigh ≤λ_j(J)+O(ε_R). Thus finitely many low eigenvalues converge and prescribed windows contain exactly global ranks for large R (higher indices excluded by lower bound). For eigenmode at λ, residual of χ_Ru O(ε_R); complement of I distance≥1/(8k) by definition, spectral theorem ||(1−P_{I,R})χ_Ru||≤8kO(ε_R). Add removed tail. Equal finite ranks give ||P−Q||²_HS=2Σ_i||(1−Q)u_i||², hence claimed estimate and trace-norm version since rank≤2r.

Truncate linear multipliers by 1_{Ω_R}, norm O((1+R)|a|), agree on local domain. Telescope projectors using trace-norm bound, error O((1+R)²ε_R|a||b|). Difference of global trace with truncated and full marks: write HS pairing of P_λM_aP_{−1/2}, remove cutoff; polynomial Gaussian tails O(ε_R|a|), bounded finite marked-image norms. This proves tensor estimate. For λ=1/k exact matrix c pr_E, c=2k²/(k+1). If matrix norm difference ε<c/4, exactly k+1 eigenvalues ≥c/2 by min–max, others below; their subspace differs in perpendicular component by ≤2ε/c, using inverse of local matrix on spectral subspace and projection onto F (pr_F times exact matrix zero). QED.

Related [Li–Zhao 2607.04297](https://arxiv.org/abs/2607.04297) equivalent scaling cylinder rigidity with pinching, [Stolarski–Su 2606.21541](https://arxiv.org/abs/2606.21541) conical Lagrangian desingularization equivariant spectral convergence, not general singular flows. Our proof is explicit regular product calibration. No claim of independent priority, Chern rigidity or unrestricted multiplicity result.
