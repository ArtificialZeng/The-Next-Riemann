# Positive current spectral measure and an exact fixed-time Tauberian bridge

This note gives a self-contained deterministic-time mean-square-displacement reduction from a regularized current limit, and then a heat-law reduction from the full spatial resolvent kernel. It does not assume or prove that the metallic limit exists for the 3D nearest-neighbor Anderson model.

## 1. Infinite-volume current objects, without continuum assumptions

Let H be a bounded self-adjoint covariant random operator on ℓ²(Z^d), with uniformly bounded finite-range hoppings and potential, on a stationary probability space. The bounded-potential iid Anderson model is included. Let τ(A)=E⟨δ₀,Aδ₀⟩ on bounded covariant operators, and ||A||₂²=τ(A*A). It is a trace: expand τ(AB) in lattice matrix elements, use absolute summability by Cauchy–Schwarz and stationarity to translate each summand from x to 0, then exchange A,B. Complete in the τ norm after quotienting zero vectors. Left/right multiplication by bounded operators is bounded in this Hilbert space (traciality). The conjugations U_s(A)=e^{isH}Ae^{-isH} form a strongly continuous unitary group, with bounded self-adjoint generator 𝓛(A)=[H,A]. Write X_i for the coordinate multiplication operator and J_i=i[H,X_i]. Finite range makes J_i bounded, and it is covariant. These are the derivatives (up to sign convention) of the hopping under a uniform vector potential; a torus flux θ in uniform gauge has vector potential θ/L.

Take a real smooth compactly supported energy filter g with m=τ(g(H)^2)>0. (One can also take g=1 on the bounded spectrum.) Fourier functional calculus gives bounded [X_i,g(H)]: use ||[X_i,e^{itH}]||≤|t| ||[X_i,H]|| from the differentiated propagator, and ∫ |t ĝ(t)|dt<∞. Define
$$ M_g(t)=\mathbb E\sum_{x\in\mathbb Z^d}|x|^2 |(e^{-itH}g(H))_{x0}|^2
=\sum_i||[X_i,e^{-itH}g(H)]||_2^2. $$
This is unnormalized; divide by m for the probability second moment. Every term is well-defined by the commutator bound.

Define a positive finite real measure μ_g by the spectral measure of the vector v=(J_i g(H))_i in the finite Hilbert direct sum for the diagonal unitary U_s. More explicitly μ_g(B)=∑_i⟨J_i g,1_B(𝓛) J_i g⟩₂. This is the energy-filtered Liouvillian current measure, not the one-energy density of states. Two-energy current matrix elements |⟨u_j,J_i u_k⟩|² in finite volume give a positive discrete version; only their energy differences enter μ_g.

Duhamel gives e^{itH}[X_i,e^{-itH}]=∫₀ᵗ U_s(J_i) ds. Therefore multiplying the commutator expression for M_g by e^{itH} on the left and using [H,g(H)]=0 gives
$$ |\sqrt{M_g(t)}-\sqrt{B_g(t)}|\le C_g,
\quad B_g(t)=\left\|\int_0^t U_s(v)\,ds\right\|_2^2
=\int\frac{4\sin^2(t\omega/2)}{\omega^2}d\mu_g(\omega).
\tag{1} $$
Here C_g²=∑_i||[X_i,g(H)]||₂², and the zero-frequency value is t². If g=1, C_g=0. For the last identity apply the spectral theorem to U_s and integrate exp(isω). Thus the ballistic coefficient is exactly μ_g({0}), by dominated convergence of B_g(t)/t²; the bounded error in square roots leaves it unchanged. If μ_g has a density continuous at zero on a neighborhood of zero, the kernel t⁻¹4sin²(tω/2)/ω² is a positive approximate identity of mass 2π, so M_g(t)/t→2πρ_g(0); away from zero its mass against a finite measure is O(1/t). The next theorem does not require a density assumption.

## 2. Finite Abel limit iff fixed-time linear variance

**Theorem (positive-unitary-current Tauberian equivalence).** For any strongly continuous unitary group U_s on a Hilbert space and any vector v, put B(t)=||∫₀ᵗ U_s v ds||² and
$$ A(\eta)=\eta^2\int_0^\infty e^{-\eta t}B(t)dt
=\int\frac{2\eta}{\eta^2+\omega^2}\,d\mu(\omega),\qquad \eta>0. $$
Then for each finite ℓ≥0,
$$ \lim_{\eta\downarrow0}A(\eta)=\ell
\quad\Longleftrightarrow\quad
\lim_{t\to\infty} B(t)/t=\ell .\tag{2} $$
In particular (2) transfers directly to M_g(t)/t in (1). After dividing by m and 2d in the isotropic case, the finite positive coefficient is the mean-square diffusion constant under that normalization. We do not identify it with every convention of zero-temperature electric conductivity; those include energy weights.

Proof: Tonelli and integration of 2(1−cos(tω))/ω² against exp(−ηt) give the displayed formula for A, including ω=0 by continuity. For x=tω,
$$ 4\sin^2(x/2)/x^2\le\min(1,4/x^2)\le 5/(1+x^2). $$
Consequently B(t)/t≤(5/2)A(1/t) for t>0. A finite Abel limit gives B(t)≤C(1+t) for all t≥0 (small t is bounded by t²||v||²). Now the cocycle property
$$ b(t)-b(s)=U_s b(t-s),\quad b(t)=\int_0^tU_r v\,dr $$
for t≥s implies |√B(t)−√B(s)|≤√B(t−s). Put F_ε(t)=√(ε B(t/ε)). These functions are uniformly bounded on compact t intervals and satisfy
$$ |F_\varepsilon(t)-F_\varepsilon(s)|\le\sqrt{C(\varepsilon+|t-s|)}. $$
For any sequence ε→0 they are equicontinuous after discarding finitely many terms (each remaining finitely many functions is continuous); hence a subsequence converges uniformly on every compact, by Arzelà–Ascoli/diagonal selection. The squares are dominated by C(1+t) for ε≤1. For every fixed a>0 their Laplace transforms satisfy
$$
\int_0^\infty e^{-at}F_\varepsilon(t)^2dt
=\varepsilon^2\int_0^\infty e^{-a\varepsilon u} B(u)du
=A(a\varepsilon)/a^2\longrightarrow\ell/a^2 .
$$
Every continuous subsequential limit square is therefore ℓt by uniqueness of the Laplace transform. For completeness uniqueness here follows by the substitution x=e^{-t}: the difference with ℓt has integrable absolute value against e^{-t}dt, and its integrals against all powers x^n vanish (a=n+1). Polynomial density in C([0,1]) forces the resulting finite signed measure to be zero; continuity gives equality everywhere. Thus F_ε(1)^2→ℓ, giving the forward direction. Conversely B(t)/t→ℓ makes B(t)≤C(1+t); scale the integral by η and apply dominated convergence to η B(u/η), yielding ℓ∫_0∞ue^{-u}du=ℓ. Finally the error in (1) changes B(t) by at most 2C_g√B(t)+C_g², and vice versa; divided by t it vanishes when either asymptotic coefficient is finite. The same argument for the Abel integral shows its limiting value unchanged.

This is a quantitative continuous-time Hilbert cocycle proof, closely related to established spectral Tauberian results for stationary partial sums ([Deligiannidis–Utev, Ann. Probab. 2013](https://arxiv.org/abs/1205.4172), [Deligiannidis et al.](https://arxiv.org/abs/1405.2411)). It is not a new claim of an independent conductivity conjecture. It closes the Abel-to-fixed-time **second moment** conversion without an extra density or monotonicity assumption, provided the positive regularized current limit is known. A finite positive limit remains a serious fixed-disorder target; a lower bound alone is insufficient.

## 3. Full spatial resolvent kernel and deterministic-time heat scaling

For A_t=e^{-itH}g(H), define
$$ \varphi_t(k)=m^{-1}\mathbb E\sum_x e^{ik\cdot x}|(A_t)_{x0}|^2. $$
It is a characteristic function of a probability measure. Let α_k(A)=e^{ik·X} A e^{-ik·X}, an automorphism of the covariant algebra preserving τ. Then φ_t(k)=τ(A_t*α_k(A_t))/m and
$$ ||\alpha_k(A_t)-A_t||_2\le |k|\sqrt{M_g(t)} $$
because |exp(ik·x)−1|≤|k||x|. For t=s+h≥s (h≥0), using A_t=e^{-ihH}A_s and tracial Cauchy–Schwarz,
$$
|\varphi_t(k)-\varphi_s(k)|\le m^{-1/2}|| (e^{-ihH}-\alpha_k(e^{-ihH}))g(H)||_2 .
$$
Indeed, in the trace difference factor e^{ihH}α_k(e^{-ihH})−I, apply Cauchy–Schwarz with second factor α_k(A_s) of norm √m, and remove the unitary left and right factors from the first norm. Expand
$$ (\alpha_k(e^{-ihH})-e^{-ihH})g
=\alpha_k(A_h)-A_h-\alpha_k(e^{-ihH})(\alpha_k(g)-g). $$
Consequently
$$
|\varphi_t(k)-\varphi_s(k)|\le
m^{-1/2}|k|(\sqrt{M_g(h)}+\sqrt{M_g(0)}).\tag{3}
$$

For η>0, energy Plancherel gives
$$
\frac{\eta}{\pi m}\int_\mathbb R \mathbb E\sum_x e^{ik\cdot x}
 |[g(H)(H-E-i\eta)^{-1}]_{x0}|^2dE
=2\eta\int_0^\infty e^{-2\eta t}\varphi_t(k)dt .\tag{4}
$$
Proof: (H−E−iη)⁻¹=i∫₀∞exp(−it(H−E)) exp(−ηt)dt in operator norm, then scalar Plancherel with factor 2π, and exchange absolutely convergent integrals; total mass on each side equals one for k=0. This is the energy-integrated spatial resolvent law, not a claim that a single energy Green function yields fixed times.

**Conditional heat bridge.** Suppose the positive-current Abel limit is bounded near zero (e.g. converges finitely), so (1) and the kernel comparison imply M_g(t)≤C(1+t). Suppose also that (4), at η=aε/2, k=√ε q, has limit
$$ \int\frac{a}{a+q^TDq}\,w(dD)\qquad(a>0,\ q\in\mathbb R^d), $$
for a fixed probability w of positive semidefinite diffusion tensors D. Then for every fixed t≥0,q,
$$ \varphi_{t/\varepsilon}(\sqrt\varepsilon q)\longrightarrow
\int e^{-tq^TDq}\,w(dD). $$
By (3) the scaled functions are asymptotically equicontinuous on time compacts with modulus O(√|t-s|)+o(1), and bounded by one. Extract local uniform subsequences, pass to all Laplace transforms using boundedness, and apply uniqueness as in §2. The only possible limit is the displayed continuous function. Lévy continuity then gives the claimed deterministic-time **annealed** heat mixture with covariance 2tD. No assertion of a quenched limit, convergence of unbounded moments, or microscopic GOE follows from this alone. The proof identifies exactly which additional scale-resolved resolvent information is needed even after a finite positive current limit.

## 4. Spectral-type caveat and clean calibration

For the clean adjacency H on Z^d the Fourier transform diagonalizes H as 2∑ cos k_i. J_i commutes with H and has Fourier multiplier ±2 sin k_i. Thus μ₁=2d δ₀ for the position point source, M₁(t)=2d t² exactly, and A(η)=4d/η. On a periodic finite clean box plane waves have E_n(θ)=2∑cos((2πn_i+θ_i)/L) and individual branch curvatures −2cos((2πn_i+θ_i)/L)/L², even when the eigenvalues coincide. A curvature scale L⁻² is not by itself evidence of diffusion: this model is ballistic. The infinite-volume clean result follows by Plancherel and not by taking long time after finite-volume saturation.

Energy filtering is essential. For any pure-point part ψ_pp of an initial state, its orbit under e^{-itH} is precompact: uniformly approximate it by a finite span of eigenvectors, whose phase torus is compact. Multiplication by f(X/√t) for bounded continuous f converges strongly to f(0)I, uniformly on this compact orbit. Cross terms with the orthogonal complementary orbit vanish after subtracting f(0)I, by Cauchy–Schwarz. Thus the pure-point part contributes ||ψ_pp||² δ₀ to every subsequential diffusive scaling probability law. A whole-spectrum nondegenerate Gaussian is incompatible with a nonzero localized spectral component. A metallic claim must specify an energy filter and justify its spectral window.

## 5. Any positive transport exponent, with a sharp zero-exponent boundary

For the same Hilbert cocycle B(t), take 0<α≤2 and normalize
$$ A_\alpha(\eta)=\frac{\eta^{\alpha+1}}{\Gamma(\alpha+1)}\int_0^\infty e^{-\eta t} B(t)dt. $$
Then A_α(η)→ℓ<∞ iff B(t)/t^α→ℓ. Indeed A_α=η^{α−1}A(η)/Γ(α+1), so the same elementary kernel bound gives B(t)/t^α≤(5/2)Γ(α+1) A_α(1/t). Hence B(t)≤C(1+t^α). Replace F_ε by ε^{α/2}√B(t/ε); the modulus of continuity is √(C(ε^α+|t−s|^α)), and the squares have Laplace limit Γ(α+1)ℓ/a^{α+1}. Uniqueness identifies ℓt^α. The converse follows from dominated convergence and the gamma integral. The O(1) square-root error in (1) is negligible at every such positive exponent. This extends the exact comparison to subdiffusion and superdiffusion in this observable, not automatically to full spatial scaling laws.

At α=0 the assertion fails: one nonzero spectral frequency ω=1 with unit mass gives B(t)=2−2cos t, whose normalized Abel mean converges to 2, but B(t) has no limit. Thus the positive-exponent range is essential to this cocycle proof and conclusion.
