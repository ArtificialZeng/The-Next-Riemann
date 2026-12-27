# Finite-resolution charge-polynomial anomaly visibility: two positive proofs and an abstract obstruction

**Original derivation and screening note, 27 December 2026.** Not an SSS* flagship admission. The positive theorem is a resolution-dependent observable statement; the stronger fixed-degree conjecture remains open in genuinely local lattice models. The first proof is a direct polynomial corollary of localized Lieb–Schultz–Mattis (LSM) methods; the second is an abstract moment-energy theorem, not a claim that LSM itself is new.

## 1. Setup, object and conjectural target

Use periodic 1D lattices of lengths L on the filling-compatible subsequence, with finite local dimension, identical integer-valued bounded local charges q_i (norm <=Q; at most m distinct eigenvalues), and uniformly finite-range translation-invariant Hamiltonian H_L, a sum of translates of a fixed finite number of uniformly bounded local interaction types with support interval size <=R (equivalently a uniform per-site bound on local interaction strength). The constants are independent of L. If initially given O(L) bounded terms with a globally translation-invariant sum, translation averaging gives the same uniform per-site bound; estimates on term counts below can then be read as estimates on the sum of their norms. Assume U(1) symmetry [H_L,Σq_i]=0. Average each local term over U(1) to achieve local charge conservation without altering H_L, support or norm. Let Ω_L be a normalized ground vector of H_L and eigenvector of translation and total charge, with fixed noninteger rational filling ν so Σq_i Ω_L=νL Ω_L.

Write E_L=H_L−E_{0,L}>=0. Let C_{L,k} be the span of (p(q_1,...,q_L)−⟨p⟩)Ω_L for complex polynomials of total degree <=k, **allowing repetitions and powers**. Let Π_{L,ε} be the spectral projection onto [0,ε] intersected with Ω_L^⊥ (other ground vectors are included). The relevant positive quantity is

$$V_{L,k}(\epsilon)=\sup_{v\in C_{L,k},\|v\|=1}\|\Pi_{L,\epsilon}v\|^2,$$

with value zero for a zero subspace. It is monotone in k and in ε; not a signed defect observable.

The tempting **Fixed-Polynomial Anomaly Visibility** (FPAV) conjecture asks whether some finite k independent of L *and ε* has

$$\lim_{\epsilon\downarrow0}\liminf_{L\to\infty} V_{L,k}(\epsilon)>0.$$

This is stronger than LSM existence of orthogonal low-energy vectors, and is not proved. We obtained the following weaker but unconditional positive theorem on both branches of the anomaly.

**Theorem 1 (resolution-dependent).** For every ε>0 there is k(ε)<∞ independent of L with V_{L,k(ε)}(ε)>=1/2 for all sufficiently large filling-compatible L. One may use k=O_{ν,J,R,Q,m}(1/ε) by the localized proof below. A decoupled neutral spectator in a product ground state cannot make this conclusion vacuous: the polynomial leaves that spectator in its ground state. This is not a claim of a full-system mass gap.

## 2. Direct localized twist proof

Let ℓ be fixed large relative to R while L is much larger than ℓ, and set Q_ℓ=Σ_{j=1}^ℓ q_j, A=Q_ℓ/ℓ−ν, U=exp(i(2π/ℓ)Σ_{j=1}^ℓ j q_j). Translation shifts q_j→q_{j+1}; the 2π phase on the last charge is identity. Thus

$$TUT^{-1}=U\exp(-2\pi i Q_\ell/\ell).$$

In the translation-eigenvector ground state ⟨A⟩=0 and

$$d_\nu |\langle U\rangle|\le2\pi\sqrt{\langle A^2\rangle},\qquad d_\nu=|1-e^{-2\pi i\nu}|>0,$$

by subtracting the phase e^(−2πiν) and using |e^(it)−1|<=|t| followed by Cauchy–Schwarz.

If ⟨A²⟩>=d_ν²/(16π²), the centered degree-one vector AΩ has squared norm bounded below. Its energy numerator is (1/2)⟨[A,[H,A]]⟩. Only O(R) terms crossing the two block boundaries contribute; those fully contained commute with total support charge and those outside commute trivially. Each commutator gives a factor bounded by C/ℓ, so the energy numerator is O(ℓ^(-2)). Normalizing gives a degree-one soft state.

Otherwise |⟨U⟩|<=1/2. For every local h, rewrite U-conjugation by the angles at its support, choosing representatives mod 2π so their differences are O(R/ℓ). They are 0 outside the block and compatible modulo 2π near its ends because charges are integers. Subtract a common angle times the total local charge, which commutes with h. The resulting local generator K_h has norm O(R²Q/ℓ). By integrating the second derivative of s→e^(isK_h) h e^(−isK_h),

$$\|U^*hU+UhU^*-2h\|\le 4\|h\|\|K_h\|^2.$$

Only O(ℓ+R) terms contribute. Hence the sum of the nonnegative excitation energies of UΩ and U*Ω is O(1/ℓ); one sign has energy O(1/ℓ). Center this vector by subtracting its expectation times Ω, which leaves its energy numerator unchanged and yields norm²>=3/4. On each site, by interpolation in the finite m-point charge spectrum, e^(±2πijq_j/ℓ) is exactly a polynomial of degree <=m−1 in q_j. Their product has degree <=(m−1)ℓ, so the centered state is in C_{L,(m−1)ℓ}. Choose ℓ sufficiently large, O(1/ε) for small ε, to make the normalized Rayleigh quotient <=ε/2 in either branch. Spectral Markov inequality gives at least half the norm² at energies <=ε on Ω^⊥. This proves the theorem, with no hypothesis on tails.

## 3. Independent abstract global moment-energy theorem

This section proves resolution-dependent visibility without using localized twists, useful when a global twist and power-energy estimate are available but a localized twist is not.

Define centered polarization X_L=(2π/L)Σ_{j=1}^L j(q_j−ν). Its expectation is zero. The ordinary global twist U_L=e^(iX_L) has zero overlap with Ω because T U_L T^{-1}=e^(−2πiν)U_L in the fixed charge sector. Integer charge makes the jump at the seam invisible to the exponential. The same second-difference argument gives a paired twist energy O(1/L); hence at least one of U_L^±Ω has energy tending to zero.

For centered powers the double commutator identity and locality give

$$\mathcal E_L((X_L^j-\langle X_L^j\rangle)\Omega_L)
\le C j^2\,\mathbb E_L (|X_L|+B)^{2j-2},\tag{2}$$

where E_L of a vector denotes its energy quadratic form, the expectation is the scalar law of X_L in Ω, and C,B independent of j,L.

Here is an explicit derivation of (2). For each local term h, decompose X=X_out+K_h where both commute and X_out commutes with h. Subtract a constant angle times local total charge in defining K_h, which has norm B_h=O(1/L) away from the seam and O(1) on O(R) seam terms. On each joint charge block of fixed X_out=x, the double commutator [X^j,[h,X^j]] has entries bounded in absolute value by |h_ab| times

$$\left|(x+k_a)^j-(x+k_b)^j\right|^2
\le 4j^2 B_h^2(|x|+B_h)^{2j-2}.$$

The local matrix dimension is bounded independently of L, so its operator norm has the same upper bound times a fixed dimension and ||h||. Since |x|+B_h<=|X|+2B_h in the joint commuting representation, the expectation obeys (2) after summing Σ_h B_h²=O(1). Centering constants do not affect energy.

**Abstract theorem.** For any sequence of Hilbert-space models with normalized Ω in the zero-energy kernel, a real self-adjoint X of mean zero with all moments finite, e^(±iX)Ω orthogonal to Ω, a choice of sign with excitation energy tending to zero, and (2) uniformly, for every ε>0 some finite degree k makes the low-energy weight of centered powers of X at least 1/2 for all sufficiently late models. No locality beyond the stated hypotheses or exponential moment is required.

**Proof.** If the assertion failed for an ε, choose a sequence with every polynomial degree up to n failing the weight bound in the nth model. Let M_j=E|X|^{2j}. If some fixed M_j is unbounded, take a subsequence where the first such moment tends to infinity. Lower moments are bounded, hence the numerator in (2) is bounded while the variance of X^j tends to infinity (for j>=2, EX^j is bounded by the lower even moment of order 2j−2, and j=1 is centered). Its normalized Rayleigh tends to zero, contradiction.

Otherwise all fixed moments are bounded along the sequence. Tightness and subsequence compactness give a limit law μ, with every moment converging (higher moment bounds give uniform integrability). Pass to a further subsequence with the same soft twist sign. If μ satisfies Carleman's condition Σ_j M_j^(−1/(2j))=∞ (with trivial bounded-support case included), the classical Carleman density theorem gives density of polynomials in L²(μ). Approximate the twist e^(±ix) by a fixed-degree polynomial to arbitrarily small L² error. The error converges along the original laws since its integrand is continuous with polynomial growth. Center and normalize the polynomial state; it is arbitrarily close in Hilbert norm to the orthogonal unit twist state. The latter has projection weight tending to one by spectral Markov. The polynomial vector therefore has weight >1/2, contradiction.

If Carleman's condition fails, set R_j=M_j^(1/(2j)), r_j=(M_j/M_{j−1})^(1/2). Log-convexity gives r_j>=R_j, with R_j nondecreasing. Summability of 1/R_j gives j/R_j→0 (bound the half-tail from floor(j/2) to j) and j/r_j→0. For T_j=√(j R_j), T_j/j→∞ and T_j/R_j→0. On |X|>=T_j,

$$(|X|+B)^{2j-2}\le e^{2jB/T_j}|X|^{2j-2};$$

on |X|<T_j the same power is <=(T_j+B)^{2j−2}. Thus

$$\frac{j^2\mathbb E_\mu(|X|+B)^{2j-2}}{M_j}\to0$$

by j²/r_j²→0 for the first part and (j/T_j)²((T_j+B)/R_j)^{2j}→0 for the second. Also Var_μ(X^j)/M_j→1: since R_j→∞, for each fixed R the bounded part of |EX^j|/√M_j is at most (R/R_j)^j→0; the tail is at most √μ(|X|>R). Let R→∞. Choose one arbitrarily large **fixed** j so the normalized energy upper bound in (2) for μ is <ε/2. The moments and the numerator bound converge along the sequence, so that centered power supplies weight >1/2 in the late original models, contradiction. This proves the abstract theorem.

The theorem explicitly permits the degree to increase as resolution tends to zero. In the extra regime of a uniform exponential moment for the original sequence, a single degree k suffices for all ε: approximate the weighted function w(x)e^(±ix), w=e^(−a|x|/2), uniformly by w times a polynomial, if E exp(a|X|)<=C. Density follows by Hahn–Banach: any annihilating finite measure m yields w m with all moments zero and an analytic Fourier transform on |Im z|<a/2, hence identically zero. The resulting polynomial approximation error in L² is uniformly small. The soft global twist then gives the same fixed-degree positive lower weight for any fixed ε. In the first divergent moment regime a single power also has energy tending to zero. None of this covers all local Hamiltonian sequences at fixed degree.

## 4. Two exact models and a degree-one obstruction

**Free half-filled periodic fermion chain.** For periodic nearest-neighbor hopping −tΣ(c_i†c_{i+1}+h.c.), take L=4s+2 to avoid zero-energy Fermi boundary degeneracy; half filling fills the negative dispersion −2t cos k. The Fourier density at momentum 2π/L moves precisely the last occupied momentum across the Fermi boundary to an unoccupied one when acting on the filled sea. This is one orthogonal particle-hole vector with excitation <=4πt/L. The density is degree one in q_i=n_i; normalized low-energy weight is one at any fixed ε for late L.

**Majumdar–Ghosh dimer Hamiltonian.** Take the periodic even spin chain with antiferromagnetic nearest and half-strength next-nearest interactions, U(1) charge q_i=S_i^z+1/2. The familiar two translated singlet coverings A,B span the ground space and the chain has a nonzero gap above it (classical result on the dimerized model, not proved here; see [Affleck–Kennedy–Lieb–Tasaki, 1988](https://doi.org/10.1007/BF01218021) and [Nachtergaele 1996, Example 1](https://arxiv.org/abs/cond-mat/9410110)). Choose translation-even Ω_+∝A+B and the orthogonal odd Ω_-∝A−B. Any centered degree-one spin density creates spin-one vectors from the spin-zero Ω_+, so has no overlap with the singlet doublet; uniform gap excludes low-energy degree-one weight. But on a bond singlet in A and between different dimers in B, the diagonal expectations of q_i q_{i+1} differ by −1/4, since S_i^z S_{i+1}^z has mean −1/4 vs 0. Taking the standard real phases of coverings, the cross terms cancel in the Ω_- matrix element, giving magnitude 1/(8√(1−⟨A,B⟩²)), bounded below by 1/8. Centering against Ω_+ leaves it intact; normalized weight is bounded below because q_i q_{i+1} is a projection with norm one. Thus degree two suffices, degree one cannot be universal.

## 5. An exact obstruction to upgrading the abstract theorem to fixed degree

There is an abstract, not local-lattice, counterexample satisfying even zero-energy global twists and (2). Choose nonzero g∈C_c∞((-1/4,1/4)); its Fourier transform is entire and has at most countably many real zeros. Let c avoid all differences of real zeros. Then the smooth Schwartz probability density proportional to |ĝ(x)|²+|ĝ(x−c)|² is strictly positive, and its characteristic function has support in [-1/2,1/2] by Fourier autocorrelation. Thus ∫x^j e^(±ix)ρ(x)dx=0 for all j, and the three functions 1,e^(ix),e^(−ix) are orthonormal.

On L²(ρ dx) let X be multiplication by x (center it if necessary; multiplying the twist by a constant unit phase changes nothing), Ω=1, W=span{1,e^(ix),e^(−ix)}, P the orthogonal projection onto W. Use the nonnegative closed quadratic form

$$\mathcal E(f)=\int\big|((I-P)f)'\big|^2\rho\,dx$$

on the domain of the closed weighted weak derivative of (I−P)f. The derivative is closed because ρ is smooth strictly positive, so on compact intervals weighted L² convergence implies local distributional convergence. The domain is dense (smooth compactly supported functions lie in it since W consists of smooth bounded functions with derivative in weighted L²); the form is closed by boundedness of P and closedness of the derivative. Its self-adjoint operator is nonnegative and kernel exactly W: a weak derivative zero makes (I−P)f constant and orthogonality to 1 forces zero. Both twists are orthogonal to Ω and of energy zero. Centered powers lie in W⊥ and have exact energy j² M_{j−1} in centered X. All moments finite, fulfilling the abstract hypotheses.

Every fixed finite-degree centered polynomial subspace lies orthogonal to W. The spectral projections [0,ε] converge strongly to the kernel projection as ε↓0, uniformly on the unit sphere of each finite-dimensional polynomial subspace (finite basis and Cauchy–Schwarz). Hence the fixed-degree visibility quantity tends to zero for every k, even though at every fixed resolution some larger degree sees soft spectral weight by Section 3.

This **does not** refute the lattice FPAV conjecture, but proves the abstract moment-energy route alone cannot settle it. A true fixed-degree theorem requires additional locality or translation structure. For example finite virtual-charge matrix-product states after fixed-period blocking can have uniformly bounded centered partial charges by their virtual charge selection rule, giving compact polarization support and the fixed-degree approximation mechanism; general critical states need not have this property.

## 6. Literature, limits, and grade

[Tasaki, localized variations on the LSM theorem](https://arxiv.org/abs/1708.05186) contains the local-twist mechanism; Section 2 is its bounded-polynomial-resolution consequence, not a new version of the basic gap obstruction. [Hastings's lecture notes](https://www.thphys.uni-heidelberg.de/~salmhofer/leshouches2010/leshouches2010_hastings.pdf) cover LSM and locality. The 2026 [LSM from gauge constraints](https://arxiv.org/abs/2605.13606) and [transport-sensitive twist results](https://zenodo.org/records/23488816) are adjacent newer programmes; we do not invoke their unverified claims. The [Majumdar–Ghosh dimer family](https://arxiv.org/abs/cond-mat/0205072) is classical; the established spectral gap for the dimerized chain is the input for the degree-one obstruction.

The genuinely different mathematical result developed here is the abstract global moment-energy visibility principle, together with its explicit smooth moment-indeterminate-type countermodel to a stronger conclusion. It gives a clean split in a previously misleading moment-tail argument: divergent moments yield soft powers, Carleman moments permit approximation, and failure of Carleman permits arbitrarily high fixed-degree soft states, with no uniform fixed k as ε→0. Neither the theorem nor the abstract example is a Yang–Mills or continuum mass-gap result. FPAV would refine LSM but does not yet prove a major independent problem; kept as a supporting research seed, not a flagship.
