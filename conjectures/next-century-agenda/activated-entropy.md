# The Activated Entropy Conjecture (AEC)

**Proposed 26 December 2026. A+ / S-track candidate; not admitted to S or SSS.** This is a proposed structural bridge from spectral stability to low-temperature many-body entropy. Related density-of-states hypotheses are explicitly credited to Hastings (2007); the new question is whether quantitative perturbative stability implies such a law. Not a proof of the conjecture.

[Next-century agenda](README.md) · [Red-team scorecard](selection-audit.md) · [Supporting checks](verify.py)

## 1. A precise stability-to-thermodynamics principle

Let Λ be any finite subset of the cubic lattice Z^D, N=|Λ|≥1, with local Hilbert space C^q, q≥2. Fix D,q, finite range R, interaction budget J, decay parameter μ>0, stability radius ε>0 and spectral gap Δ>0, independent of N. A Hermitian H has a decomposition Σ_X h_X over nonempty site subsets, with diam X≤R and sup_i Σ_{X∋i} ||h_X||≤J. Distances refer to the ambient lattice; no translation invariance is assumed.

For finite Hermitian interaction V=Σ_X v_X on Λ write

$$
\|V\|_\mu=\sup_{i\in\Lambda}\sum_{X\ni i}e^{\mu\operatorname{diam}(X)}\|v_X\|.
$$

This norm refers to the specified decomposition. Assume robust uniqueness: for **every** such V with interaction norm ≤ε, H+V has a unique ground state and spectral gap at least Δ. The perturbations need not have the same range as H; their exponential norm is the restriction. This is far stronger than simply assuming H has a gap. It excludes phase competition which a tiny extensive perturbation can resolve in favor of another phase.

> **Activated Entropy Conjecture.** Under these hypotheses there are constants C,c>0 depending only on D,q,R,J,μ,ε,Δ such that for every Λ,H and β≥0,
>
> $$
> \log \operatorname{Tr}\exp[-\beta(H-E_0(H)I)]\le C N e^{-c\beta}.
> $$
>
> Natural logarithms are used here. No assumption of commuting projectors, frustration freeness or circuit-trivial ground state is made.

A genuine thermodynamic universality law would control how many low-energy states can coexist with an open stable phase. The question is not whether an exponential finite-size Hilbert space has a gap; the gap alone is inadequate.

## 2. Exact classical red-team counterexample: ordinary gap cannot work

On a chain of N sites with two Boolean variables (flag f_i, data b_i) per site, diagonal nearest-neighbor energy is

$$
E(f,b)=\sum_{i=1}^{N-1}\mathbf1\{f_i\ne f_{i+1}\}+\mathbf1\{f_1=1\}
+\sum_{i=1}^N\mathbf1\{f_i=0,b_i=1\}.
$$

The energy-zero state is uniquely all zero; all positive energies are integers and the gap is one. But setting every f_i=1 allows all 2^N data strings at energy 1. At β=(log 2)N/2, log Z≥ N(log 2)/2, which no C N exp(−cβ) can bound for fixed positive c and large N.

The perturbation V=−(1/N)Σ_i f_i has interaction norm 1/N and gives every all-one flag state energy zero while preserving the original zero state. All other configurations have nonnegative shifted energy: E≥1 outside the ground state, and Σ_i f_i≤N. Hence the uniform stability hypothesis explicitly rules out this counterexample. Extensive entropy at unit excitation energy is not excluded by any ordinary uniform gap.

A sharper classification holds for **diagonal Hamiltonians and diagonal perturbations alone**. Let x₀ be the unique ground configuration. For a fixed diagonal interaction norm radius ε, H+V has a unique ground state with uniform gap Δ for every diagonal V of that norm iff

$$
E(x)-E(x_0)\ge \Delta+2\varepsilon d_H(x,x_0)\quad(x\ne x_0).
$$

Necessity: along the segment from zero perturbation to any allowed diagonal V, the ground configuration cannot change without a crossing. For each x choose on-site diagonal terms of norm ε favoring x over x₀ by 2ε at every differing site. Sufficiency: only sets intersecting the differing sites contribute to the energy difference, and each term changes by at most twice its operator norm, so |V(x)−V(x₀)|≤2ε d_H(x,x₀). Thus diagonal robust stability entails directly

$$
 Z_H(\beta)\le1+e^{-\beta\Delta}\left[(1+(q-1)e^{-2\beta\varepsilon})^N-1\right].
$$

This is not claimed sufficient for stability against *non-diagonal* perturbations. The stronger quantum hypothesis implies the diagonal one when H is diagonal.

## 3. Unconditional comparison theorem and stable phase transfer

Let ψ be the unique ground vector of robustly stable H, and let K≥0 satisfy Kψ=0 and have a Hermitian interaction decomposition of norm M≤M₀, with M₀>0 independent of N. Then

$$
H-E_0 I\succeq (\varepsilon/M_0)K.
$$

Indeed ψ remains an eigenvector of H−tK with eigenvalue E₀ for 0≤t≤ε/M₀. It is the ground state at t=0. If it ceased to be the ground state, continuity of eigenvalues would give a degeneracy on this path, contradicting robust uniqueness. At t=ε/M₀ it is still the ground state. In fact on ψ^⊥ the same argument gives H−E₀I≥Δ I+(ε/M₀)K, because the perturbed gap remains at least Δ. The trace comparison follows by eigenvalue min-max (not an unjustified claim that the matrix exponential is operator monotone):

$$
\operatorname{Tr} e^{-\beta(H-E_0I)}\le \operatorname{Tr}e^{-\beta(\varepsilon/M_0)K}.
$$

Consequently any reference parent K with an activated bound transfers that bound to H after scaling temperature. This is useful when ground-state structure is known without controlling excited-state dynamics.

In particular if ψ=U|0⟩^{⊗N} for a circuit of bounded local depth L and bounded gate diameter r, take K=Σ_i U (I−|0_i⟩⟨0_i|)U†. Each summand is a positive projection supported within distance Lr of its original site. The terms commute, Kψ=0, and its spectrum is that of independent on-site defects. Its interaction norm is at most M₀=(2Lr+1)^D exp(2μLr) (for integer lattice parameters, or rounding the radius upward). Therefore

$$
\log Z_H(\beta)\le N\log[1+(q-1)e^{-\beta\varepsilon/M_0}]
\le N(q-1)e^{-\beta\varepsilon/M_0}.
$$

The same method transfers any activated reference parent through a ground-state transformation for which the conjugated parent terms have a uniformly bounded prescribed exponential interaction norm. It does **not** assert that arbitrary quasiadiabatic continuations preserve this exponential norm or that all stable phases have a finite-depth parent. Those are substantial separate problems. Product Hamiltonians also attain the scale of the activated bound.

## 4. Consequences if the proposed law holds

Let Ω(E)=rank 1_{[0,E]}(H−E₀I). For any β≥0,

$$
\log\Omega(E)\le\beta E+\log Z_H(\beta).
$$

Under AEC, for 0<E≤cCN choose β=c^{-1}log(cCN/E). This gives

$$
\log\Omega(E)\le (E/c)[1+\log(cCN/E)].
$$

At E=0 uniqueness is exact. For fixed E=O(1), the low-energy dimension is at most polynomial in N. At small extensive relative excitation energy the order N x log(1/x) is the natural dilute-defect scale. Independent defects attain this order, and [Gharibian et al., Sep 2026, Cor. 3.9](https://arxiv.org/html/2609.34532v1) derive a general entropy-governed lower bound for k-local qubit systems using depolarization, at their stated energy normalization. Matching order for comparable extensive normalizations must not be confused with matching leading constants or all Hamiltonians.

The Gibbs state's trace norm distance from the unique ground-state projector is 2(1−1/Z)≤2 log Z. Thus inverse temperature β≥c^{-1}log(2CN/δ) yields global trace norm error ≤δ: logarithmic, not linear in volume. This has value for thermal state approximation, but it neither constructs an efficient Gibbs sampler nor establishes a general polynomial-time ground-state algorithm.

For β>0, convexity of L(β)=log Z(β) gives nonnegative excess mean energy U(β)=−L'(β)≤2(L(β/2)−L(β))/β. Gibbs entropy S=L+βU is therefore ≤3CN e^{-cβ/2}. This proves activated entropy and energy density conditional on AEC, uniformly in volume.

For a spatial cut A:B, the Gibbs variational principle gives I_β(A:B)≤2β||H_{∂A}||: compare the Gibbs state to the product of its two marginals, whose energies differ only at crossing interactions. This is the established thermal area-law estimate of [Wolf–Verstraete–Hastings–Cirac](https://arxiv.org/abs/0704.3906). Taking δ=N^{-2} in the global trace-norm approximation and applying entropy continuity to both marginals and the full state implies I_gs(A:B)=I_β(A:B)+O(1) at fixed q. For the pure unique ground state I_gs=2 S_gs(A); finite-range bounded interactions give

$$
 S_{gs}(A)=O(|\partial_R A|\log N)+O(1),
$$

where the boundary counts sites within distance R of crossing interactions. This is a log-corrected entanglement area law in arbitrary fixed spatial dimensions within the robust class. It is **not** the strict area-law conjecture and does not imply it without additional work.

These reductions link spectral phase stability, statistical mechanics, quantitative state counting, and quantum information. They are elementary once the missing activated entropy bound is given; the difficulty lies in proving that bound without an assumed commuting parent or low-depth ground-state representation.

## 5. Priority and strongest attack

- [Hastings, Entropy and Entanglement in Quantum Ground States (2007), §II](https://arxiv.org/abs/cond-mat/0701055) already uses a hypothesis about the low-energy density of states to obtain ground-state representation conclusions. Do not market a density hypothesis as new. The proposed extra arrow here is from a uniform perturbation-stability hypothesis directly to an activated thermodynamic bound.
- [Lavasani et al., On stability of k-local quantum phases of matter](https://arxiv.org/abs/2405.19412) connects stability and the third law in quantum LDPC contexts, including degenerate cases and different interaction geometries. We explicitly require uniqueness and a fixed-dimensional lattice.
- [Gharibian et al., Near-Optimal Bounds on the Density of Low-Energy States (2026)](https://arxiv.org/abs/2609.34532) supplies lower not universal upper counting bounds and related algorithms. [Wolf et al.](https://arxiv.org/abs/0704.3906) supplies the thermal mutual-information bound. Neither is asserted as our discovery.
- [Cubitt, Pérez-García, Wolf, Undecidability of the spectral gap](https://arxiv.org/abs/1502.04573) warns against universal algorithmic claims outside the promised robust class. No decidability or efficient verification of the stability promise is asserted.

**Red team:** seek a local Hamiltonian with a unique stable ground state but many excited states at O(1) energy whose local reduced states hide their multiplicity from all permitted local perturbations. Quantum data-hiding/code sectors are a serious obstacle; a classical flag variable is readily detected as above. The comparison theorem cannot simply use the local support projectors of a generic entangled ground state: local reduced states may have full rank, so those projectors vanish or fail to provide a useful positive excitation witness.

For an actual counterexample, the robust uniqueness and gap must be demonstrated for a fixed interaction radius ε>0 independently of lattice volume; claiming mere robustness against a finite tested set of perturbations is not enough. Conversely a promising proof should construct an effective comparison Hamiltonian or a different rigorous spectral-counting mechanism not relying on circuit-triviality. Multiple phases with ground degeneracy require a separate formulation; this conjecture does not assume the existing results on those systems.

**Screening:** an A+ candidate on the S track, due to a clean physical-mathematical bridge and conditional reductions. Existing closely related density assumptions, the restriction to robust unique gaps, and the absence of a third independently established field-level consequence keep it below S admission. The asymptotic effective tensor law is the higher-priority original candidate.
