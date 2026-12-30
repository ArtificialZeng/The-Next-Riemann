# Round LXXV — Campaign XXIV Phase 1: quantum marginal / energy rigidity

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: NO-GO / EXACT SUBSUMPTION (Gates 4–5).** The candidate is simultaneous, observable-independent marginal rounding at the same tolerance as separate local energy roundings. It is a genuine finite-dimensional quantum statement, not a product-state or scalar proxy, and it does survive the calibrations. However, the order-of-quantifiers upgrade is exactly equivalent to the original objective-wise condition. This is a finite-dimensional convex-duality theorem, not an independent second conjecture. The round does not prove a uniform finite-level convergence rate, solve Quantum PCP, or refute quantum marginal theory. No new SSS+ seat.

## 1. Physical semantics before any candidate judgment

The new file [CampaignXXIVPhaseOne.lean](../../../lean4_challenge/NextRiemannChallenge/CampaignXXIVPhaseOne.lean) imports frozen QuantumPCPSanity and Mathlib's actual real-matrix PSD/spectral theory. It uses the frozen computational basis QState n = Fin n → Fin 2 and sparse support injection of LocalTerm. All matrices in the extension layer are actual real symmetric density matrices, not scalar promises:

- RealDensity ρ means Mathlib Matrix.PosSemidef ρ and tr ρ = 1. Gram decompositions are proved for **every** real PSD matrix using the Mathlib Hermitian spectral theorem (psd_exists_gramDensity); we do not restrict the density universe to an unproved ansatz. Finite Gram columns absorb the square roots of eigenvalues.
- For a support a and environment z, the genuine reduced matrix is
  `partialTrace a ρ u v = Σ_z ρ (join a z u) (join a z v)`.
  The frozen state equivalence enumerates all computational basis vectors once. partialTrace_realDensity proves positivity and exactly preserved unit trace. The partial trace depends only on support, not the operator.
- densityEnergy is exactly tr(h_a ρ_a), partialTrace_extendedMatrix_trace identifies it with tr(extendedMatrix a * ρ) without assumptions on ρ, and partialTrace_pureEnergy identifies this value with the frozen pure-state termEnergy. DensityHamEnergy uses the frozen list mean, including the same empty-list convention. Theorems on valid physical Hamiltonians use nonempty terms where an energy density is required.
- Mixed and pure normalized ground energies coincide: densityHamEnergy_psd_lower, hamiltonian_energy_lower_iff_mixed and frozen_hamiltonian_ground_minimum_attained prove the lower-bound equivalence and attainment. For real symmetric local operators, complexRealDensity ψ is Re(ψ)Re(ψ)^T+Im(ψ)Im(ψ)^T. It is PSD with trace equal to complexNormSq; complexRealDensity_expectation identifies the frozen actual complex quadratic expectation with this density's real energy. This is the real restriction appropriate to the frozen instance class; it does not assert that imaginary entries of arbitrary complex local density matrices are reconstructible.
- The density body is compact and convex. Entry bounds follow from Gram decomposition and 2|xy|≤x²+y², and closedness from the PSD cone and trace. No finite precision or computational tractability of dense matrices is claimed.

## 2. Calibration A — overlap-consistent singlets, strictly positive energy

Use three qubits, and on each of the pairs 12, 23, 13 the actual rational term P=(I+SWAP)/2, the projector onto the symmetric subspace. Each term is a PSD contraction (triTerm_valid, triTerm_projector). The three frozen extendedMatrix operators are not mutually commuting: triangle_frozen_operators_noncommuting provides a direct nonzero commutator. The corresponding entry in the rational representation is independently evaluated in triNoncommuting.

For each pair choose the pure singlet density of (|01⟩−|10⟩)/√2. The local zero-energy property is exact. The left and right single-qubit partial traces are both I/2, so every actual shared one-qubit marginal agrees, and the family is positive and trace one. This is a genuine quantum local-data family, not an arbitrary assignment of energy scores. triOverlapObstruction proves no global real PSD trace-one density extends it. The degeneracy is not merely a failure of pure-state extension.

For every real global amplitude vector ψ, writing ψ_abc for its entry at abc, the exact sum of the three term energies is

    E12 + E23 + E13
      = (3/2)||ψ||²
        + (3/2)(ψ000² + ψ111²)
        + (1/2)[(ψ001+ψ010+ψ100)² + (ψ011+ψ101+ψ110)²].

All nonconstant summands are nonnegative. Therefore the normalized Hamiltonian energy is at least 1/2; a singlet on two qubits tensored with |0⟩ attains 1/2. triInstance_valid and triInstance_no give an actual frozen Valid/No instance with rational threshold; triGlobalDensityBound proves the same lower bound for every mixed state. By the frozen real-complex energy equivalence it holds for complex normalized states as well. This concerns frustration energy density, not the gap above a ground eigenspace.

## 3. Calibration B — product-state restriction is not exact

A separate two-qubit instance uses the rational contraction I−|Φ+⟩⟨Φ+| with Φ+=(|00⟩+|11⟩)/√2. For ψ its energy equals

    ||ψ||² − (ψ00 + ψ11)²/2.

The PSD and contraction inequalities follow from squares. bellLH_valid and bellLH_yes certify an actual encoded instance, with entangled minimum zero. Every normalized real or complex product vector has energy at least 1/2 (bell_real_product_gap, bell_complex_product_gap), and |00⟩ attains the bound. In the complex case the elementary determinant/Cauchy square supplies the bound on |a0 b0+a1 b1|². No restriction to real product vectors conceals an escape.

## 4. The single non-strawman law and exact two-way collapse

Fix finite n,k,m and local supports (ordered injections Fin k ↪ Fin n); repetitions are allowed. The actual global density body is D and the local-coordinate projection G sends ρ to all the entries of its m reduced k-qubit matrices. Let S=G(D)⊆R^I, I=Fin m × QState k × QState k. D is compact convex, G is continuous linear, hence S is compact convex. Given finite-level data x, use the exact norm ||x||∞ = max of absolute entries and real weights w, with dual norm Σ_i|w_i|. In particular w can represent every frozen rational Hamiltonian mean, whose energy is exactly its weighted trace sum.

The selected candidate asks whether the following objective-wise energy guarantee can be upgraded with **one common state** and no extra ε factor:

    For every real local weight family w,
    there exists a normalized global PURE ψ such that
      <w,G(|ψ><ψ|)> ≤ <w,x> + ε Σ_i |w_i|.

    Does there exist ONE global PSD trace-one mixed ρ such that
      max_i |G(ρ)_i − x_i| ≤ ε ?

The statement uses the full observable family, not a single H, and mixed simultaneous witnesses rather than simultaneous pure witnesses. It is strictly about actual entries of real density matrices, not about omitted imaginary parts. CompatibleLevel explicitly states a complete cardinality-level marginal relaxation: for every ordered injective support of cardinality ≤r there is a PSD trace-one matrix, and for every nested embedding the partial trace agrees with the smaller one. The all-zero basis-state family witnesses non-vacuity at all levels. At r≥n the relaxation is exact by the identity support; this is not assumed at smaller r. No finite level or support geometry is used in the proof of the equivalence itself: it is uniform over every family, including those derived from more demanding local quantum consistency relaxations.

The verdict is the exact equivalence pureObjectiveWiseRounding_iff. The proof compiles objective-wise pure minimization into the mixed case without loss (and conversely a Gram ensemble always has a normalized pure vector with no higher value). For the convex argument, let B=[−ε,ε]^I. S+B is compact and convex. If x lies outside it, geometric Hahn–Banach separates x strictly from it with a real linear functional w. Every finite-dimensional linear functional on coordinate vectors is precisely the indicated coefficient sum. The adversarial sign vector b_i=−ε sign(w_i) is in B and achieves <w,b>=−εΣ|w_i|. Thus strict separation contradicts the hypothesis for this w. Conversely a single approximating mixed density satisfies every weighted inequality by direct absolute-value triangle bounds. coordinateFunctional_norm gives the exact dual norm including zero weights and the empty coordinate index set. There is no relaxation of "one state" or tolerance.

The theorem uniform_level_rounding_iff carries this equivalence across the entire collection of compatible data, even with changing n, level, and ε; exact_marginal_energy_characterization gives the zero-tolerance lower-energy support characterization, using bounds over normalized pure states. localObservable_trace verifies every objective is an actual matrix-trace sum; hamiltonianWeights_energy and hamiltonianWeights_pure identify the frozen mean exactly. This implication does not prove any small hierarchy level works; it states that proving a same-tolerance uniform energy rounding theorem for *all* such observables would already prove the same joint representability error. Two conditions with different quantifiers here are not two independent open problems.

Scope: this is exact sup-entry/dual-l1 rounding, not an asserted dimension-free trace-norm/operator-norm comparison. The real test coefficients are arbitrary mathematical weights, including but not restricted to frozen finite-bit input terms. The proof is existence-level: no TM2 algorithm finding the witness, no evaluation or approximation complexity bound, no polynomial-size global certificate, and no promise of efficient separation. Thus it neither supplies nor negates the frozen native deterministic gap-amplification reduction. Requiring a single **pure** state, restricting tests to a **fixed** Hamiltonian, or changing to a nonlinear objective is a different problem; the theorem cannot be extrapolated to those settings.

## 5. Gate consequence and next direction

The [firewall](firewall.md) screens Markov, finite-radius, hierarchy, NLTS, qLTC, high-temperature, and spectral-gap comparators before selecting the quantifier-swap candidate. The [six-gate adjudication](six-gate-audit.md) declines promotion: gates 4–5 fail, not gate 1. The strongest future quantum question would have to involve **computational** or **dynamical** restrictions not present in the convex support characterization, with an independently open second pillar, e.g. a precisely restricted local-channel extension complexity versus low-energy sampling complexity on expanding quantum-code interaction complexes. It must first screen known NLTS/NLSS, quantum Markov completion, XOR/SoS gaps and qLTC constructions. No such new law is nominated here; retire the bare marginal-to-energy quantifier-swap corridor.

Verification: see [verbatim verification log](verification.txt). Frozen Challenge, QuantumPCP, OptimalProofSystem and all 28 inherited Lean modules, Apache license, root README, and historical rounds are unchanged. The new module is a calibration and obstruction module only; no core specification or Master seat changes.
