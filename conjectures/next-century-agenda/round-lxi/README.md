# Round LXI — Hamiltonian Quantum PCP: sparse finite-bit companion

**Outcome A — faithful deterministic classical Hamiltonian gap-amplification specification, kernel verified.** The unproved S4 companion specifies QMA-complete real-rational two-local qubit inputs, fixed output locality and fixed rational normalized threshold gap, and native Mathlib uniform polynomial-time deterministic TM2 reductions on canonical sparse finite bit strings. It neither claims to solve Quantum PCP nor asserts equivalence to quantum-reduction, verification, bounded-degree, or games variants. The primary-source screen found no directly overtaking solution to this exact scope, not a universal priority guarantee. The 185-line core and all 52 earlier sanity theorems remain byte-identical.

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

## The one open proposition

[QuantumPCP.lean](../../../lean4_challenge/NextRiemannChallenge/QuantumPCP.lean) has **116 physical lines**, including comments/imports/blank lines. It defines, not asserts, `HamiltonianQuantumPCP : Prop`: there are fixed output locality k and rational thresholds a₀<b₀ such that for every fixed source exponent c there is a single classical deterministic machine mapping every valid promised 2-local instance of normalized gap at least (n+1)^(-c) to a valid constant-gap k-local instance, preserving both YES and NO. The native Mathlib machine computes the map on its explicit encoded inputs within a polynomial in the actual bit length.

The [primary-source and semantic firewall](firewall.md) documents the Biamonte–Love real two-local completeness source, norm/precision normalization, unary padding, rational encoding, actual tensor embedding, and classical-versus-quantum reduction boundary. These external bridges are not imported assumptions.

## Mandatory adversarial certificates

[QuantumPCPSanity.lean](../../../lean4_challenge/NextRiemannChallenge/QuantumPCPSanity.lean) proves the following against the actual specification:

- For any rational 0<t<1, rational one-qubit projectors P and Q_t are Hermitian idempotent PSD contractions with zero common kernel. Their actual **encoded local-term** mean energy on e₂ is exactly 2t²/(1+t²)². All normalized states have nonzero mean energy, yet there exist arbitrarily small positive-energy instances. Hence counting nonzero violations cannot certify constant relative energy.
- Exact support/complement coordinate bijections and norm fiber sum, and actual extended-matrix quadratic identity, establish the full tensor lift. Local positivity/contraction gives global normalized energy in [0,‖ψ‖₂²]. For arbitrary complex states the true conjugate quadratic expectation has imaginary part zero, and its real part splits into real and imaginary component energies. Both normalized YES/NO equivalences are proved.
- Explicit valid one-qubit zero and identity local Hamiltonians with thresholds 0 and 1/2 have a YES witness and a universal NO certificate respectively. General YES/NO disjointness is proved for strictly separated thresholds.
- Canonical nested binary framing, finite coordinate enumeration, reduced rationals, full ordered support and local tables give a kernel-proved injective encoder and exact upper/lower input-length bounds. The real native polynomial-time identity computation supplies a TM2 inhabitant, not a hypothetical hardness oracle.

## Verification

Lean v4.37.1 / Mathlib v4.37.1, Linux x86_64. The core has 185 lines and the separate companion 116, below both hard caps. All 52 original and **89 companion sanity theorems** are covered by the native axiom checker. Full build: **6743 jobs, 0 warnings, 0 errors**; 141/141 theorem dependencies lie in the specified whitelist; 11/11 SHA-256 entries PASS. See [actual replay output](verification.txt). No locked Round I–LX file was changed. All open propositions remain open definitions, and no global novelty or external theorem certification is claimed.
