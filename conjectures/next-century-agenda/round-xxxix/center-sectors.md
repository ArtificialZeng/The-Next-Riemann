# The exact center-sector and thermodynamic boundary of PPCC

## Theorem 1 (all finite physical center sectors, no quotient loophole)

Fix N>=2 and a finite spatial cubic torus with M sites in each direction and spacing a. Let Q=SU(N)^E be its spatial link manifold, K=SU(N)^V its local gauge group, and H=L²(Q)^K the physical Hilbert space (using Haar before multiplication by the vacuum wave function). The temporal Wilson transfer T acts on H and, after normalization by its simple largest eigenvalue, is a positive self-adjoint contraction. We use the explicit positive kernel and trace-density proof from Round XXXVII. Its uniqueness assertion is at each finite lattice, not a thermodynamic uniqueness theorem.

For each coordinate direction j choose a dual cut orthogonal to that direction and multiply all positively oriented spatial links crossing it by ζ_j in the center Z_N (and inverse links by ζ_j^-1). Plaquette products do not change: each contractible plaquette has oriented crossing sum zero. The transformation commutes with the local gauge action. The transfer kernel is invariant under simultaneous transformation of both arguments: in temporal gauge the temporal plaquette factors ReTr(U_e V_e*) are unchanged and so are spatial plaquette factors. Thus C=(Z_N)^3 acts unitarily on H commuting with T. The unique normalized strictly positive vacuum ψ_0 is invariant, since its transform is another strictly positive normalized top eigenvector. The finite-group Fourier projections

    P_k=N^-3 sum_(ζ in C) conjugate χ_k(ζ) R_ζ,  k in (Z/N)^3,

are orthogonal projections with sum I, and diagonalize the symmetry. Here R_ζ is pullback of a center transformation, with character convention chosen accordingly.

For an ordered closed spatial word γ with signed winding w(γ) in Z³, its normalized complex trace is multiplied by χ_w(ζ). Thus every polynomial trace monomial has total winding given by the sum of its marked words, using the negative winding for conjugate factors. Real and imaginary components can be assembled to give the complex marks. By the finite-lattice Stone–Weierstrass argument, polynomial trace functions times ψ_0 are dense in H; applying each bounded projection P_k gives a dense class in H_k. On any polynomial this projection keeps exactly the monomials with the specified total winding modulo N. **No center-charged physical sector is discarded in the gap reduction.**

The spatial staple flow of slice-smearing.md is center equivariant as well. Each spatial staple is another path with the same signed crossings as its target edge up to a contractible plaquette, and hence transforms by the same central factor. The ODE commutes with the center action. Being an equivariant bijection with continuous inverse at finite lattice, its pullback of the trace algebra has the same projected density. This applies to any time-slice homeomorphism with both gauge and center equivariance, regardless of spatial nonlocality. It is not a bound on weights of its inverse.

Consequently, if core PPCC (or the time-slice mark version with the required all-word cumulant inequality) holds, the uniform physical exponential decay of correlations for each centered trace polynomial times ψ_0 implies that the norm of the normalized transfer on the orthogonal vacuum complement is at most exp(-mu a). Positivity is crucial: for a centered v from the dense polynomial class, its spectral measure is positive and any nonzero mass above exp(-mu a) contradicts <v,T^kv>=O_v(exp(-mu ak)). Density extends the resulting spectral support bound to all centered vectors. This covers every H_k with k≠0 and also the centered neutral H_0. At no point did we need rank-dependent uniform approximation of arbitrary vectors by polynomials; the density argument is at fixed lattice, followed by the same numerical spectral bound for all lattices.

External fundamental charges or matter fields change the Gauss constraint and the Hilbert space; they are not described by these H_k. Center flux energy thresholds at least mu, if the conjecture holds, do not imply linear growth in flux-tube length or the Wilson area law.

## Theorem 2 (exact selection and an order-parameter falsification test)

The expectation of a product of complex words in the finite vacuum is zero unless total center character is trivial, by averaging over C. For cumulants the same condition is necessary: each nonzero moment in a partition expansion has zero block charge, so if total charge is nonzero every partition term vanishes. This holds at all times and for center-equivariant slice marks.

In particular for a fundamental winding loop W of nonzero winding modulo N, E W=0, and

    E|W|²=Var(Re W)+Var(Im W).

Core PPCC for two identical elementary marks would force each variance <=2 C² exp(2c q)/N². Thus along any stipulated trajectory of bounded physical winding complexity q, N² E|W|² stays bounded. Conversely if at fixed physical periodic lengths in the admissible band, with N→infinity and q bounded, a center-order parameter has liminf E|W|²>0 (or simply N² E|W|²→infinity), PPCC fails already at second order. This test remains valid in the symmetric finite-rank mixture of center-related broken phases; vanishing E W alone is not evidence for unbroken planar variance. It specifies a genuine detection criterion, not a theorem that such symmetry breaking occurs at every physical size. The lower bound Ma>=L0(B) is intended to exclude small compactification transitions; existence of a uniform sufficient L0 for the actual Wilson UV family is still unproved.

The Round XXXVIII low-color-rank zero test also distinguishes nearest central phase changes: for a word of fixed winding w, multiplying the holonomy by exp(2pi i k.w/N) changes W by at most 2pi |k.w|/N for integer k. A nearest-center shift with bounded k and w therefore has vanishing amplitude, whereas O(N) center displacement can have macroscopic amplitude. The exact finite-volume symmetry supplies equal probabilities across an orbit, not an exp(-cN) rare-event estimate. The two-level rare-phase zeros of Round XXXVIII are an independent diagnostic and cannot be inferred merely from the existence of center sectors. Actual nonperturbative probabilities, winding amplitudes and thermodynamic phase behavior are unknown under the stated 4D band.

## Theorem 3 (precise vacuum/volume/continuum matching)

Let a_i→0, N_i possibly tend to infinity, and physical spatial sides M_i a_i satisfy the lower bound (possibly tending to infinity). If all cutoff centered transfer operators satisfy the common norm estimate ||T_i^k||<=exp(-mu k a_i) on their centered spaces, every matched Hilbert-space limit with convergent centered matrix elements and norms for a dense set has

    |<v,e^-tH w>| <= e^-mu t ||v|| ||w||.

Proof: approximate real t by k_i a_i→t and pass the finite-lattice inequality to the matching limit; continuity of the limiting semigroup and density extend it to all centered v,w. The spectral theorem then implies H>=mu on the centered space. The zero-energy vacuum is kept separate. This does not require the nonzero center sectors to survive as distinct sectors of the limiting local algebra. In an infinite-volume limit winding loops may escape every fixed physical localization region, their matched vectors may disappear, and changing the gauge-charge representation requires a different construction. Conversely any nonzero sector actually matched by such norm convergence is subject to the same threshold. No new existence, uniqueness, asymptotic particle or confinement assertion is smuggled into this passage.

The four-dimensional beta band is the Round XXXVII explicit two-loop scaling of the bare coupling within fixed B; it neither proves physical matching nor a thermodynamic uniqueness theorem. The 2D finite torus catastrophe in Round XXXVIII and the genuine 2D GWW tilted-source pinching theorem in real-trace.md do not respect these 4D band/vacuum hypotheses. Neither justifies withdrawal of the restricted PPCC; both forbid unrestricted enlargements.
