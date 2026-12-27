# Exact reductions from the Physical–Planar Connected Current

We use the single bound PPCC in architecture.md. All combinatorial and spectral steps are proved below. The classical transfer-matrix construction, compact-group harmonic analysis and Osterwalder–Schrader Hilbert construction are specified; no claimed 2025–2026 theorem is required. The continuum consequence is expressly conditional also on a genuine continuum construction with the prescribed local approximation, which PPCC does not by itself prove.

## 1. From connected trace bounds to arbitrary local polynomial covariances

For finitely many variables write the moment formula

    E Π_i X_i = Σ_{π partition} Π_{A∈π} κ(X_i:i∈A).

This is inversion on the partition lattice (or extract coefficients in the identity exp(log E exp Σ z_iX_i)=E exp Σ z_iX_i). Let P and Q be finite products of trace marks supported in two time slabs separated by physical distance t≥0. When subtracting E P E Q from E PQ, exactly the partitions with no block meeting both slabs cancel. Every remaining partition has a mixed block, whose every spanning tree must contain an edge across the separation, so L≥t for that block. Bound that block with PPCC and each other block with PPCC or |E W|≤1 for singleton. At fixed loop lists and fixed cutoff all weights and the number of partitions are finite. We obtain

    |Cov(P,Q)|≤C(P,Q,a,N) e^(−μ t).                   (3)

The constants are independent of translation t and spatial volume as long as the recipes and q weights are fixed. Finite sums, imaginary parts and conjugations give the same conclusion for all trace polynomials, with a new finite constant. We do not assume rank-independent norms for arbitrary polynomial observables; they are not elementary normalized trace marks.

## 2. Exact finite lattice physical transfer gap

Work at finite spatial torus and infinite Euclidean time, not the Langevin time of a stochastic sampler. In temporal gauge write spatial link configurations U,V. The one-step transfer kernel before gauge projection is, up to normalization,

    K(U,V)=e^(S_s(U)/2) e^(S_s(V)/2) Π_e e^(Nβ Re Tr(U_e V_e^*)),

where S_s is the spatial plaquette action on one slice. The single-link function exp(Nβ Re Tr g) is positive definite for β≥0: it is the exponential of (Nβ/2) times the sum of the characters of the fundamental representation and its dual; expanding the exponential gives a uniformly convergent sum of positive-definite character functions with nonnegative coefficients (products are tensor-product characters). Thus convolution is positive semidefinite by compact group orthogonality, product kernels are positive semidefinite, and multiplication by the spatial weights preserves positivity. Averaging over time-link gauge transformations gives the ordinary gauge projection, restricting to the gauge-invariant physical subspace. Equivalently restrict the kernel to invariant states; simultaneous gauge symmetry makes that subspace invariant. K is continuous and pointwise strictly positive on a compact configuration space. The integral operator is compact positivity improving and its leading eigenvalue is simple with a continuous strictly positive eigenfunction ψ₀. One may see simplicity by taking an eigenfunction at the maximal positive eigenvalue, replacing by absolute value, and using strict positivity to rule out nonconstant phase or a sign-changing eigenfunction; the top eigenspace is one-dimensional since two distinct real positive eigenfunctions would admit a sign-changing linear combination. Uniqueness implies ψ₀ is gauge invariant. Normalize to T=K/λ₀ on the invariant space; T is a positive self-adjoint contraction and Tψ₀=ψ₀. The stationary law for slices is ψ₀² dHaar (normalized ψ₀). This is the finite lattice physical transfer construction underlying the infinite-time state in the axiom.

**Density of the trace test algebra, with no discarded states.** Gauge-fix on a spanning tree of the spatial lattice graph. Remaining edges give a finite tuple of SU(N) matrices up to simultaneous conjugation. Traces of all words in these matrices and their adjoints separate unitary-conjugacy orbits: if two tuples A,B share every word trace, then the map sending any noncommutative *-polynomial in A to that in B is well-defined and isometric for the trace inner product, because tr(P^*P) is a linear combination of traces of words. It gives a trace-preserving *-isomorphism between the generated finite-dimensional C*-algebras, carrying generators to generators. Decompose each representation into matrix simple blocks; the normalized trace weights determine the multiplicities of their natural vector representations. Hence the isomorphism is implemented by a unitary on C^N (adjust its scalar phase to determinant one). The gauge quotient is compact Hausdorff. The trace polynomial algebra contains constants, is closed under conjugation, and separates points; Stone–Weierstrass gives uniform density. As ψ₀ is strictly positive and continuous, vectors Fψ₀ for this algebra are dense in the full gauge-invariant L² Hilbert space. These traces are observables from genuine loop words, including winding and nonplanar words; no restriction to a handpicked low-energy projection or color sector.

For any centered polynomial F, transfer gives

    <Fψ₀,T^k Fψ₀> = E[overline{F(0)}F(ak)].

For complex F use real and imaginary parts; centering removes the vacuum. Equation (3) bounds the absolute value by C_F e^(−μ a k). Since T is positive, its spectral measure σ_v in v=Fψ₀ is nonnegative on [0,1]. For any r>exp(−μ a), if σ_v([r,1])>0 then the left-hand side is at least r^k σ_v([r,1]), contradiction as k→∞. Thus the spectral support lies in [0,e^(−μ a)] for every centered polynomial vector. Density and closedness of the spectral range extend that assertion to the entire orthogonal complement of ψ₀.

Consequently T restricted to the physical nonvacuum subspace has norm at most e^(−μ a). Its physical Hamiltonian is H=−a⁻¹ log T (zero eigenvalues of T may be interpreted as infinite-energy truncation, or restrict to the closure of its positive spectral range; at β>0 the character coefficients are strictly positive on all irreducibles generated by fundamental/dual, hence convolution is injective). Therefore H has a gap ≥μ in the selected physical units, uniformly in a,N,M and the coupling band. This is not a gap of a different generator, and does not rely on an assumption of equality between Langevin time and Euclidean time.

## 3. Exact persistence to any matched local continuum OS limit

Here is the complete conditional statement specifying the additional existence input. Fix N and a sequence in the band (1) with a→0 and Ma→∞. Suppose a nontrivial continuum Yang–Mills OS Hilbert space (H,Ω,e^(−tH_phys)) is constructed from these lattices by a local field dictionary with a dense linear set of vectors v represented by sequences v_a of physical lattice vectors such that their inner products, vacuum amplitudes, and Euclidean-time matrix elements converge:

    ||v_a||²→||v||², <ψ₀,v_a>→<Ω,v>,
    <v_a,T_a^(floor(t/a))v_a>→<v,e^(−tH_phys)v>   for t>0.

This is the standard required physical matching condition; renormalized unbounded local field insertions are allowed if their corresponding lattice Hilbert vectors satisfy it. There is no assumption of a positive continuum gap here. Form centered vectors v_a−<ψ₀,v_a>ψ₀; their norms converge to the centered norm. The lattice spectral result gives

    0 ≤ <v_a−vac,T_a^(floor(t/a))(v_a−vac)>
      ≤ e^(−μ a floor(t/a)) ||v_a−vac||².

Take the limit. The same inequality with e^(−μ t) holds on the dense centered continuum set and then all Ω⊥ by continuity. The spectral theorem in that space shows the continuum spectral projection of (0≤E<μ) vanishes there; fix t or compare exponentials t→∞ on any subinterval. This proves a positive gap and a unique vacuum vector up to scalar in that reconstruction. It does not assert uniqueness of the continuum limit among different sequences or phase choices.

October 2026 existence claims and subsequent assessments concern the very construction/matching side; PPCC has not supplied it, and we do not use those unverified manuscripts as theorems to obtain this deduction. A proof of PPCC plus a genuine matched existence theorem would close the infrared gap for these SU(N) theories; all compact simple groups and area-law confinement would still need separate work. Merely knowing that a positive cutoff gap in lattice units exists neither gives the uniform bound nor the physical matching above.

## 4. World B: joint cutoff/color planar factorization and tracial limits

For fixed finitely many physical polygonal recipes on nested dyadic lattices, q_i are bounded independently of cutoff. For any subset A with |A|≥2, (PPCC) implies κ_A=O(N^(−2(|A|−1))) uniformly over cutoff, volume and allowed couplings. In the moment formula, all partitions containing a nonsingleton block are O(N⁻²), with constants depending on the finite list but not cutoff. Thus

    E Π_i W_i − Π_i E W_i = O(N⁻²)

in the simultaneous limits, not merely fixed cutoff first. The variance estimate is the m=2 instance; normalized complex traces also concentrate by applying the estimate to real and imaginary marks. Products and mixtures of bounded weighted recipes obey the same conclusion. This is the strong uniform planar factorization problem; comparison at an arbitrary cutoff alone cannot establish it in a joint limit.

For an exact operator-algebraic statement take the countable set of closed axis-parallel dyadic polygonal paths based at the origin in R⁴, modulo immediate retracing and concatenation with compatible endpoints. These give a countable group of based words (assume subdivision of the same straight segment is identified). Every finite tuple is literally realizable as lattice words for all sufficiently fine nested cutoffs and large spatial boxes. Let A be its complex group *-algebra; to every finite linear combination of words one attaches the compatible matrix products at that cutoff. The mean normalized trace is positive on p*p, normalized on 1, tracial and bounded on each unitary word. For any sequence (a,N,M) with a→0, N→∞ and Ma→∞, diagonal compactness extracts a subsequence of all word expectations. Its pointwise linear limit τ is a positive normalized trace (positivity on p*p follows from finite polynomials and eventual literal realizability). It defines a cyclic representation by the standard GNS construction; each group generator acts unitarily because multiplication by it preserves the trace inner product. Completion gives a tracial state on the full group C*-algebra. Chebyshev and the uniform variance estimate show that random normalized word traces along this subsequence converge in probability to τ(w), jointly for every fixed finite list; hence all products converge to products of their values. This is a deterministic subsequential noncommutative master-field assertion for the declared bare words (possibly a degenerate loop state).

The law does not force the subsequential means to be unique. For a meaningful nontrivial continuum master field one additionally requires identifiability/renormalization of loop recipes: bare Wilson loops at fixed size may vanish by perimeter divergence. Bounded renormalized recipes expressible as uniformly weighted linear combinations are covered by the same multilinearity; arbitrary unbounded renormalized fields or source weights diverging with cutoff are not covered. No positivity or simultaneous matrix-coordinate limit is inferred simply by formal power series.

## 5. Mixed sector: connected spatial responses, analytic sources and fluctuation limits

Define Y_i=N(W_i−E W_i). For m≥2, multilinearity and invariance of cumulants under shifts give

    κ_m(Y_{i₁},…,Y_{i_m})
        = N^(2−m) K_m(γ_{i₁},…,γ_{i_m}).

Thus m≥3 cumulants tend to zero uniformly in a and M for fixed recipe lists as N→∞, with a physical tree-decay factor at every order. The covariance matrices are bounded and nonnegative; pass to a subsequence with a limit Σ. The moment–cumulant identity shows every polynomial moment along that subsequence tends to its Gaussian Wick value, because singleton cumulants vanish and all partitions with a block of size≥3 vanish. For completeness, this also gives weak Gaussian convergence: the second moments give tightness, and the uniform bounds on every even moment give uniform integrability of any fixed polynomial along weak subsequences. The limiting measures have all Gaussian moments; each linear combination has the Gaussian moment sequence, whose characteristic function is determined by its entire moment generating series (or Carleman's criterion). Therefore every weak subsequence has centered Gaussian law with covariance Σ, including possibly degenerate Gaussian. Distinct time slabs have covariance ≤2 C² w_iw_j e^(−μ d), and the disappearing higher cumulants obey the same spatial connected-support structure. This is a **joint continuum/color fluctuation prediction**, not a claim of free or Gaussian underlying Yang–Mills fields.

The full weighted zero-free source domain follows in architecture.md from all m and analyticity, not from small m. The two exact countermodels in models-and-barriers.md demonstrate failures of the natural projected hypotheses: a reversible positive-gap matrix-trace readout with exact planar single-time pressure but a nonplanar mixed four-time-slot response, and an independent-time rare-event model with every fixed-order planar scaling yet zeros pinching the N²-scaled source origin. Genuine mixed temporal and analytic information is necessary.

## 6. No false consequences

Area-law confinement of large loops does not follow from clustering of connected vacuum glueball observables. External color-charged sectors or large Wilson rectangles need separate estimates. Nontriviality, full Schwinger existence, UV matching and universal master-field uniqueness are not smuggled into the assertions. The theorem covers the physical SU(N) pure gauge Hilbert space, and cannot be extended to a decoupled spectator not generated by these trace polynomials without another density theorem. A mass gap for finite N in physical time is not a statement about global analytic continuation in rank N. The proposed architecture is a conditional regulator-uniform connected-current bridge linking two open structural demands, not a new proof of either at Phase 1.
