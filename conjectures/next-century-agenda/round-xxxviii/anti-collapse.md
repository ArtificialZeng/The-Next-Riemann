# Spectral/analytic stability does not determine the color expansion

## Scope

PPCC controls a connected source norm uniformly in cutoff, rank, physical separation and source order. The following are actual compact-group or matrix model calculations. They do not assert a counterexample to the specified four-dimensional, positive real Wilson weak-coupling trajectory. Their role is to separate what a bound of PPCC's form logically guarantees in its natural model category from stronger claims of unique genus expansion, joint-limit commutation or a fourth independent historical pillar.

## 1. Genuine SU(N) one-plaquette model: intrinsic center rounding

Fix θ/(2π) irrational and take the smooth strictly positive central plaquette density

    dμ_N(U) ∝ exp{N² β_N Re[e^(−iθ) Tr(U)/N]} dHaar_SU(N)(U).

This is an actual gauge-invariant single-plaquette measure: on four boundary links use the corresponding central weight of the plaquette product, and integrate three links by Haar invariance (equivalently gauge fix a spanning tree). The fixed phase θ makes this a generalized complex-coefficient **real action**, not PPCC's positive real Wilson action. β_N will be chosen deep in the low-temperature regime. No claim of reflection positivity for the ordinary Wilson temporal transfer at this phase is made.

### Exact maximizing holonomy

Let ζ_N=e^(2π i k_N/N) be the unique N-th root of unity nearest to e^(iθ) in angular distance, and write δ_N=2π k_N−Nθ in (−π,π). Irrationality ensures uniqueness. The maximum of F_N(U)=Re[e^(−iθ)Tr(U)/N] on SU(N) is cos(δ_N/N), uniquely attained at ζ_N I.

To prove this, write eigenangles as θ+α_i modulo 2π with α_i∈[−π,π]. The determinant constraint implies |Σ α_i|≥|δ_N|=:Δ<π, and thus Σ |α_i|≥Δ. Lower the magnitudes to nonnegative b_i≤|α_i| with Σ b_i=Δ; cos is decreasing on [0,π], so this can only increase the cosine sum. If every b_i≤π/2, Jensen gives Σ cos b_i≤N cos(Δ/N). Otherwise exactly one exceeds π/2; write it as Δ−t, then t∈[0,Δ−π/2]. Jensen on the remaining N−1 terms bounds the sum by

    F(t)=cos(Δ−t)+(N−1)cos(t/(N−1)).

Its derivative is sin(Δ−t)−sin(t/(N−1))≥0 because sin(Δ−t)=sin(π−Δ+t) and both arguments belong to [0,π/2] in increasing order. At the endpoint t=Δ−π/2 Jensen applies to all coordinates. Thus the equal-angle solution is maximal. The equality cases, strict monotonicity, and Δ<π give all α_i equal to δ_N/N: their signs agree, their sum is the unique nearest determinant correction, and the matrix is central. This proves the maximum without a large-rank approximation.

### Low-temperature family and exact spectral stability

For each N choose β_N sufficiently large that

    μ_N(||U−ζ_N I||op>N^(−4)) ≤ exp(−N³).         (1)

Existence is elementary compact Laplace concentration. Explicitly, the maximum deficit γ_N of F_N away from the operator-norm ball is strictly positive by uniqueness. An open Haar-positive neighborhood of the maximizing point has F_N at least F_max−γ_N/2; if its Haar mass is h_N>0, the bad-event probability is bounded by h_N^(−1) exp(−N² β_N γ_N/2). Choosing β_N≥2(N³+log(1/h_N))/(N²γ_N) suffices. No unproved estimate on the Haar volume or perturbation theory is used. The parameter family is not PPCC's matched UV band.

Equip this gauge holonomy with the stationary reversible Markov transition T_t=e^(−λt)I+(1−e^(−λt))Π_N, Π_N projection to constants in L²(μ_N), λ>0 fixed. This refresh transfer is gauge equivariant (μ_N is central), positive, and its Hamiltonian is exactly λ(I−Π_N), with gap λ independent of N. It is a genuine positive Euclidean-time process for the specified model, not the four-dimensional Wilson transfer. Reflection positivity follows directly by conditioning the stationary reversible Markov trajectory on the time-zero holonomy. This construction makes the spectral assertion explicit rather than confusing a gauge sampler with the actual Yang–Mills Hamiltonian.

### All one-holonomy powers and mixed times obey a PPCC-type full hierarchy

For all integers k let X_k(U) be either real or imaginary part of Tr(U^k)/N, x_k the corresponding value of ζ_N^k, and w_k=1+|k|. These are actual Wilson power-word marks and count winding. Define Y_k=N²(X_k−x_k)/w_k. On the good event (1), telescoping powers of unitary matrices gives |X_k−x_k|≤|k| N^(−4) (negative k follows by adjoint), so |Y_k|≤N^(−2). Otherwise |Y_k|≤2N². Thus

    E exp(|Y_k|) ≤ exp(N^(−2))+exp(2N²−N³) ≤ M

for an absolute M (e.g. 3), uniformly in N≥2 and k. In particular E|Y_k|^h≤M h! for every h≥1.

For ordered time-labelled marks, write q_j=e^(−λ(t_(j+1)−t_j)), treated as independent formal parameters in [0,1]. A joint moment of h selected marks is multiaffine in the selected consecutive transition products Q, each Q being a product of the intervening q_j's. Expanding each refresh transition as QI+(1−Q)Π gives a signed polynomial with coefficient ℓ¹ norm at most 3^(h−1) M h!. To check this bound, each chosen branch corresponds to a legitimate corner process which either preserves the previous holonomy or refreshes independently. All marginals remain μ_N; Hölder and the exponential-moment bound give absolute joint moment ≤M h!. The sum of coefficient ℓ¹ contributions from the Q and 1−Q factors is at most 3^(h−1). This argument uses neither Gaussianity nor independence of times.

In the joint cumulant sum, multiplying the moment coefficient bounds and summing over partitions yields coefficient norm at most m! C^m for an absolute C. Explicitly, for j ordered blocks of positive sizes h₁,…,h_j, the number of assignments of labels is m!/(Π h_i!), which cancels the Π h_i! in the moment bounds. There are binom(m−1,j−1) ordered size compositions; the cumulant coefficient (j−1)! is at most j!. Thus one can use C=3+M (or any larger absolute constant), by summing the binomial estimate. When any q_j=0, the entire process separates across that gap and the connected cumulant vanishes. The polynomial is therefore divisible by the product of all q_j, exactly as in the earlier refresh calculation. Removing that monomial factor does not increase coefficient ℓ¹ norm. For m≥2 deterministic shifts x_k do not affect joint cumulants. Consequently

    |N^(2m−2) κ(X_{k₁}(t₁),…,X_{k_m}(t_m))|
      ≤ N^(−2) m! C^m Π_i w_{k_i} exp(−λ span(t)),

valid for all orders, ranks, winding and repeated time-labels. This is a full all-order planar-normalized connected-current hierarchy on the actual one-plaquette power-word algebra, with a uniform analytic source neighborhood and strictly positive transfer gap. The weight w_k is dominated by the exponential complexity weight used by PPCC. The center concentration is an unusual but fully legal positive model; its leading trace state is scalar, not an interacting continuum master field.

### Failure of a color expansion, despite unique leading limit

For the elementary linear combination X_θ=Re[e^(−iθ) Tr U/N], (1) gives

    E X_θ = cos(δ_N/N)+O(N^(−4)+e^(−N³)).

Hence E X_θ→1, while

    N²(1−E X_θ)=δ_N²/2+o(1).

The signed nearest-residue sequence δ_N is dense in (−π,π), by irrational circle rotation. The last sequence has different subsequential limits (e.g. 0 and π²/2). Thus even the first would-be genus coefficient fails to converge: there is no rank-independent expansion through order N^(−2), although the leading state is unique, all connected currents are uniformly analytic, and the transfer gap is exactly constant. The obstruction comes from the intrinsic SU(N) center arithmetic rather than an oscillatory coupling chosen by hand. The parameter β_N does vary to ensure concentration, and we do not infer failure at fixed moderate action, much less at the PPCC UV trajectory. Since X_θ is a fixed linear combination of the real and imaginary trace marks, an expansion for both elementary marks would imply one for X_θ, contrary to this result.

## 2. A nontrivial matrix oscillator model: stability of spectral gap and source analyticity versus expansion and commutation

Take N² independent proper complex Ornstein–Uhlenbeck variables z_p(t) with stationary covariance

    E z_p(t) overline{z_p(s)} = τ_N exp(−λ|t−s|),

and write these as entries of a normalized complex Gaussian N×N matrix G_N(t)=z(t)/√N. The non-Gaussian quadratic gauge-invariant matrix mark W_N=(1/N)Tr(G_N*G_N)=N^(−2)Σ |z_p|² has a nontrivial matrix distribution (the underlying matrix is not a scalar center). It is unbounded, as explicitly allowed in this separate calibration, not part of PPCC's bounded Wilson class. The OU transfer has the same gap λ under every positive variance τ_N: rescaling z by sqrt τ_N conjugates its reversible semigroup to unit-variance OU, whose nonconstant spectrum starts at λ (Hermite modes). It may also be read as the ground-state-transformed harmonic oscillator transfer.

For bounded τ_N above and below, the exact one-time planar pressure is

    Φ_N(z)=−log(1−τ_N z),

and the mixed-time connected cumulant formula from the Gaussian determinant cycles of Round XXXVII scales by τ_N^m. Hence a uniform all-order PPCC-type hierarchy holds, with bounds (m−1)! τ_max^m exp(−λ tree cost), and the analytic source disk is uniform. All these assertions hold simultaneously on the full finite list of quadratic observations with bounded species marks, using the same determinant formula.

First choose τ_N=1+(-1)^N/N². The leading pressure is the unique analytic limit −log(1−z), with nonzero higher connected responses. But for every fixed small nonzero z,

    N²[Φ_N(z)+log(1−z)] = (-1)^N z/(1−z) + O_z(N^(−2)).

There is no second-order coefficient independent of N, despite the same gap and all-order analytic normalizations. This model isolates the absence of a rank-asymptotic premise in a bound: a perturbation smaller than every leading constraint can destroy a claimed topological expansion. Unlike §1, its rank oscillation is deliberately parameter-induced, and it says nothing about a fixed-action matrix ensemble's existing expansion theorems.

Second let τ_{a,N}=1+aN/(1+aN), with a→0 as the cutoff proxy. The exact same uniform gap, source disk and joint cumulant bounds hold since 1≤τ≤2. The iterated limits of E W=τ, and indeed of the full analytic pressure, differ:

    lim_{a→0} lim_{N→∞} τ_{a,N}=2,
    lim_{N→∞} lim_{a→0} τ_{a,N}=1.

Thus mere uniform estimates do not select a unique correlated UV/color limit and cannot justify commutation of those limits. This is a model-category nonimplication, not a claim that actual Yang–Mills has this parameter dependence.

## 3. What positive analytic compactness actually follows from PPCC

For any fixed finite recipe list with uniform weights w_i, the PPCC bound gives a uniform bound on the holomorphic source pressures on every smaller weighted ℓ¹ ball: their linear coefficients are bounded by the elementary marks, and the higher terms by a convergent geometric series. Montel's theorem supplies locally uniform subsequential limits on that ball (diagonal over exhausting smaller radii). Cauchy's integral formula then gives convergence of every fixed mixed Taylor coefficient along the same subsequence. For countable finite word recipes on the nested dyadic lattice, a diagonal subsequence yields a consistent limiting family of analytic source germs, preserving exact word identities and the connected bounds. This is stronger than leading factorization alone; positivity of the corresponding limiting trace state follows by the usual moment-limit argument when the recipes have compatible product limits, as in the reduction manuscript.

This compactness is neither uniqueness nor a color-genus expansion. A genuine fourth independent pillar would need a mechanism selecting the same germ across all correlated trajectories, or deriving convergent/asymptotic coefficients with controlled rank dependence, or proving something beyond the direct consequences already counted. The models in §§1–2 show such a pillar cannot be claimed solely from the connected-current norm plus spectral gap. No additional SSS-level consequence is asserted here.

## 4. Primary-source firewall: what the actual literature already proves

- Hao Shen, Rongchan Zhu and Xiangchan Zhu, [A stochastic analysis approach to lattice Yang–Mills at strong coupling](https://arxiv.org/abs/2204.12737), treats t'Hooft-scaled Wilson measures in dimension d>1. The stated SU(N) strong-coupling range is |β|<1/(16(d−1)). It proves infinite-volume Langevin ergodicity, log-Sobolev/Poincaré estimates, large-N factorization and exponential correlation decay for appropriate observables. These are substantial prior accomplishments; the Langevin generator is not by definition the physical Wilson transfer generator. The result concerns a fixed strong-coupling range, not β tending logarithmically to infinity in a matched four-dimensional continuum limit. A physical interpretation of its clustering must keep this regime distinction.
- Thibaut Lemoine, [The heat-kernel master field on Z^d at strong coupling, v2](https://arxiv.org/html/2606.28945v2), Theorem 1.1, proves an actual all-order asymptotic 1/N expansion for each fixed finite loop family at sufficiently large fixed heat-kernel time T, uniform over containing finite volumes; the coefficients approach their infinite-volume limits exponentially in distance from the support to the boundary. It gives a unique joint volume/large-N leading limit and factorization. Theorem 1.2 supplies an area-law bound at strong coupling. This is *stronger* than bare connected-current boundedness regarding existence of expansion coefficients in its regime. It is not the same action, coupling trajectory, or physical-distance analytic source norm as PPCC; no claim that the PPCC bounds themselves contain its asymptotic expansion is justified. The theorem is an asymptotic expansion at each fixed order, not an assertion of convergence of the infinite 1/N series.
- Lemoine, [Universal dualities for Wilson loops in lattice Yang–Mills, v2](https://arxiv.org/html/2604.16252v2), Theorems 1.1, 1.2 and 1.5, already gives the exact finite-N state-sum splitting into plaquette-action Fourier weights and universal topological coefficients, decorated-surface and local representation-theoretic formulations, and a coefficientwise master loop equation for U(N), with the basic state sum applicable to arbitrary smooth central compact-group weights. Its Fourier weights are not automatically positive for an arbitrary smooth central action, as the author explicitly notes in §1.2. Thus a formal loop/surface coefficient bridge or a spin-foam rewriting is not new and neither provides automatically the transfer gap, uniform source analyticity, or continuum/color commutation. Any use of this machinery on the Wilson UV band requires new summability estimates.
- Arshid Shabir, Bobby Eka Gunara and Mir Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory, v1](https://arxiv.org/html/2612.30552v1), Theorem 1.1, gives a conditional continuum gap transfer on one tuned family, assuming exact blocking, a common dense-core physical-time spectral estimate, local reconstruction and identification, and physical Hamiltonian form/vacuum recovery. Theorem 4.4 handles transfer back from a matching scale if discarded sectors are controlled; the reconstruction hypotheses are indispensable. The work leaves the actual uniform Wilson estimates and identification hypotheses open. It is the close comparator for PPCC's spectral implication, not evidence that the proposed uniform connected-current estimate has been proved. Both require an honest matched UV trajectory and control of the full vacuum complement. PPCC supplies no independent nontrivial continuum existence or all compact simple groups theorem.

These sources constrain the novelty claim sharply: the proposed joint weak-coupling physical/color norm is a quantitative open synthesis, while exact dualities, strong-coupling expansion and conditional spectral passage have established antecedents. The fourth-pillar screen therefore remains negative. The genuine new contribution of this manuscript is the center-rounding gauge-measure obstruction and the explicit model-level nonimplications; neither is a substitute for resolving PPCC on its stated four-dimensional trajectory.

## 5. Genuine Haar-plaquette replacement for both Round XXXVII anti-collapse models

These are exact gauge-invariant one-plaquette measures (a central law of the plaquette product is implemented on four independent boundary links by the central density, with three links removed by gauge fixing). Their time processes are specified separately, NOT 4D Wilson temporal transfers.

**Haar joint-refresh obstruction.** Let U_t be stationary with Haar SU(N) marginal and reversible transition p I+(1-p)Pi, p=exp(-lambda t). Thus it has the same physical-time positive refresh gap lambda as the earlier model. At every single time its full Wilson word algebra, including every power, has exact Haar expectations: any equal-time Schwinger–Dyson/loop identity of that measure is unchanged. For W=Re Tr U/N and N>=5, center symmetry eliminates unequal fundamental/dual charge of total degree<=4. Character orthogonality and F tensor F=Sym² F+Lambda² F then give EW=0, EW²=1/(2N²), EW⁴=3/(4N⁴). With A=W_0,B=W_t, v=EW²,

    E A² B²=p E W⁴+(1-p)v²,
    E AB=p v,
    kappa(A,A,B,B)=2p(1-p)v²,
    N^6 kappa(A,A,B,B)=p(1-p)N²/2.

This diverges at every fixed t>0. Equal-time master-loop information, even the entire actual Haar law rather than a pinned mean, and a uniform gap cannot entail the mixed planar cumulants. The new point is a genuine SU(N) gauge mark (no spin encoding) realizing the obstruction.

**Rare central phase, exact SU(N) source pinching.** Let nu_N be any smooth central probability density supported in ||U-I||op<=N^-2 (a smooth invariant bump normalized by its nonzero integral). Define mu_N=(1-e^-N)Haar+e^-N nu_N. This is a smooth strictly positive central one-plaquette law. Each fixed-order normalized connected cumulant of W differs from Haar by O_m(N^(2m-2)e^-N), since moments are bounded and cumulants are finite polynomials. For N>m the Haar moments Re Tr U through order m match the centered real normal of variance 1/2: unbalanced charge vanishes by center symmetry and E |Tr U|^(2k)=k! when k<=N by Schur–Weyl character orthogonality. Consequently every fixed order m>=3 has planar-normalized cumulant tending to zero, while K_2→1/2.

Nevertheless there are actual source zeros at

    z_N = 1/N + (1/4+i pi+o(1))/N².

Proof: at z=(N+w)/N² the Haar contribution is E exp((1+w/N) Re Tr U). For all k, E|Tr U|^(2k)<=k! since the modulus law agrees with U(N) by central phase splitting of Haar and the Schur–Weyl expression is a partial sum of squared dimensions of symmetric-group irreps, at most k!. This also bounds each odd absolute moment by Cauchy–Schwarz. The exponential series is normally summable for bounded complex argument, since sqrt(k!)/(k!) tends to zero factorially (using a larger moment bound if needed). Thus using the fixed-degree Gaussian moments and dominated convergence, the Haar contribution converges locally uniformly in w to exp(1/4). On the support of nu_N, |W-1|<=N^-2. Its source contribution including the mixture weight equals

    exp(w) E_nu exp((N+w)(W-1)) -> exp(w)

locally uniformly in w. The full source hence tends to exp(1/4)+exp(w), which has a simple zero at w=1/4+i pi. Hurwitz gives an actual nearby zero for all sufficiently large N. This is a smooth positive compact-gauge integral with fixed-order planar scaling yet no uniform complex source disk. Its density is not the standard Wilson one-plaquette action and no claim is made that the same rare phase occurs on the specified 4D UV trajectory. It identifies exactly the missing all-order control in a real nonabelian integral.
