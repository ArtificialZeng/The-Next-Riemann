# Typed shape–normal-Jacobi currents and the smooth multigraph transport theorem

28 December 2026. These objects and deductions exist without solving any tangent-flow or Chern conjecture. This is an unconditional local transport theorem, not a central axiom.

## 1. Geometry, weights, operators, and marks

Let U be a relatively compact smooth domain in a smooth, two-sided immersed n-dimensional hypersurface Σ of a Riemannian manifold M, retaining its parametrization (sheet count, not the underlying image). Allow a compact closed component instead of boundary, using the closed realization below. Use the negative-semidefinite Laplace convention Δ=div ∇. Put S=|A|², Q=S+Ric_M(ν,ν), and a smooth real weight f. The Hilbert space is H=L²(U,e^{-f}dvol_g); the weighted stability expression is

$$
J_f=-\Delta+\langle\nabla f,\nabla\cdot\rangle-Q_f,\qquad
Q_f=Q+\operatorname{Hess}_M f(\nu,\nu).
$$

When a weight is used in this formula, f is an ambient smooth function restricted to Σ; when discussing general Schrödinger probes below, Q_f may be specified independently. For a minimal hypersurface f=0; on a Euclidean self-shrinker f=|x|²/4 and Q_f=S+1/2. Signs use the nonnegative kinetic operator. With boundary use the closed quadratic form on H¹₀(U); without boundary H¹(U). Smooth bounded metrics, weights and potentials on the compact closure give a self-adjoint, bounded-below operator with compact resolvent. This is a local operator, not a global eigenvalue assumption about an arbitrary singular limit. A non-two-sided hypersurface uses the corresponding normal line bundle and covariant derivative; throughout the proofs below the domain is two-sided or a fixed common normal line with identified metrics.

For physical scale r>0 use J^{[r]}=r²J_f (viewed on the rescaled metric r^{-2}g with the same restriction of f). Weight measure scaling can be fixed by a scalar r^{-n}; constant shifts of f merely scale the Hilbert measure by a constant and do not change the operator or trace. For bounded spectral windows I,K, spectral projections P_I=1_I(J^{[r]}) have finite rank. With bounded measurable, complex scalar marks a,b define

$$
\mathcal C_{U,r}^{f}(a,b;I,K)=\operatorname{Tr}(M_aP_I M_bP_K).
$$

This is a basis-free trace. Marks can be scalar curvature contractions, intrinsic support tests or, when geometrically specified, ambient-direction tests. For tensor marks fix a contraction or enlarge the Hilbert space to a bundle; we do not identify different tensor types arbitrarily. Sheet mass is separately attached as the **unnormalized** weighted volume measure and rank-current normalization (ordinary Hilbert trace, no division by dimension or area). For unbounded marked data on a noncompact shrinker use only spectral windows and marks for which the finite-rank products are defined; compact-domain theorem uses bounded marks. Do not conflate Dirichlet eigenwindows with global weighted spectrum, or sharp moving eigenwindows with a continuity theorem at eigenvalue endpoints.

Exact identities:
* C(a,b;I,K)=C(b,a;K,I), by cycling finite-rank factors; C(a,bar a;I,K)=||P_K M_a P_I||_{HS}²≥0.
* C(1,1;I,K)=rank P_{I∩K}.
* For a partition (K_j) of the full spectrum and fixed finite-rank P_I, Σ_j C(a,b;I,K_j)=Tr(P_I M_b M_a P_I). Absolute convergence follows from Hilbert–Schmidt Cauchy–Schwarz applied to the finite-dimensional columns against the orthogonal partition. In particular the nonnegative two-mark masses sum to Tr(P_I M_{|a|²}P_I). This is a conservation identity for the typed current, not a rigidity principle.
* In a disjoint union with sheet-parametrizations, all such currents and volume measures add; they are invariant under diffeomorphism/unitary transport of the data. On one fixed hypersurface the stability operator is determined by intrinsic metric and extrinsic weighted potential. Thus the coupling adds marked correlations, but it is not yet a proof of independent elliptic or parabolic open-pillar implications.

## 2. Quantitative smooth spectral transport (one sheet)

**Theorem 1.** Let a compact smooth reference domain U carry smooth metrics g_j, weights f_j and real potentials V_j, uniformly elliptic with g_j→g in C¹, f_j→f in C¹, V_j→V in C⁰; allow a smooth closed domain. Let r_j→r>0. Define T_j=r_j²(−Δ_{g_j}+∇f_j·∇−V_j). Identify all Hilbert spaces by the positive square root of the density ratio to a fixed limiting volume-weight measure dμ=e^{-f}dvol_g. Then for one fixed sufficiently large c>0,

$$
\|(T_j+c)^{-1}-(T+c)^{-1}\|_{L²(d\mu)\to L²(d\mu)}
\le C\epsilon_j,
$$

where ε_j is the sum of the displayed coefficient differences (and |r_j−r|). If I,K are bounded windows with endpoints outside the limit spectrum, then transported projectors converge in norm at rate O_{I,K}(ε_j) and their ranks agree eventually. For marks a_j,b_j→a,b in sup norm, currents converge with error O_{I,K}(ε_j+||a_j−a||∞+||b_j−b||∞). Constants depend on the fixed domain, marks, coefficient bounds and **endpoint separation**, not on the sheet labels.

Proof. Write w_j=dμ_j/dμ with μ_j=e^{-f_j}dvol_{g_j}; w_j positive uniformly bounded above/below and w_j→1 in C¹. The unitary to common Hilbert space is multiplication by √w_j. Pull the shifted form back to H¹₀(U) (or H¹(U) closed):
q_j(u,v)=r_j²∫(⟨∇(w_j^{-1/2}u),∇(w_j^{-1/2}v)⟩_{g_j}−V_j w_j^{-1}u bar v)dμ_j+c⟨u,v⟩_μ.
The expression is interpreted sesquilinearly. Uniform ellipticity, positive bounded densities and the C¹ bounds give q_j(u,u)≥a||u||_{H¹}² for fixed large enough c: use |∇(w^{-1/2}u)|²≥(1/2)w^{-1}|∇u|²−|∇w^{-1/2}|²|u|² and absorb by c. Coefficients in this form converge at the given O(ε_j) rate, so |q_j(u,v)−q(u,v)|≤C ε_j||u||_{H¹}||v||_{H¹}. Apply Lax–Milgram for RHS F∈L². For u_j=(T_j+c)^{-1}F, u=(T+c)^{-1}F, coercivity gives uniform H¹≤C||F||₂. Subtract q_j(u_j−u,v)=(q−q_j)(u,v) and test difference. Thus ||u_j−u||_{H¹}≤C ε_j||F||₂, as claimed.

Compact embeddings give compact shifted resolvents. Transform bounded energy intervals via λ↦1/(λ+c) to finite portions of the positive resolvent spectra bounded away from zero. Endpoints outside the spectrum give a finite union of contours in resolvent plane isolating these spectral values. Operator-norm convergence and the resolvent identity on those fixed contours prove Riesz projector norm convergence O(ε_j). If two orthogonal projections have norm distance <1 their ranges have equal dimensions (restriction of either projection to the other range is injective). Multiplication by scalar marks commutes with density unitaries. Expanding the difference of the four factors in the trace, each term has uniformly bounded rank (at most the sum of fixed window ranks) and operator norm O(ε_j+mark discrepancies), using uniform bounds on the other factors. Trace norm bounded by rank times norm proves the current estimate. QED.

**Sharp endpoint boundary.** Even T_j=T+δ_j I with δ_j→0 through positive values can remove every eigenvector at a closed right endpoint λ when T has eigenvalue λ. This is realized by varying a constant potential, not just formal matrices. Current convergence for indicators is not uniform over all moving windows. Replace sharp windows by continuous compactly supported spectral tests, or impose an endpoint gap.

## 3. Exact multigraph limit: multiplicity is a factor, not an instability proof

**Theorem 2.** Suppose a sequence of actually given smooth embedded hypersurfaces has, over a fixed relatively compact regular domain U in a smooth limiting hypersurface, m disjoint normal graphs, with graph functions tending to zero in C², induced metrics in C¹ and relevant weights in C¹ (include sufficient ambient smoothness/regularity for potentials to converge). Assume no additional piece in this parametrized probe. Give the local operator Dirichlet boundary at the graph boundary, even if sheets connect outside the probe. If weights/marks are pulled back continuously on each graph and the hypotheses of Theorem 1 hold, then at bounded endpoint-separated windows

$$
\mathcal C_{j,U,r_j}(a_j,b_j;I,K)\longrightarrow m\mathcal C_{U,r}(a,b;I,K),
\qquad \mu_{j,U}\rightharpoonup m\mu_U .
$$

In particular, if the reference current for (1,1;I,I) has nonzero rank, the ratio of these rank currents is **exactly m** for all large j. Normalizing by weighted area instead gives the same limiting normalized current for every m. Under additional smooth time-dependent convergence on a compact time interval with a uniform endpoint gap and uniform coefficient convergence, Theorem 1 and the same proof hold uniformly in time. This statement imposes no singular-flow existence or tangent regularity hypothesis except for the explicitly given multigraph situation in which it is used.

Proof. Pull back each sheet by the normal graph map to U. The local Hilbert space of the disjoint domains is a direct sum, the local Dirichlet Friedrichs operator the orthogonal direct sum (connections outside U cannot change this domain). Each component converges by Theorem 1, including its finite projector ranks. Sum over the fixed m. For volume, pull back each density to μ and use uniform convergence. Thus normalized marginal law erases the integer while absolute marks recover it. Uniform versions of the form estimates apply for a compact parameter interval; the uniform spectral gap and compact-resolvent estimates supply uniform projection constants, equivalently a finite cover by fixed contours. QED.

This is a nontrivial conditional-on-geometric-input **transport theorem**, not a deduction that smooth multigraph limits with m>1 cannot arise. Actually take m distinct horizontal planes at heights jε, j=1,…,m, in Euclidean R^{n+1}; their product disks over U are isometric with identical Jacobi operators. They are actual stationary mean-curvature flows on any time interval. For ε→0 the local mass factor is m, and all normalized currents coincide even before the limit with the single plane in the unweighted case. These are sequences of flows, **not** blowups of a single closed embedded flow at its first singularity; this scope distinction prevents a fake multiplicity-one counterexample. A proposed law ruling out m>1 using only smooth local spectral transport would already forbid this legitimate multigraph calibration unless it introduced global dynamical restrictions.

The local spectral projection setup therefore neither presupposes nor solves multiplicity one. It identifies exactly where information is lost by normalization and why a global history/neck condition, not mere covariance of two local observables, is needed for a genuinely new cross-scale theorem.
