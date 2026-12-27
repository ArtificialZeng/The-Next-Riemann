# Physical–Planar Connected Current (PPCC): a joint infrared/color conjecture

**Campaign V Phase 1. Original proposed quantitative synthesis; exploratory SSS+ target, Open *.** No Master seat. The conjecture below is unproved. It couples four-dimensional Yang–Mills physical spectra to the large-color noncommutative loop state through *one* connected generating functional. Its separate classical antecedents and exact model separation are audited below and in the companion manuscripts. Do not equate this with a proof of the Clay existence-and-gap problem.

## 1. Two worlds and why these particular normalizations

World A is constructive Yang–Mills in physical Euclidean time, with the physical transfer Hamiltonian, not the auxiliary Langevin generator. A mass gap in lattice units is inadequate as the cutoff is removed; one needs decay of order exp(−μ t) for **physical** time t and μ>0 independent of the cutoff (in fixed reference units).

World B is the large-color noncommutative tracial state of Wilson words. For normalized single traces, connected m-trace cumulants are expected to be of order N^(2−2m), the planar color scaling. Existence, factorization, connected fluctuation control, noncommutative positivity, and uniqueness of a limiting state are *different* assertions. We target the joint uniform planar scaling, not assert that fixed-graph planar expectation limits solve a continuum problem.

Both worlds are read by a single log source functional at scale N², with full noncommuting loop-word identities. The mixed sector asks for factorially controlled planar cumulants with exponential **physical connected-support** decay, uniformly as lattice spacing tends to zero and color rank tends to infinity together. Separate fixed-cutoff clustering and fixed-scale leading factorization do not imply this; an exact positive transfer countermodel is in [models-and-barriers.md](models-and-barriers.md).

## 2. Wilson trajectory and observable category

Fix a reference physical length (set it equal to 1); a=2^(−j) for integer j≥1. On a spatial discrete three-torus of side M sites (physical side Ma), with infinite discrete Euclidean time, take group G_N=SU(N), N≥2. The four-dimensional Wilson plaquette density in a finite time region is

    dP ∝ exp{ N β Σ_p Re Tr U_p } Π_e dHaar(U_e),

with one orientation per plaquette, U_e∈SU(N), U_(−e)=U_e^*; the infinite-time measure is the stationary vacuum transfer state on the finite spatial torus. The relevant inverse coupling is β=2/λ for 't Hooft bare coupling λ=N g₀².

To specify the UV regime rather than secretly hold β fixed, fix B<∞ and consider the explicit two-loop-scale band (natural logarithms)

    |β − (11/(12π²)) log(1/a) − (17/(44π²)) log log(1/a)| ≤ B.       (1)

These coefficients follow at the formal two-loop level from μ dλ/dμ=−11λ²/(24π²)−17λ³/(192π⁴)+..., solving for 2/λ. They only parametrize the proposed test family, and do not prove a nonperturbative tuning theorem. A physically matched Wilson trajectory still requires a genuine scale setting independent of a gap estimate. For the precise statements below one can choose any sequence in (1). We will require a physical spatial side at least L₀(B), and j≥j₀(B), so β>0. No condition on β involving an observed mass gap or cumulant is used. Whether a correct constructive trajectory belongs to this band (in its chosen scheme) is an explicit matching question; an alternate scheme would have to be checked, not silently substituted. The use of a whole bounded band is a deliberate stronger, falsifiable uniformity test; a fixed-track variant could survive if the band variant fails.

An elementary mark is the real or imaginary part W_γ=(1/N)Tr product_e U_e along a closed spatial/spacetime lattice edge word γ. The imaginary mark is allowed even though it vanishes by symmetry in some models. Mark supports D_γ are the actual geometric edges of the word. The full word (repeated edges, orientation, ordering, intersections) is retained, not just length or the number of enclosed plaquettes. Readout weights are independent of N:

    q(γ) = 1 + ℓ_phys(γ) + s(γ),

where ℓ_phys=a times edge count with multiplicity and s(γ) counts maximal consecutive straight runs (including repeats, with a chosen cyclic basepoint; use the least such count over cyclic basepoints after removing immediately retraced edges). The empty word gives a constant. For estimates the chosen representation may have larger q; its use only weakens the bound. The loop recipe is based at a given location, so arbitrary translates preserve q. Fixed axis-parallel polygonal recipes on the nested dyadic lattice have q bounded independently of a. Complex words are handled by real/imaginary multilinearity. Finite linear combinations and bounded averages extend by the corresponding weighted ℓ¹ projective seminorm, not by freely allowing arbitrary bounded nonlinear functions of a normalized trace.

Let d(D_i,D_j) be infimum physical distance between the marked supports in Euclidean time × spatial flat torus with periodic spatial distance. It can be zero for distinct overlapping words. Write

    L(D_1,…,D_m) = min_T Σ_{ij∈T} d(D_i,D_j),          (2)

where T ranges over spanning trees on labelled sites, with L=0 for m=1. It is the connected-support tree cost (not a lower bound for physical string worldsheet area); overlapping supports are not discarded. For time slabs separated by time t, every tree joining both slabs contains an edge of cost at least t.

For elementary real marks define the ordinary classical joint cumulant by

    κ(X₁,…,X_m)=Σ_{π partition of [m]} (|π|−1)! (−1)^(|π|−1)
                                        Π_{A∈π} E Π_{i∈A} X_i.

The marks are commuting random variables, but their values involve full noncommuting edge products. These are **connected trace cumulants**, not Voiculescu free cumulants. The canonical source comparison object is the germ at zero

    Φ_{a,N,M}(z;γ₁,…,γ_k)
       = N^(−2) log E exp{ N² Σ_i z_i W_{γ_i} },

where the branch is zero at z=0. Its order-m derivatives at zero are K_m=N^(2m−2)κ_m. This is a joint physical/color current on the loop word algebra: pullbacks by relabelled loops, cyclic invariance, retracing and conjugation identities are respected, and changing a source by an exact word relation changes no derivative. Products of traces are reconstructed by the moment–cumulant partition formula. We do not pretend that the trace-word space is free of finite-rank identities.

## 3. Single central conjecture (PPCC)

For each finite B in (1) there exist C≥1, c≥0, μ>0, L₀<∞ and j₀ such that for every N≥2, j≥j₀, spatial M with Ma≥L₀, β in (1), and every m≥2 elementary real trace marks (including repeated marks), one has

    | K_m(γ₁,…,γ_m) |
      ≤ m! C^m exp{c Σ_i q(γ_i) − μ L(D_1,…,D_m)}.                (PPCC)

In words: a **single connected-current norm bound** in the joint physical distance and color counting degrees, with analytic control in the number of sources. The bound is uniform over the correlated cutoff/color trajectories, not an iterated large-coupling-then-volume or cutoff-then-N limit. The m=1 pressure slope is trivially bounded by 1. Repetitions are essential: the same estimate supplies analytic pressure and tests high order rather than only fixed-order data.

This is not a statement of uniform analyticity of the unmarked partition function. It constrains the response to individually marked, differently separated noncommutative words and all mixed derivatives. The arbitrary c weight accommodates winding and length complexity; constants for a fixed geometrical recipe do not depend on cutoff. Nothing is postulated about arbitrary discontinuous functions of traces, unbounded fields, nonphysical groups, arbitrary bare couplings, or arbitrary rank-dependent sources. It may be false as stated; the most urgent falsifier is a physically short bounded-run word sequence with divergent connected normalized cumulants, a vacuum sector invisible to the specified transfer probes, or nonperturbative zeros approaching the source origin even at bounded q.

## 4. Exact analytic interpretation

Let w_i=exp(c q_i), and S=Σ_i w_i |z_i|. Since L≥0, expansion at zero and the bound give for order m≥2 a bound C^m S^m after division by m! and summation over the k^m ordered labels. Therefore the germ extends analytically and absolutely for CS<1. The generating function of bounded marks is entire; the equality exp(N² Φ)=E exp(N² Σ z_iW_i), initially near zero, extends throughout the connected weighted ℓ¹ ball by the holomorphic identity theorem. Thus it has no zeros there uniformly in a,N,M. Conversely a zero-free disk alone does not give the spatial tree weights; all mixed derivatives must retain physical support information. Restricting to a specified subclass of separated groups, extracting derivatives, and keeping (2) in the estimates yields linked response bounds; this is far more than a scalar zero-free pressure. The radius is source-weighted, not an unqualified high-dimensional polydisc independent of the number of marks.

At coincident marks this predicts large-color cumulant scaling at every order (not a claim that the *free cumulants* of the holonomy vanish). At separated marks it predicts physical clustering of every connected response, with the same color normalization. A Gaussian approximation for rescaled *fluctuations* follows only along convergent covariance sequences. The underlying gauge field is not asserted Gaussian.

## 5. What unfolds and what does not

The [reduction manuscript](reductions.md) proves:

* **A:** positive finite-cutoff physical transfer gap ≥μ uniformly across (1). Every genuine continuum OS reconstruction along a matched trajectory in that band with local observable approximation from the physical lattice Hilbert spaces inherits a gap ≥μ. No unverified 2026 existence theorem is used. Existence/nontriviality of that continuum theory and coverage of all compact simple groups are separate; SU(N) only is the asserted class. Thus the proven conditional result is the open infrared gap component of constructive four-dimensional Yang–Mills, not a complete Clay proof.
* **B:** uniform simultaneous planar factorization and subsequential deterministic positive tracial master-field limits for fixed bounded physical trace recipes, as a,N→their limits together. This does not establish a unique limit or nontriviality of bare continuum Wilson loops; perimeter renormalization and identification of a full continuum loop algebra cannot be inferred. For any actual bounded renormalized trace recipes with uniform weighted representation and limits, the same statement applies by multilinearity. For fixed lattice all word operators are included in transfer density regardless of their q.
* **C mixed:** the full physical-distance hierarchy of planar-normalized higher connected responses; uniform analytic source radius, all-order N^(2−m) control for N-scaled fluctuation cumulants and exponential connected-spanning-tree decay. A model with uniform positive transfer gap and even exact planar pressure for every single-time readout violates this at order four. A second model has planar asymptotic scaling at every fixed order in time yet no uniform analytic source neighborhood.

These are not claimed logically independent of all conceivable strengthened versions of strong-coupling or planar conjectures. They do show that the natural separate gap/equal-time factorization (and even fixed-order asymptotic planar scaling plus gap) machinery does not contain the joint current. The core is an open *quantitative* extension of known cluster and master-field methods into a genuinely correlated weak-coupling continuum regime. See [final Phase-1 audit](phase-one-audit.md) for precise maturity and comparator limits. The goal is not to prove the already-announced existence component by redefining an admissible continuum state.
