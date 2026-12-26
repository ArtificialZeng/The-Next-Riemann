# Selected — three established conjectures for the next century

Status reviewed on 26 December 2026 UTC. These questions are **Selected**, not originating in this project. Stars denote prospective internal impact nominations, not historical or prize certification.

## 1. General rational Tate conjecture over finite fields (SSS*)

**Origin:** John Tate and the arithmetic geometry community.

For every smooth projective geometrically connected variety X over a finite field F_q, every prime ℓ not dividing q, and every 0 ≤ r ≤ dim X, the cycle class map

$$
\mathrm{CH}^r(X)\otimes\mathbb Q_\ell \longrightarrow H^{2r}_{\mathrm{et}}(X_{\overline{\mathbb F}_q},\mathbb Q_\ell(r))^{\mathrm{Gal}(\overline{\mathbb F}_q/\mathbb F_q)}
$$

is surjective.

**Why a Millennium-scale nominee.** This is the arithmetic analogue of the rational algebraic cycle problem: invariance under the arithmetic symmetry is predicted to be sufficient for a cohomology class to come from algebraic cycles. It would provide a basic foundation for motives in positive characteristic. In particular, by applying the assertion to products X × Y, Poincaré duality and the Künneth decomposition turn a Galois-equivariant linear map between ℓ-adic cohomology spaces of corresponding weight into an invariant class on the product. The conjecture would realize that class by a Q_ℓ-linear combination of algebraic correspondences. For example, inverse hard-Lefschetz maps, including the appropriate Tate twists, become correspondences in this sense. This does not silently strengthen the conclusion to rational coefficients, integral cycles, the equality of rational and numerical equivalence, or the full pole-order version with its semisimplicity questions.

**Status filter.** The [December 19 OpenAI divisor manuscript](https://github.com/openai/math/tree/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026) concerns codimension one. [J. S. Milne's December 23 report](https://mail.jmilne.org/math/xnotes/HTS.pdf) derives the Tate conjecture for abelian varieties from the recent CM Hodge and rationality results. Neither scope is the arbitrary smooth projective higher-codimension assertion above. No general resolution in this scope was located. See [Milne's earlier formulation](https://jmilne.org/math/xnotes/TateAim.pdf) and the [independent examination of selected December divisor/BSD statements](https://math.mit.edu/~drew/openai-bsd/index.html). The selected problem is expressly rational (Q_ℓ), not an integral version.

**Barrier and first milestone.** Outside abelian-motivic constructions and divisors, identify higher-codimension Frobenius-invariant classes on smooth projective varieties that cannot be reached by existing cycle constructions. A proof that covers a new geometric mechanism for such classes matters more than a large collection of examples.

## 2. Quantum unique ergodicity in negative curvature (S*)

**Origin:** Rudnick–Sarnak and the quantum chaos community.

For every compact connected smooth Riemannian manifold M without boundary and with strictly negative sectional curvature, for every sequence of L²-normalized eigenfunctions −Δu_j=λ_j²u_j with λ_j→∞, and for every smooth compactly supported symbol a on T*M, the semiclassical expectations satisfy

$$
\langle\operatorname{Op}_{1/\lambda_j}(a)u_j,u_j\rangle\longrightarrow\int_{S^*M}a\,dL ,
$$

where L is normalized Liouville measure and Op is a standard semiclassical pseudodifferential quantization.

**Why Fields-scale.** Classical ergodicity supplies equidistribution for a density-one subsequence through quantum ergodicity. The selected universal assertion would remove every exceptional sequence of quantum eigenstates, including all microlocal scarring, without arithmetic or Hecke hypotheses. It would directly relate chaotic classical trajectories to the high-frequency distribution of quantum states. The assertion concerns individual eigenfunctions, not spectral averages, all energy correlation statistics, or arbitrary classically chaotic systems.

**Status filter.** [Nonnenmacher, June 2026 review](https://arxiv.org/abs/2606.12098); [Rudnick's account of the problem](https://aimath.org/news/que/rudnick_summary.html); [2026 geometric semiclassical support research](https://dspace.mit.edu/entities/publication/f3dba407-a80a-4424-8b42-0430fae6a668); [December 2026 arithmetic result](https://arxiv.org/abs/2612.22318). Arithmetic Hecke–Maass results do not close the general all-eigenfunctions, all-negatively-curved-manifolds assertion. No such general resolution was located.

**Barrier and test.** For a nonarithmetic compact negatively curved surface, either exclude a semiclassical measure unequal to Liouville without a density-one qualification, or construct an actual exceptional eigenfunction sequence. Quasimodes alone do not disprove this statement.

## 3. Grigorchuk growth-gap conjecture (S*)

**Origin:** Rostislav Grigorchuk.

Use the exact comparison convention in [Bartholdi–Tointon–Yadin, December 16 2026, Conjecture 2.3](https://arxiv.org/html/2612.27599v1). For nondecreasing functions f,g on the nonnegative integers, write f ≼ g if f(n) ≤ C g(ceil(Cn))+C for all n and some C>0; f ≺ g means f ≼ g but not g ≼ f. If a finitely generated group G has word-ball growth γ_G ≺ exp(√n), then G has polynomial growth, hence is virtually nilpotent by Gromov's theorem. This freezes the strict comparison formulation in the cited source. We do not claim that it is logically equivalent to a pointwise all-radii lower bound for every superpolynomial group, since growth functions need not be comparable. A stronger gap statement asserts that all non-virtually-nilpotent G have exp(√n) ≼ γ_G.

**Why Fields-scale.** It seeks a structural gap above polynomial growth, transforming a qualitative nilpotent rigidity theorem into a sharp quantitative constraint on possible group geometries. Below the threshold, polynomial-growth groups have precise nilpotent structure and integer growth degree, not merely a bound on the metric ball counts.

**Status filter.** The December 16 preprint explicitly treats this conjecture as open and reduces a weaker small-growth version to virtual indicability (including a reduction to just-infinite groups). The residually nilpotent case has a known square-root-exponential gap. These are not the universal gap conjecture.

**Barrier and milestone.** In the authors' weaker growth regime, prove virtual indicability of an infinite just-infinite group, or find a counterexample; then seek the full square-root exponent. It is not asserted that any group attains the borderline rate.

## Rating check

Tate has comparable foundational scope to the Hodge problem, so we nominate **SSS***. QUE and the group growth gap are decisive structural questions in major fields; we nominate **S*** rather than upgrade them simply because they are hard. All remain Selected regardless of later work by this project. The rank is not a prediction of a particular award.
