# The Observable Rank-Stratification Architecture (ORSA)

**Original exploratory formulation, December 27, 2026. Open *; Campaign III Phase 1.** This is a joint rank-geometry proposal in group algebras and topology, not a cryptographic assumption, an automorphic conjecture, or an assertion of a second certified SSS+ flagship. Its nearest serious comparator is Jaikin-Zapirain's approximation/division-ring program. The exact unresolved comparison is part of the conjecture's audit.

## 1. The input and the observable scheme

Let G be a finitely generated torsion-free discrete group, with identity e and any finite symmetric generating set. Write B_R for the word ball. Fix positive integers m,n and a finite support F ⊂ G. Put D=mn|F| and

    X = Spec Z[t_{ijg}: 1≤i≤m, 1≤j≤n, g∈F],
    A(t)_{ij} = Σ_{g∈F} t_{ijg} g.

A point over a field k means a ring map Z[t]→k; its scheme point is the kernel, not an ordered embedding of the residue field in k. Every matrix over a group algebra has such a presentation. Polynomial families and repeated coefficients are pullbacks of this genuinely independent coefficient family.

There are two **observation types** for the *same* universal operator.

* **Exact tracial observation (characteristic zero).** A homomorphism U:G→U(M) into a finite von Neumann algebra with normalized faithful normal trace τ, together with a complex point x of X. The observed rank is
  `r_U(A_x)=(Tr_n⊗τ)(1_(0,∞)(A_x^*A_x))`, where g is represented by U_g and the matrix trace is unnormalized. Its local defect is max_{g∈B_R\{e}} |τ(U_g)|. The left regular model always has defect zero. Exact multiplicativity is required; almost-unitary representations in Hilbert–Schmidt norm are **not** included.
* **Permutation observation (any field).** Let Ω be a finite nonempty set, and σ:G→Sym(Ω) with σ(e)=id. Use the permutation matrices of σ(g) in k. The observed rank is
  `r_σ(A_x)=rank_k(A_x(σ))/|Ω|`.
  Local defect is the maximum of the normalized Hamming distances of σ(gh) from σ(g)σ(h) for g,h∈B_R and of the fixed-point fractions of σ(g) for e≠g∈B_{2R}. The map is defined on G; only finitely many of its values enter a test. Exact finite actions are included. For any finitely generated sofic G, permutation observations of arbitrarily small defect exist at every finite radius. Conversely the latter property is the definition of soficity. No soficity is assumed in the tracial sector.

The **observable base** X_G is all of X if G is sofic and the generic characteristic-zero fiber X_Q if not. This is forced by availability of arbitrarily accurate observations: positive-characteristic finite permutation observations are not presumed to exist for a nonsofic group. A characteristic-zero scheme point can be observed in some C-point because the finitely generated residue field embeds in C. In positive characteristic a residue-field point itself is an admissible field point. Rank comparisons do not assume any global field embedding across characteristics.

## 2. One uniform limit law

Let O(R,ε) comprise the observations just defined with radius R and defect ≤ε, using coefficient points on X_G. An observation o determines x(o)∈X_G and r_o(A). Regard the rank profiles as functions on this disjoint space of observations equipped with its evaluation map to X_G.

**ORSA conjecture.** For every G,m,n,F as above, there exists a constructible integer-valued function

    ρ_{G,A}: X_G → {0,1,...,min(m,n)}

such that

    for every δ>0 there exist R and ε>0 with
    sup_{o ∈ O(R,ε)} | r_o(A) − ρ_{G,A}(x(o)) | < δ.                 (ORSA)

Constructible means each rank fiber is a finite union of locally closed subsets of the indicated Noetherian scheme; it is not merely a measurable function of complex coefficients. The quantifiers hold uniformly in the field, all coefficient specializations including singular strata, Ω, and all exact tracial models. There is no universal rate in R or ε, no bound on the complexity of the strata, and no assertion about determinant magnitudes or singular-value densities.

The observer limit is unique: for any point, fix a field realization, and use the exact regular representation in characteristic zero (with an embedding of the finite-type coefficient field) or a sequence of increasingly accurate permutation models in the sofic sector. Two putative limits at that point differ by ≤2δ for every δ. Thus the object is canonical where observed; there is deliberately no assertion of a canonical positive-characteristic rank on a nonsofic group.

This is one local-to-global convergence in the space of finite-type coefficient-rank functions. The old pointwise approximation assertions arise by fixing x; the integrality assertion arises from the exact observation; the arithmetic algebraicity assertion arises from constructibility; mixed-characteristic specialization probes the same rank atlas, not a second axiom. We do not assert logical independence from the conjunction of known rank/localization conjectures. That is a central Phase-2 gate.

## 3. Typed structural operations

For a fixed field and point, ordinary matrix rank inequalities in finite models, and support-projection rank inequalities in finite von Neumann algebras, imply the following for ρ (under ORSA):

* r(0)=0, r(I_j)=j; r(A⊕B)=r(A)+r(B).
* r(AB)≤min(r(A),r(B)); for A:m×n and B:n×l, r(AB)≥r(A)+r(B)−n. In the finite approximate model, replace A(σ)B(σ) by (AB)(σ): each multiplication error is supported on at most ε|Ω| columns per word pair. A finite sum has rank error ≤Cε|Ω|, independent of the coefficients or of the field. Thus the limit inequalities follow.
* For a finite free chain complex over kG with boundary matrices d_j, the number
  `b_j^ρ=c_j−ρ(d_j)−ρ(d_{j+1})`
  is a nonnegative integer. Over C it is exactly the reduced L² dimension. Over an exact finite cover it is the limiting normalized Betti number, by rank-nullity. For approximate permutation actions we claim convergence of the two rank defects, not that they form an exact finite chain complex.
* Polynomial coefficient maps pull back the constructible rank strata. Arbitrary base-field extensions preserving the same scheme point preserve the rank. Block operations and finite chain homotopy invariance follow from the preceding common rank calculus, not from identifications of individual spectral projections.
* Changing generators changes which finite sets are tested but not the limiting atlas. Adding support with zero coefficients is a closed-face pullback. This is distinct from identifying two independent coefficient variables (which is permitted for rank, but may be destructive for logarithmic determinant approximation).

The full family of strata of +, product, block sums and chain complexes is the architecture. A single operator's list of real spectral moments, its Newton polygon, or the Betti number of one cover is not the object. Tensor twists and the exact matrix-elimination calibration are established in separate proofs.

## 4. Explicit nonclaims

ORSA does not state that kernel projections lie in C*_r(G), nor that this rank function reconstructs higher K-theory, spectral measures, Hodge classes, or a geodesic-flow defect. It does not imply Singer, Novikov or Baum–Connes by any argument supplied here. The determinant counterexamples are not repaired by redefining determinant. No group algebra in positive characteristic is asserted to be a domain for nonsofic groups. In particular positive-characteristic direct-finiteness announcements are a serious reason for retaining the observable boundary.

This round provides full conditional reductions to the general torsion-free complex strong Atiyah problem and a strengthened positive-characteristic Lück-approximation problem, plus algebraic eigenvalues and a mixed-characteristic twist theorem. Those are genuinely different mathematical assertions, but Atiyah and the positive-characteristic rank problems form the same broad historical program; they are not yet a demonstrated Singer–Atiyah or Novikov–Atiyah unification. The SSS+ architectural direction is exploratory, not earned.

## 5. Conditional finite determinantal realization and subgroup functoriality

There is a useful exact geometric consequence of the simultaneous law that is stronger than pointwise integrality. Suppose G is sofic and choose δ<1/2. ORSA and soficity supply **one** sufficiently accurate finite permutation model σ on N sites, independent of the field and the coefficient point. In that model the matrix `A(t)(σ)` is an mN×nN matrix of integral linear polynomials. For *every scheme point* x,

    ρ(x) = floor(rank_{κ(x)} A(x)(σ)/N + 1/2).

The field κ(x) is the fraction field of the coordinate ring modulo the prime defining the point; rank is unchanged after any field extension. Consequently the closed rank strata are precisely

    X_{≤j}=V(all minors of size ceil(N(j+1/2)) of A(t)(σ)),

with the obvious full-scheme convention if the minor size exceeds the smaller dimension. To check the threshold, ρ≤j iff normalized observed rank is strictly below j+1/2, by the strict δ<1/2 bound. Integral ordinary rank is therefore smaller than ceil(N(j+1/2)). We take the reduced closed sets; no scheme-multiplicity comparison is asserted. They are independent of the chosen sufficiently accurate model by uniqueness of the rank atlas (ideals up to radical). Thus the sofic sector has **Zariski specialization semicontinuity**, a finite nested determinantal filtration intrinsic to the group and support. This gives one finite certificate of the entire mixed-characteristic rank profile, in contrast to choosing a separate approximation for every point. It gives no effective way to find the required radius.

This finite realization is not imposed as an extra axiom; it is a consequence of the single law. For nonsofic G we require only constructibility on the complex sector, not a nonexistent finite realization.

If H⊂G is a finitely generated subgroup, the atlas for a matrix supported in H is the restriction of the atlas for G, wherever both are observable. In characteristic zero the regular trace on H is the restriction of the regular G trace and the coset decomposition proves equality. In the sofic case restrict the same arbitrarily accurate finite models of G to H; the local errors still vanish. Uniqueness of both common limits then proves equality over every field. There is no positive-characteristic assertion for an inclusion into a nonsofic group.

For H of finite index j in a sofic G, induction yields the familiar scaling of rank and the associated finite-cover homology. Explicitly fix coset representatives t_i with g t_i=t_{k(g,i)}h(g,i), h(g,i)∈H. Given an H model on Ω, define a G model on the j copies by (i,x)↦(k(g,i),σ_H(h(g,i))x). For a finite test, the cocycle identity h(g g',i)=h(g,k(g',i)) h(g',i) makes multiplication errors no greater than the finite maximum of corresponding H errors. If g≠e and k(g,i)=i then h(g,i)≠e, so the fixed-point fractions vanish. This is a sofic sequence. Under the same block decomposition the matrix of A over G evaluated in it is exactly the H-matrix obtained by replacing left multiplication by g with this coset block matrix. Therefore the H-rank of the induced matrix is j times the G-rank (the observers have |Ω| and j|Ω| sites respectively). The equality holds on the whole coefficient family and hence on the determinantal strata with their rank indices scaled. For exact regular representations this is the usual finite-index von Neumann trace scaling. A canonical atlas respecting subgroup and finite-index induction is substantially more than standalone numeric ranks.
