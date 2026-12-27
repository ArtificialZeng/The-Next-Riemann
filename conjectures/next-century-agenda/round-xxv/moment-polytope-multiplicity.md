# Identical moment geometry and Hilbert growth can conceal exponential highest-weight multiplicity gaps

**Status:** exact unconditional representation-theoretic obstruction. Classical Weyl character theory and coadjoint-orbit quantization are credited inputs. This is not a proof of VP≠VNP or a new independent flagship. It rejects a strong reconstruction premise even with complete support data and no saturation holes. The main new lane is quantitative representation geometry.

## 1. Statement and notation

For SL₃ write V_{a,b} for the irreducible representation of highest Dynkin weight aω₁+bω₂. Use α₁=(2,−1), α₂=(−1,2) in Dynkin coordinates; the root lattice consists of integer triples summing to zero in the e-coordinate realization. We use the ordinary Borel–Weil identification of positive integral coadjoint-orbit quantization with irreducibles (choose the sign/dual convention consistently). Products of flag varieties quantize as tensor products for the diagonal action. A nonabelian moment polytope is the image in the closed dominant chamber, equivalently the closure of normalized highest weights occurring at all positive integral stretches, by the classical moment-polytope/quantization support theorem. Neither ordinary dimensions nor support counts record the actual multiplicities.

**Theorem A (same geometry, same complete support, same Hilbert polynomial).** For every integer t≥1 consider

    U_t=V_{t,5t}⊗V_{6t,2t},   W_t=V_{t,3t}⊗V_{6t,4t},
    L_t=V_{30t,30t}.

The smooth projective varieties underlying L_t⊗U_t and L_t⊗W_t are products of three complete SL₃ flags with fixed ample linearizations stretched by t. Their normalized nonabelian moment polytopes coincide; all their occurring highest weights coincide at every stretch, and their total dimensions are exactly equal for each t. Yet at a fixed common interior highest weight η_t=(38t,32t) their multiplicities are respectively

    choose(t+3,3)(2t+1),    choose(t+3,3)(5t/2+1).              (1)

Thus the leading normalized multiplicity constants differ by factor 5/4. Taking N independent Cartesian factors, with group SL₃^N, preserves the same polytope, support, and entire Hilbert polynomial across the pair, while the ratio at the common interior point becomes

    ((5t/2+1)/(2t+1))^N ≥ (7/6)^N.

The result is not a hole in a Kronecker or LR semigroup, not a boundary-weight example, and not a comparison of isolated torus weights mistaken for nonabelian quantization.

## 2. Saturated torus supports and a deep-dominant shift

For V_{q,q}, the identity Sym^q(C³)⊗Sym^q((C³)*)=⊕_{j=0}^q V_{j,j} is the classical symmetric-power tensor decomposition (equivalently the traceless bihomogeneous decomposition). For a weight β=(β₁,β₂,β₃) in the root lattice put s=Σ β_i^+. Weight multiplicity in the symmetric tensor is the number of ordered exponent triples of size q with difference β: nonnegative residual components have total q−s. This number is choose(q−s+2,2) for q≥s and zero otherwise. Subtract the q−1 tensor to obtain

    mult_{V_{q,q}}(β)=q−s+1 for s≤q, and zero otherwise.    (2)

In particular the support is the full root-lattice hexagon s≤q, equivalently max|β_i|≤q (for three coordinates summing to zero). Both U_t and W_t have Cartan component V_{7t,7t}, hence contain the full hexagonal support. All their weights lie in the same hexagon: each tensor factor weight lies in the Weyl orbit convex hull of its highest weight, the Minkowski sum of such Weyl permutahedra is the Weyl permutahedron of the dominant sum (support functions add in the common Weyl chambers), and both highest sums equal (7t,7t). All weights lie in the same root-lattice coset, here the root lattice itself, since the total highest weight is (7t,7t). Thus their supports coincide exactly at every degree.

For any representation V with Weyl-invariant weight multiplicities, if λ+β is dominant for every support weight β, Weyl's character formula gives

    V_λ⊗V ≅ ⊕_β V_{λ+β}^{⊕mult_V(β)}.                      (3)

Indeed multiply A_{λ+ρ}/A_ρ by χ_V. Regroup the numerator using Weyl invariance of the coefficients as Σ m(β)A_{λ+β+ρ}; every shifted numerator is that of an actual dominant representation. In our case λ=(30t,30t) exceeds the maximal possible absolute simple-coroot pairing of β (≤14t) throughout the hexagon, so the hypothesis holds. Equation (3) turns the full equal supports into equal **highest-weight** supports. At all t, normalized weights are exactly the allowed root lattice points of λ/t translated by the hexagon (scaled by 1/t), so their closures give the same nonabelian moment polytope. The point β_t=(7t,7t)−tα₁−3tα₂=(8t,2t), in e-coordinates (6t,−2t,−4t), lies a fixed positive normalized distance from every facet. Its shift yields η_t in the statement.

## 3. Exact equality of total dimension, different local coefficients

The SL₃ Weyl dimension formula is dim V_{a,b}=(a+1)(b+1)(a+b+2)/2. Both two-factor products yield exactly the same six factors (ct+1), c=1,2,3,4,5,6, in a different order. Multiplication by the common dim L_t preserves equality. Thus no difference is hidden in the total Hilbert polynomial; Borel–Weil identifies these dimensions as quantized section counts for the respective ample linearizations.

Use formal variables x=e^{−α₁}, y=e^{−α₂}. The highest-normalized SL₃ character is the Weyl numerator divided by (1−x)(1−y)(1−xy). For highest weight (a,b), the only numerator terms with x-degree zero are 1−y^{b+1}; every other term has x-degree at least a+1, by the explicit six Weyl terms (or the inversion-root description). At coefficient x^t y^{3t} in either product, all nonzero x-degree numerator terms disappear since every a≥t. The remaining numerator is (1−y^{b₁+1})(1−y^{b₂+1}). Write

    F(k,l)=[x^k y^l](1−x)^{-2}(1−y)^{-2}(1−xy)^{-2}
          =Σ_{h=0}^{min(k,l)} (h+1)(k−h+1)(l−h+1).

For l≥k−1 the upper limit may be k (possibly a final zero term). The symmetric weights (h+1)(k−h+1) sum to choose(k+3,3) and have weighted mean h=k/2. Hence F(k,l)=choose(k+3,3)(l+1−k/2). In U_t the only nontrivial surviving y correction is y^{2t+1}; in W_t both b's exceed or equal 3t, so none survives. Therefore

    mult_U(β_t)=F(t,3t)−F(t,t−1)=choose(t+3,3)(2t+1),
    mult_W(β_t)=F(t,3t)=choose(t+3,3)(5t/2+1).

The apparently fractional factor always multiplies to an integer, by the sum formula. Equation (3) proves (1); Cartesian products multiply both dimensions and multiplicities and take products of supports and polytopes. At t=1 the ratio is 7/6, increasing to 5/4; thus the exponential separation is unconditional and uniformly interior even at finite t. This finishes Theorem A.

## 4. A single fixed geometry: neighboring interior weights with superpolynomial ratios

A complementary exact stability obstruction holds without changing varieties or line bundles at all. For each N use group SL₃^N and the product of the two-factor representations V_{3t,3t}⊗V_{t,t}. By (2),(3), the output highest weights λ=(3t,3t) and λ+α₁ have multiplicities t+1 and t respectively. All support weights satisfy the deep-dominance shift hypothesis (their simple-coroot pairing is bounded by 2t). Take the product weights η=(λ,…,λ), η'=(λ+α₁,…,λ+α₁). Both lie at uniformly positive normalized facet depth in the same nonabelian moment polytope. Their multiplicities have exact ratio (1+1/t)^N. With t=floor(N^{3/4}), their ordinary Euclidean distance after dividing by t is O(√N/t)=O(N^{-1/4}), while log ratio ∼N/t=Θ(N^{1/4}); with the normalized sup metric t=floor√N gives exp(Θ√N) ratio. Thus polynomial or dimension-free local multiplicity stability based only on moment distance and facet depth is false. The accumulated ℓ¹ distance/rank scale, which here is N/t, is not excluded. Fixed-rank semiclassical volume results are not contradicted by this product-rank divergence.

## 5. What survives and what does not

The moment polytope is a support invariant, even when supplemented by every stretch support and the entire ordinary dimension/Hilbert polynomial. In particular these data do not determine the leading Duistermaat–Heckman-type distribution, let alone exact individual multiplicities. This does not refute quantum marginal *compatibility* (support geometry), classical saturation in type A, or leading asymptotic results under much richer equivariant data. Indeed the full character trivially recovers multiplicities, and suitable symplectic reduced-space volume carries additional data. One should seek new stable normalized profiles involving such data, gluing and growing rank; the present theorem is an obstruction, not a new century conjecture. No logical reduction to circuit lower bounds follows from exponential multiplicity gaps alone.

## 6. Fixed simple group, exponential gap (no product-group loophole)

There is also a fixed-SL₃ construction. Put t=1 in U,W, both of dimension 5040. Let P_U(x,y), P_W(x,y) be their highest-normalized character polynomials (nonnegative weight coefficients). At x=0 the root strings from Section 3 give exactly

    P_W(0,y)−P_U(0,y)=y³(1−y)(1−y²)/(1−y)² = y³(1+y).

At y=1/2 this is 3/16. For x=10^{-6}, the total absolute possible change of the difference from x=0 is at most x(dim U+dim W)=10080·10^{-6}<3/16, so ρ=P_W(x,1/2)/P_U(x,1/2)>1. All coefficients are nonnegative; as every weight monomial is bounded by 1 here, these numbers are explicit finite positive rational evaluations.

Take U^{⊗N} and W^{⊗N} under the diagonal action of the *same* SL₃. Their supports are full saturated hexagons of highest sum (7N,7N), since both contain V_{7N,7N}. More generally the fixed N varieties with stretched line bundles t have U_t^{⊗N}, W_t^{⊗N}, equal supports and total dimension for every t. Add the common factor V_{30Nt,30Nt}, making all weights into highest weights via (3). Thus two smooth products of 2N+1 flags have identical nonabelian moment polytope, support semigroup and Hilbert polynomial at every degree.

Define a probability distribution on lowering weights (k,l) of W proportional to the coefficient times x^k y^l at the above positive x,y, and write m for its mean. Its support is the full common hexagon in lowering coordinates; m is strictly interior (all vertices receive positive mass). The sum of N independent draws has expectation Nm and bounded individual covariance. By Chebyshev it has probability ≥1/2 within Euclidean radius N^{3/4} for all sufficiently large N. There are O(N²) lattice weights in the total support. Choose any weight (k_N,l_N) in that radius with tilted probability ≥c/N². The corresponding W^{⊗N} coefficient times x^{k_N} y^{l_N} is ≥c P_W^N/N², whereas the U^{⊗N} coefficient times the same monomial is ≤P_U^N. Both are positive by saturation, so their ratio is ≥cρ^N/N². The chosen normalized weights approach the fixed strictly interior m. Transfer by (3) after the common V_{30N,30N}; the interior point and exponentially separated multiplicity survive in the nonabelian moment polytope. This proves an exponential gap in family size even at fixed simple group, without relying on tensor factors for independent group actions. It is an exact existence lower bound, not a purported explicit uniform optimum or hardness reduction.

## 7. A sharp surviving quantitative boundary for actual fiber geometry

For a convex body projected onto a moment-coordinate base Q, let v(x) be the D-dimensional Euclidean volume of a fiber (use a fixed parallel fiber space). Brunn–Minkowski gives concavity of v^{1/D}. If x,y both have distance at least δ>0 to the relative boundary in the affine span of Q, extend the segment from x through y by distance δ, to z∈Q. Express y as convex combination of x,z; positivity and concavity give v(x)/v(y)≤(1+||x−y||/δ)^D, and exchanging x,y gives

    |log v(x)−log v(y)|≤D log(1+||x−y||/δ)

for positive fibers. If a fiber is a convex body in a fixed lattice-covolume-one coordinate system, and contains a ball of radius R>√D/2, a standard unit-cube sandwich bounds the lattice count by its volume times factors (1−√D/(2R))^D and (1+√D/(2R))^D. Indeed the union of centered unit cubes at lattice points in the body lies within its √D/2 neighborhood and contains the corresponding eroded body; dilating about the inscribed-ball center gives the two volume bounds. More general lattices require their actual covering radius and covolume, not unit-cube constants. Consequently saturated polytopal fiber models with a common lattice and explicit inradius have quantitative multiplicity stability, with the dimension factor essential. This classical comparison illustrates what additional data the counterexamples are missing; it does not assert that every representation multiplicity is such a saturated lattice-fiber count, particularly not general Kronecker or plethysm coefficients.

## 8. Literature firewall

- Bürgisser–Ikenmeyer–Panova [1604.06431](https://arxiv.org/abs/1604.06431) rule out the proposed occurrence-obstruction approach to padded permanent versus determinant, not multiplicity obstructions. Dörfler–Ikenmeyer–Panova [1901.04576](https://arxiv.org/abs/1901.04576) already prove examples separating via multiplicities when occurrences cannot separate. The new precise examples here concern full saturated support plus equal ordinary Hilbert polynomials in smooth flag products and quantitative interior exponential gaps. No general priority over their work is implied.
- Ikenmeyer–Mulmuley–Walter [1507.02955](https://arxiv.org/abs/1507.02955) exhibit failure of Kronecker saturation and hardness of positivity; our examples do not use zero coefficients. Manivel [1411.3498](https://arxiv.org/abs/1411.3498) develops stable Kronecker asymptotics, and [Christandl et al., 1204.0741](https://arxiv.org/abs/1204.0741) distinguish support from actual spectral distribution in quantum marginals.
- Recent [van den Berg et al., 2503.22633](https://arxiv.org/abs/2503.22633) prove moment-polytope separations for matrix multiplication tensors, including a no-go for an operational characterization by asymptotic restriction. That is not contradicted by equal-polytopes examples in a different class. The preliminary 2025–26 literature screen does not certify priority; no recent claim is used as a theorem to derive (1),(2),(3) or the exponential separation. The classical comparison in Section 7 provides a precise positive boundary instead of a premature new GCT nomination.

## 9. Even the full limiting multiplicity density and Hilbert polynomial do not give uniform discrete stability

A separate example isolates the subleading (Todd-type) correction. On B=P¹×P¹ use ample L₀=O(1,6), L₁=O(2,3). For the smooth projective bundle P(L₀⊕L₁) with the tautological ample line bundle (quotient convention with pushforward Sym), give the summands torus weights 0 and 1. In degree t weight k occurs for 0≤k≤t with multiplicity

    m(t,k)=(t+k+1)(6t−3k+1).

Swap the weight assignments (or the line bundles); m'(t,k)=m(t,t−k)=(2t−k+1)(3t+3k+1). Both have identical support, dimension sum for every t, and identical leading normalized density f(s)=6+3s−3s² on the interval s=k/t∈[0,1], which is symmetric. But m−m'=2t−4k, and e.g. at k=t/4 the ratio differs by order 1/t. Taking N independent Cartesian factors again yields a ratio exp(Θ(N/t)) at this interior point with identical full product leading density. The following construction avoids even the varying-rank issue and gives a fixed nonabelian group test.

Let F be the complete SL₃ flag, λ₀=(L−1,L+1), λ₁=(L+1,L−1) with L≥2 an integer. Over B^N×F take the fiber product of the N projective bundles pulled back from B_j×F with summands L₀,j⊗𝓛_{λ₀}, L₁,j⊗𝓛_{λ₁}, and the tensor of their tautological quotient line bundles. These are smooth polarized varieties: the summands on B_j×F are ample, their direct sums are ample vector bundles, and the fiber product is a closed subvariety of the product of the individual ample projective bundles, so the restriction of the exterior product is ample. In the second variety interchange L₀ and L₁ in each summand but leave the flag weights fixed. The group SL₃ acts diagonally on the flag and trivially on B factors; use the standard induced action/linearization. Projective-bundle pushforward and Borel–Weil give in both varieties the highest weights

    λ(K)=(LNt+2K−Nt,LNt−2K+Nt),  K=0,…,Nt,

with multiplicities [z^K]M_t(z)^N and [z^K]M_t'(z)^N, respectively, where M_t=Σ_{k=0}^t m(t,k) z^k, M_t'=Σ m'(t,k) z^k. Thus the exact highest-weight support is the same at every t, and the ordinary Hilbert polynomials agree: reflection K↦Nt−K exchanges coefficient arrays and the two Dynkin components, preserving Weyl dimension. For each fixed N, dividing the multiplicity measures by the natural Riemann-sum normalization gives the N-fold convolution of f(s)ds in both cases (m(t,k)/t² converges uniformly to f(k/t)). This establishes **equal full leading multiplicity measures**, and multiplying by the common limiting Weyl dimension function gives the same full leading nonabelian pushforward measure; no assertion about every subleading coefficient is made. The polytope is a nontrivial line segment, and all selected weights below are uniformly in its *relative* interior.

Fix h>0 and evaluate at z=e^{−h/t}. From m−m'=2t−4k and the uniform polynomial expansion and Riemann sums,

    M_t(z)/M_t'(z)=1+c_h/t+O_h(t^{-2}),
    c_h= [∫₀¹(2−4s)e^{−hs} ds]/[∫₀¹ f(s)e^{−hs} ds]>0.

Positivity follows by pairing s<1/2 with 1−s. Under the tilted distribution m(t,k)e^{−hk/t}/M_t, k/t has mean converging to a point μ_h strictly inside (0,1) (positive density f e^{-hs}). Independent N-fold sums have variance at most N in scaled variables. Chebyshev therefore gives at least half the tilted probability in a fixed relative-interior window about Nμ_h for all large N,t. There are at most Nt+1 possible K. At some such K, the numerator weighted coefficient is ≥M_t^N/(2(Nt+1)), whereas the denominator weighted coefficient is ≤(M_t')^N. Hence the multiplicity ratio is ≥exp(c_h N/(2t))/(2(Nt+1)) for t sufficiently large. Conversely m,m'≥6t² and |m−m'|≤2t, so every ratio of convolution coefficients is at most (1+C/t)^N by termwise domination. Taking t≈N^{3/4} gives an interior ratio with logarithm Θ(N^{1/4}), despite t→∞, the SAME full leading density, same ordinary Hilbert polynomial, and same all-degree support. At every fixed N the leading density theorem holds normally; what fails is uniformity as the dimension of the polarized varieties grows. The example is stronger than a polytope-only counterexample and locates specifically the order N/t accumulation invisible to leading semiclassical volume. No implication of the known semiclassical correspondence is contradicted.

## 10. Arbitrarily many prescribed matching semiclassical orders

The preceding subleading obstruction extends to any fixed finite order J≥0. Put d=2^{J+1}, indices n=1,…,d, signs σ_n=(−1)^{popcount(n−1)}, M=lcm(1,…,d) and c_n=M/n. The identity Σ σ_n e^{nz}=e^z∏_{r=0}^{J}(1−e^{2^r z}) gives zero signed power sums through degree J, and nonzero degree J+1. On B=(P¹)^d let degrees of L₀ be c_n for σ_n=+1 and 2c_n for σ_n=−1, and those of L₁ reversed. Both are ample. The weight multiplicities of P(L₀⊕L₁) and its swapped-weight version are now

    m(t,k)=∏_n (t c_n A_{σ_n}(s)+1),  m'(t,k)=m(t,t−k),
    s=k/t, A_+(s)=1+s, A_−(s)=2−s.

The leading polynomial is symmetric (equal numbers of both signs). The Taylor series of log(m/m') in t^{-1} is uniformly convergent for large t; its coefficient at degree r≥1 is exactly

    (−1)^{r+1}/r · M^{-r} (Σ σ_n n^r) · ((1+s)^{-r}−(2−s)^{-r}).

Thus the first J coefficients vanish and the coefficient at r=J+1 is a nonzero antisymmetric function away from s=1/2. For every fixed N, multiplicities of the fixed-SL₃ associated-bundle construction of Section 9 then agree to relative error O_N(t^{-J−1}) uniformly at every occurring weight: summing positive summands preserves the relative comparison. This means leading and first J orders of the normalized multiplicity profiles match wherever those coefficient expansions are defined, not that two full equivariant characteristic classes are equal. Supports and Hilbert polynomials still coincide exactly and the full leading density coincides.

At z=e^{-h/t}, fixed h>0, the same computation of tilted sums gives M_t/M_t'=1+c_h t^{-J−1}+O_h(t^{-J−2}), with c_h nonzero: integrate the antisymmetric nonzero coefficient against the symmetric positive leading density and e^{-hs}, pairing s with 1−s. Swap the labels if necessary. The tilted mean is strictly interior, Chebyshev and pigeonhole work as before, and the termwise upper bound is (1+C t^{-J−1})^N. Choose integer t≈N^{1/[2(J+1)]}; the selected common interior highest weight then has log ratio Θ(N/t^{J+1})=Θ(√N), despite arbitrarily many previously prescribed orders of matching. This is a fixed-simple-group, finite-jet-stability obstruction, not an obstruction to full exact equivariant Riemann–Roch data. It underscores why a new theorem must control dimension and the remainder, rather than only increase the number of fixed semiclassical orders.

For fixed J,N one can state the jet comparison without relying on informal asymptotics: m−m' is uniformly O_J(t^{d−J−1}) with d=2^{J+1}; products and convolution show at each K a difference O_{J,N}(t^{N(d+1)−J−2}), one order J+1 below the natural leading multiplicity scale. Summing over the common grid, with Weyl dimensions O_N(t³), yields O_{J,N}(t^{−J−1}) difference in the normalized weight measures in total variation. The projective-bundle varieties grow in dimension and are not single dense SL₃ orbit closures. None of these examples disproves a GCT statement specialized to orbit closures; it is the general finite-jet inference principle that fails.

Recent additional primary boundaries: [CCC 2025, metapolynomial isotypic proofs](https://doi.org/10.4230/LIPIcs.CCC.2025.26), [JSC 2026 multiplicity obstructions](https://doi.org/10.1016/j.jsc.2025.102458), [J. Algebra 2026 Kronecker moduli toric degeneration](https://doi.org/10.1016/j.jalgebra.2025.08.015). They address specialized geometry or multiplicity structures, not this generic stability claim. The earlier asymptotic-growth perspective [1204.4379](https://arxiv.org/abs/1204.4379) already delineates limits of growth-rate obstructions. None is used as an unverified hypothesis.
