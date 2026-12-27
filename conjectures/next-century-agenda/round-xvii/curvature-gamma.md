# Curvature–Gamma correspondence and the local/global Geroch barrier

Round XVII, 27 December 2026. Original derivations from classical local heat invariant theory and explicit curvature models. The global signed sixth-curvature integral question remains open in this audit; no counterexample to integrated BSP-heat or to BSP is claimed. The local version can, however, be disproved on an actual closed strictly negatively curved manifold.

## 1. All-order leading term with exact normalization

Let (M,g) be a smooth closed Riemannian n-manifold, Γ its fundamental group, and use the trace of the lifted Hodge heat kernels on a fundamental domain. Orientability is inessential to this local calculation. Write H(s,z)=Σ_k H_k(s) z^k=Σ_j G_j(s)z^j(1+z)^(n−2j), as in XVI. The pointwise counterpart replaces H_k(s) by the fiber trace of the diagonal heat kernel at x on the lift; write its gamma coefficient g_j(s,x). Hodge star in an oriented local chart (or the orientation cover) gives reciprocal polynomial symmetry at every x. The local asymptotic coefficients are identical to those on the compact manifold because they depend only on the metric jet. Integration over a fundamental domain gives G_j.

Use the curvature sign convention that R_{abab} is the sectional curvature of an orthonormal plane and the scalar curvature is Σ_ab R_{abab}. Define the Lovelock scalars by the generalized Kronecker delta
\[
 L_j=\frac1{2^j}\delta^{i_1\ldots i_{2j}}_{k_1\ldots k_{2j}}
 R_{i_1 i_2 k_1 k_2}\cdots R_{i_{2j-1}i_{2j}k_{2j-1}k_{2j}},
\]
with L_0=1, contractions in orthonormal frames. Thus L_1=R (scalar curvature), L_2=|Rm|²−4|Ric|²+R², and L_j for dimension 2j has Euler density L_j/((4π)^j j!). In particular L_3 is an explicit cubic contraction, so the meaning and normalization of the sixth Lipschitz–Killing curvature K_6 are fixed here by K_6=L_3/((4π)^3 3!), including in n>6.

**Theorem A (all j, all n≥2j).**
\[
 \boxed{g_j(s,x)=(4\pi s)^{-n/2}\left[
 \frac{(-1)^j}{j!}s^j L_j(g,x)+O(s^{j+1})\right].}
\]
The remainder is uniform on the compact base. In particular, with integrated traces,
\[
\begin{aligned}
G_0(s)&=(4\pi s)^{-n/2}[\mathrm{Vol}(M)+O(s)],\\
G_1(s)&=(4\pi s)^{-n/2}[-s\int R\,dV+O(s^2)],\\
G_2(s)&=(4\pi s)^{-n/2}[\tfrac12s^2\int (|Rm|^2-4|Ric|^2+R^2)\,dV+O(s^3)],\\
G_3(s)&=(4\pi s)^{-n/2}[-\tfrac16s^3\int L_3\,dV+O(s^4)].
\end{aligned}
\]
Each formula is interpreted only when its corresponding j is present. All lower heat orders vanish in the indicated gamma coefficient. This is stronger than identifying the last coefficient only in the critical dimension.

**Proof.** We give a dimension-restriction argument, rather than silently extrapolating the dimension-2j Gauss–Bonnet theorem.

Write the normalized pointwise heat series (after removing (4πs)^(-n/2)) as Σ_r s^r A_r^(n)(z,x). Let c_(r,j)^(n) be the coefficient in its gamma expansion. Local heat invariant theory for natural Laplace-type operators states that each scalar A_r coefficient is an orthogonally invariant polynomial in metric jets of weight 2r, at g_ij=δ_ij, ∂g_ij=0. Here the weight of a remaining derivative jet of order a≥2 is a. This follows from the heat parametrix and its homogeneity under metric rescaling; it is the standard scalar-invariant setting in Patodi and Gilkey. Linear combinations with constant binomial coefficients preserve the same invariant space.

We require the following elementary restriction property. Stabilize an (n−1)-metric by a flat line. On the jets this puts every derivative with a last-index entry equal to zero, and fixes g=δ. The induced restriction map on scalar invariants of weight 2r is injective if n>2r. To see this, use coordinates with g=δ and first derivatives zero, with arbitrary higher jets consistent only with the symmetry of metric and derivative indices (one need not impose all geodesic-normal-coordinate identities). Every index occurring in an invariant monomial occurs an even number of times, by invariance under coordinate reflections. A product of derivative jets of total weight 2r has at most 4r indices because a jet of order a≥2 has a+2≤2a. Thus each monomial involves at most 2r distinct indices. If n>2r, every monomial misses some coordinate, so a permutation of coordinates sends its missing coordinate to the flat-line coordinate. Invariance under permutations forces its coefficient to vanish if the restricted polynomial is zero. This proves injectivity, with symmetrized jet variables treated as independent polynomial variables. The familiar invariant-theoretic restriction lemma is also given by [Gilkey–Kirsten–Vassilevich, Lemma 1.3 and Section 3](https://arxiv.org/abs/math-ph/0211020).

Multiplication by a flat line multiplies the normalized local heat polynomial by (1+z), exactly at every heat order by the product Laplacian. It consequently sends c_(r,j)^(n) to c_(r,j)^(n−1) for n>2j (when both coefficients exist). In dimension n=2j, evaluate the local polynomial at z=−1: c_(r,j)^(2j) is (−1)^j times the alternating local heat coefficient. The local de Rham index theorem (Patodi, Gilkey) gives zero for r<j and L_j/j! at r=j in the normalized expansion of the alternating trace. Thus the required coefficients at n=2j are 0 for r<j and (−1)^j L_j/j! for r=j. For n>2j≥2r the restriction map is injective by the preceding argument, and the same contraction L_j restricts to L_j on the smaller metric by the alternating delta. Inducting in dimension proves the claim for every r≤j. Integrating the uniform local heat expansion proves the global formula. QED.

A useful independent algebraic check of the restriction mechanism comes from normal-ordered fermionic creation and annihilation on the exterior algebra. A diagonal normal-ordered monomial using d distinct matched pairs has weighted trace proportional to z^d(1+z)^(n−d); unmatched pairs trace to zero. In the local heat coefficient of weight 2r, the Weitzenböck endomorphism has at most two matched pairs, connection curvature at most one, and scalar metric curvature none. Hence the highest possible degree is 2r and only the pure r-th power of the Weitzenböck endomorphism can reach it. This explains the large (1+z) multiplicity and why the leading gamma coefficient is the local Euler contraction on 2j indices. The restriction proof above fixes the constants without needing a choice of creation-operator signs.

For reference, for a symmetric curvature double form Q=Σ_{a<b,c<d} R_abcd e^{ab}⊗e^{cd}, define multiplication by wedging separately in the two factors, and trace by summing its diagonal coefficients in the ascending wedge basis. Direct antisymmetrization in the definition shows
\[
 L_j=2^j\operatorname{tr}(Q^j).
\]
At constant sectional curvature κ this is n!/(n−2j)! κ^j; restricting to a coordinate 2j-plane and summing the Lovelock scalars of the restrictions gives exactly L_j. This is an equality, not a probabilistic heuristic; equivalently the normalized sum is the uniform average over 2j-planes by rotational invariance.

### Consequences and precise equality caveats

- For all closed NPC metrics (sec≤0), G_1(s)>0 at all sufficiently small s if the metric is not flat: R≤0 and if R≡0 all section curvatures vanish, so a nonflat metric has ∫R<0. A flat metric has G_j≡0 for j>0 on its universal cover.
- The leading G_2 coefficient is nonnegative for all NPC metrics. The 4D pointwise Euler scalar is nonnegative for a nonpositive sectional curvature tensor by Milnor's algebraic inequality (see Chern's Gauss–Bonnet discussion; recent [Nonpositively curved 4-manifolds with zero Euler characteristic](https://www.sciencedirect.com/science/article/pii/S000187082500578X)). Averaging the 4-plane restrictions proves L_2≥0 in all dimensions n≥4. Whenever ∫L_2>0, including strictly negatively curved closed manifolds, G_2(s)>0 for all sufficiently small s. If ∫L_2=0 the leading formula **alone** does not fix the sign of the next term. In dimension four the coefficient is constant G_2=χ≥0 at all times. Products of a negatively curved surface and a flat factor give exactly zero higher gamma coefficients, illustrating why equality must not be treated as strict positivity. We do not assert a general higher-dimensional zero-leading-term sign without a separate proof.
- In any dimension 2j the global G_j(s)=(-1)^jχ is exact by the equivariant supertrace, not merely an asymptotic. In n=6 the leading G_3 sign is precisely the unresolved Hopf sign, not a new metric-varying scalar. In n≥7 the integral ∫L_3 is genuinely metric dependent; under scaling g↦c²g it scales as c^(n−6).

## 2. A rational six-dimensional Geroch–Klembeck calibration

Geroch's 1976 theorem was algebraic, not a closed-manifold disproof of Hopf. Here we use the explicit simplified family of [Bourguignon–Karcher (1978), Proposition 7.5](https://www.numdam.org/item/10.24033/asens.1340.pdf), compatible with the original [Geroch paper](https://doi.org/10.1090/S0002-9939-1976-0390961-8). We spell out the operators so the constants can be reproduced independently.

On R⁶ choose e_1,e_2,e_3,Je_1,Je_2,Je_3. Let I be the identity curvature double form (constant curvature +1). Let P be the curvature of complex projective three-space at holomorphic curvature 4; explicitly, in orthonormal coordinates with J_ab=<Je_a,e_b>,
\[
 P_{ab,cd}=I_{ab,cd}+2J_{ab}J_{cd}+J_{ac}J_{bd}-J_{ad}J_{bc}.
\]
Let Q be the compact Grassmannian curvature for SO(5)/(SO(3)×SO(2)), identifying the six tangent vectors with A_i=e_i∧e_4, JA_i=e_i∧e_5 in so(5). Under the invariant inner product -tr(AB)/2 its curvature entries are Q_abcd=< [A_a,A_b],[A_c,A_d] >, where A labels all six tangent matrices. The wedge matrix e_i∧e_j has (i,j)=1,(j,i)=−1. These three are algebraic curvature tensors. For
\[
 R_\alpha=I-\alpha P+3\alpha Q,\qquad 0\le\alpha\le1,
\]
the sectional range [1−α,1+2α] is proved in Proposition 7.5 (it uses the exact Grassmannian plane bounds of Lemma 7.6). The double-form trace expansion from the displayed matrices is
\[
 \operatorname{tr}R_\alpha^3=18(5+3\alpha+12\alpha^2-28\alpha^3).
\]
This is in the normalization L_3=8 tr(R³): for α=0, tr I³=90 and L_3=720. Verify.py computes the polynomial by exact wedge products, not by floating point sectional sampling. At α=9/10, section curvatures lie in [1/10,14/5], and tr R_α³=−6732/125. Reverse the sign of this tensor to obtain strictly negative sectional curvature with **positive** L_3=53856/125; the normalized leading pointwise g_3 coefficient is therefore −8976/125<0.

In any n≥7, extend −R_α by zero in extra directions, then add −ε I_n, with ε>0 sufficiently small. Every plane now has strictly negative curvature: the first term evaluates on the projected bivector in R⁶, nonpositive because a projection of a simple bivector is simple, and the added term is −ε. The cubic L_3 remains positive by continuity. At ε=1/1000 our exact calculations give

| n | tr((-R_(9/10) extended − ε I_n)^3) | leading normalized g_3 = −L_3/6 |
|---:|---:|---:|
| 7 | 5222792637/100000000 | −1740930879/25000000 |
| 8 | 632478231/12500000 | −210826077/3125000 |

The strict inequality can thus be certified for rational tensors in the first two noncritical dimensions. This is a local test, not yet an integral.

## 3. Actual closed NPC pointwise counterexamples via jet implantation

**Theorem B.** In every dimension n≥6 there is a smooth metric of strictly negative sectional curvature on a closed real hyperbolic n-manifold (underlying smooth manifold), and a neighborhood on which g_3(s,x)<0 for all sufficiently small positive s. The integrated G_3 is not forced to be negative; the construction can keep the signed sixth-curvature integral positive.

**Proof.** Start with a closed real hyperbolic n-manifold of constant curvature −1 (such compact quotients exist, e.g. arithmetic lattices). Choose geodesic normal coordinates near a point. Let R_* be the strictly negatively curved tensor from Section 2, and R_h the constant −1 tensor. The ordinary curvature normal-coordinate expansion gives a quadratic symmetric tensor Q(x) with Q(0)=∂Q(0)=0 whose linearized curvature at the origin is R_*−R_h: take the difference of the second-order normal-coordinate metric expressions, −(R_*−R_h)_{ikjl}x^k x^l/3 in the corresponding standard normal-coordinate convention. Denote the hyperbolic metric in this chart by g_h.

Fix a smooth decreasing cutoff profile η on [0,1], constant near both endpoints. For outer radius r_0 and large T choose χ(r) to be 1 for r≤r_0 e^(−T), 0 for r≥r_0, and η((log(r/r_0)+T)/T) for the transition. Then r|χ'|+r²|χ''|≤C/T, and set g=g_h+χ Q. Its eigenvalues remain positive for sufficiently small r_0. Exact quadratic-jet scaling gives |Q|≤C r², |∂Q|≤Cr, |∂²Q|≤C. In g's curvature formula, the second derivatives of χQ equal χ∂²Q plus errors bounded by C/T; its first derivatives are O(r). The inverse metric differs from the Euclidean one by O(r²), and the purely quadratic first-derivative Christoffel terms are O(r²). The original hyperbolic metric's second derivative differs from that at the origin by O(r). Consequently in the coordinate frame, uniformly over the entire annulus,
\[
 R(g)=(1-\chi)R_h+\chi R_*+O(r_0)+O(1/T).
\]
This also holds as a sectional curvature estimate on Euclidean unit simple bivectors, and conversion to g-unit bivectors introduces only O(r_0²). The sectional evaluations of the convex interpolation are bounded above by a fixed negative constant −δ (the minimum of the two strict negativity margins); choose T large and r_0 small to preserve negativity. Outside the ball nothing changes. At the origin g has exactly R_*. By continuity there is a smaller closed neighborhood where L_3>0 with uniform margin; Theorem A gives g_3(s,x)<0 there for all sufficiently small s. All metric joins are smooth. Finally the construction keeps |Rm| bounded independently of r_0 at fixed T and R_*; the signed L_3 integral changes by O(r_0^n) by the support-volume estimate, hence it stays strictly positive for small r_0 on the hyperbolic background. QED.

Thus a stronger **pointwise** version of BSP-heat fails even on a genuine closed strictly negatively curved metric, rather than merely a tensor not known to be extendible. This upgrade does not solve the user's global sign test. The pointwise failure does not imply failure of any integrated heat gamma coefficient or of L²-Betti BSP.

## 4. Why proposed global constructions do not yet flip the integral

The unresolved target is a closed NPC n≥7 metric with I_3(g)=∫(-L_3)dV<0; then Theorem A would give G_3(s)<0 for small s, refuting BSP-heat only. We tried the following routes and obtained explicit barriers, not a global counterexample.

**Warped product barrier.** For a smooth positive warping function f on a closed base B and a positive-dimensional fiber F, the mixed sectional curvature of g_B+f²g_F is −Hess_B f(X,X)/f for every unit base direction X. Nonpositivity implies Hess f≥0. Taking the trace and integrating Δ f=0 implies Δ f≡0, hence f constant on a connected closed base. Iterating works for multiplies warped products on a closed base as long as each mixed fiber direction gives this formula. Thus such periodic warping cannot magnify the local bad tensor. Products with all factors of dimensions ≤5 cannot have negative signed integrated L_3: the curvature double forms lie in separate factors, so L_j/j! is the coefficient of degree j in the product of the corresponding polynomials of the factors. In dimensions ≤5 all signed coefficients present, up through j=2, are nonnegative for NPC factors. In particular a six-dimensional NPC manifold times a flat circle has the signed L_3 integral proportional to its signed Euler characteristic, not a way around Hopf.

**Curvature operator shield.** A nonpositive *curvature operator* is stronger than NPC. If −Q=Σ_a λ_a ω_a⊗ω_a with λ_a≥0 by self-adjoint spectral decomposition, its j-th exterior product is a sum of nonnegative multiples of (ω_(a₁)∧...∧ω_(a_j))⊗the same form. Taking its trace gives (-1)^j L_j≥0 pointwise for all j. Strict negative operator yields strict positivity in every available order. Noncompact-type symmetric spaces have such an operator from the Lie bracket formula −Q=<[u,v],[w,x]> on the isotropy algebra with its positive inner product. This excludes all locally symmetric models from Geroch's local curvature mechanism, without proving full finite-time heat positivity for every symmetric space.

**Controlled oscillation barrier.** The Lovelock first variation on a closed manifold, in the normalization above (see [Labbi, Variational Properties of the Gauss–Bonnet Curvatures](https://arxiv.org/abs/math/0406548)), has the form
\[
 \frac{d}{dt}\int L_3(g_t)\,dV_{g_t}=\int\langle T_3(g_t),\dot g_t\rangle_{g_t}dV_{g_t},
\]
where T_3 is an algebraic curvature-cubic tensor (up to convention signs; the bound is unaffected). No derivatives of the variation remain after integration by parts. Along a path of uniformly equivalent metrics with uniformly bounded |Rm|≤K, it follows that
\[
 |\int L_3(g_1)dV_{g_1}-\int L_3(g_0)dV_{g_0}|
 \le C_n K^3 \sup_t\mathrm{Vol}(g_t)\int_0^1\|\dot g_t\|_{\infty,g_t}\,dt .
\]
In n=6 the tensor is identically zero, as it must be. For high-frequency small-amplitude metric perturbations of size O(ε²) and uniformly bounded second derivatives in a fixed atlas, the straight interpolation is uniformly equivalent with uniformly bounded curvature (the interpolation need not be NPC to use the bound). Thus a strictly positive signed global integral cannot be reversed by such perturbations, even if there are many local bad jets. The small implantations of Section 3 fall precisely in this bounded-curvature mechanism.

There is also a flat-jet cancellation at the very first potentially dangerous order. For compactly supported h on a flat coordinate domain (or a periodic perturbation of a flat torus), let g_t=g_flat+t h. The coefficient of t³ in the Lovelock volume form L_3(g_t)dV_{g_t} comes from three linearized curvature 2-forms dω_1 and the remaining n−6 flat coframe factors. Its alternating-index expression is a constant sum of forms dω_1∧dω_1∧dω_1∧dx^{i_7}∧...∧dx^{i_n}, hence each is exact with primitive ω_1∧dω_1∧dω_1∧dx^{...}. Boundary terms vanish under compact support or periodicity. The integrated Taylor coefficient of t³ is zero; the integral is O(t⁴). This is independent of sectional curvature and shows why summing isolated negative cubic linearized jets is not a valid domination proof.

**Solvable and branched-cover routes.** Noncompact negatively curved solvable homogeneous metrics do not automatically descend to compact manifolds; in particular the standard nonunimodular solvable acting groups cannot have uniform lattices. A compact aspherical NPC manifold with a virtually solvable fundamental group is virtually flat, by the flat torus/amenable subgroup results, so diagonal solvable quotients are not a direct source of the desired example. Branching or hyperbolization may produce closed negatively curved manifolds, but requires a quantitatively controlled interpolating metric and signed integral through the smoothing regions. Neither the algebraic local tensor nor an existence theorem for a negatively curved smoothing yields that bound. No such control has been established in this round.

**Status.** The Geroch attack is fully valid as a pointwise obstruction and as a *conditional* global falsification criterion through Theorem A. The construction of a closed metric with negative signed total L_3, even in dimension seven, remains unresolved. It is incorrect to withdraw BSP-heat globally on the basis of the pointwise example; it is incorrect to declare general BSP-heat proved from the surviving models. BSP at infinite time is a separate topological question. The most valuable next geometric test is an NPC deformation with sufficiently large curvature change while retaining a global volume-weighted negative L_3 margin, outside the preceding bounded-oscillation obstruction.

Classical sources: [Patodi 1971, Curvature and the eigenforms of the Laplace operator](https://doi.org/10.4310/jdg/1214429791); [Gilkey–Kirsten–Vassilevich](https://arxiv.org/abs/math-ph/0211020); [Labbi, On Gauss–Bonnet Curvatures](https://arxiv.org/abs/0709.4376); [Geroch 1976](https://doi.org/10.1090/S0002-9939-1976-0390961-8); [Bourguignon–Karcher 1978](https://doi.org/10.24033/asens.1340). All main estimates use these established results or explicit calculations, not new preprints.
