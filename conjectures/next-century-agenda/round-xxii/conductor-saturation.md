# Integral conductor saturation and a prime-to-conductor rigidity theorem

27 December 2026. Original integral linear-algebra and geometric consequences. This proves an exact obstruction for *isogeny-transferred* classes, not nonalgebraicity of the primitive Weil class itself. The latter remains unresolved.

## 1. Exact dichotomy for the actual algebraic order

Use [Round XXI](../round-xxi/conductor-descent.md): fix t∈15Z_{>0} and squarefree d₀, set D=ℓ²d₀ for prime ℓ, X=A_{t,D}, Y=A_{t,d₀}. Its lattice is R⊕sR with s=ℓ√(−d₀), the same principal cross-trace form as Round XX. Let u_i,v_i be the dual integral coframes of the two real rank-four order lattices. Put η=∧(u_i+s v_i)=A_X+sB_X, with saturated integral Weil plane; η_Y similarly. The identity isogeny q:X→Y has degree ℓ⁴, q*θ_Y=ℓθ_X, q*A_Y=A_X, q*B_Y=ℓ B_X, q_*B_X=ℓ³ B_Y. We always use unnormalized θ² degree.

Let n₀ and n_ℓ be the orders of B_Y and B_X respectively in the quotient of integral (2,2) Hodge classes by integral algebraic classes (least positive multipliers, not just some witnesses). Their finiteness follows from the known rational Hodge theorem for abelian fourfolds [Markman 2025](https://arxiv.org/abs/2502.03415), used as external input. Integral pull/push of algebraic cycles gives
\[
 n_\ell\mid \ell n_0,\qquad n_0\mid\ell^3 n_\ell.
\]
Thus for every p≠ℓ their p-adic valuations agree. In particular
\[
 \boxed{\ell\nmid n_0\Longrightarrow n_\ell\in\{n_0,\ell n_0\}.}
\]
The same argument for an arbitrary conductor N yields n_N|N n₀ and n₀|N³ n_N. For d₀=1, the [improved explicit base certificate](gaussian-certificate.md) in this round proves n₀|8. Hence every odd prime conductor has only the two displayed possibilities; for ℓ=2 we get n₂|16, but no such two-value assertion without knowing n₀. In particular if the larger branch occurs for infinitely many odd conductor primes (at fixed t), no single fixed multiplier can work. This is a precise possible refutation of CCNR, not a proof that the larger branch occurs.

There is an exact coefficient formulation. As in Round XXI, the rational degree-four Hodge space splits as the six-dimensional diagonal Lefschetz product subspace plus the rank-two Weil plane. For an integral Hodge class write α=aA_X+bB_X+L; a,b are integers from the all-u and one-v monomials, and L is integral and pure 2u2v. Let g_ℓ≥1 be the gcd of b([Z]) over integral algebraic surfaces (equivalently their signed sums). Complex conjugation on the lattice, (a,b)↦(a,−b), gives an antiholomorphic real involution of X; it sends algebraic surfaces to algebraic surfaces, with no sign change in their codimension-two Poincaré dual (complex codimension even). In cohomology it fixes L,A_X and negates B_X. Subtracting the conjugate of an integral cycle with coefficient g_ℓ gives the actual algebraic class 2g_ℓ B_X. Therefore
\[
 \boxed{g_\ell\mid n_\ell\mid2g_\ell.}
\]
For odd ℓ the question ℓ|n_ℓ is precisely whether **every** algebraic surface has b divisible by ℓ. At ℓ=2 the factor two is essential; existence of an odd b surface does not by itself prove that an odd multiple of B_X is algebraic. This also makes clear why the bounded rational signed degree with multiplier growing like ℓ is not enough.

## 2. Full mod-ℓ nondegeneracy of any primitive B coefficient

The degree-four Hodge decomposition above follows directly from the S4×C2 weight calculation: weight vectors of wedge monomials are trivial on the balanced Hodge torus exactly when zero or ±(1,1,1,1); the six zero-weight monomials are paired products. All divisor classes lie in the real-multiplication subspace, with integral examples
\[
 \delta_r=\sum_{ij}M^{(r)}_{ij}u_i\wedge v_j,
 \qquad M^{(r)}_{ij}=\mathrm{Tr}(r t_0^{i+j}/f_t'(t_0)).
\]
These matrices are symmetric. Their rational products span the diagonal subspace. Integral saturated L need not be an integral sum of these products; the proof below kills this whole rational subspace by integral linear operations and then reduces mod ℓ.

Let U=span u_i, V=span v_i over F_ℓ. Write ω=u_1u_2u_3u_4. Mod ℓ, A_X=ω, B_X=−∑_i (ι_iω)∧v_i, where ι_i contracts the dual i-th horizontal vector; the sign follows from the ordered-slot convention. All omitted higher terms of B_X contain D and vanish mod ℓ. We prove:

**Theorem.** If b is a unit mod ℓ, both linear maps
\[
 h\longmapsto\iota_h\alpha: (U\oplus V)^*\to\Lambda^3(U\oplus V),
 \qquad \lambda\longmapsto\alpha\wedge\lambda:U\oplus V\to\Lambda^5(U\oplus V)
\]
are injective over F_ℓ.

*Contraction, ℓ≠3.* Split h=x+y into horizontal and vertical vectors. The 2u1v term is bι_x B_X+ι_y L. Identify v_i with u_i and alternate: Λ²U⊗V→Λ³U. In this identification each symmetric δ_r maps to zero; by the derivation rule the alternation of ι_y(δ_rδ_{r'}) is zero. The integral linear operation vanishes on the rational Lefschetz space and thus on every integral L. Meanwhile the alternation of ι_x B_X is 3ι_xω up to an immaterial common sign, by applying ι_x to ∑ u_i∧ι_iω=4ω. As 3 and b are units, vanishing forces x=0. The remaining pure 3u component bι_y B_X has independent coefficients ±y_i, forcing y=0.

*Wedge, ℓ≠3.* Split λ=λ_U+λ_V. Look at its 3u2v component, bB_X∧λ_V+L∧λ_U. Identify Λ³U with U* using ω and contract the resulting dual vector into Λ²V after identifying the coordinates. For B_X∧λ_V the trace contraction is ±3λ_V: for every 1-form λ, ∑ ι_i(v_i∧λ)=3λ. For L∧λ_U it vanishes; explicitly for L=δ_Mδ_N the term before contraction is a sum with coefficient M_{ai}N_{bj} of u_a∧u_b∧λ_U∧v_i∧v_j, and the antisymmetric volume tensor contracted in a,i kills symmetric M, or in b,j kills symmetric N. Again this integral linear map kills the saturated rational span. Thus λ_V=0. The pure 4u1v wedge of bB_X with λ_U is injective, forcing λ_U=0.

*The prime 3.* Our actual t is a multiple of 15, so f_t reduces to the separable irreducible quartic x⁴+x−1 over F₃. After unramified scalar extension of Z₃, its four embeddings furnish invertible Vandermonde changes of basis in U and V; the trace matrices diagonalize simultaneously. Thus the rational diagonal Lefschetz space has basis u_i v_i u_j v_j in this basis. Since the change is integral invertible at 3, an integral L in that rational space reduces into the same diagonal subspace (no assumption that unsaturated integral divisor products span it). The new B is the same missing-u/one-v determinant expression up to a nonzero scalar, as the changes of U and V are identical. In the 2u1v component of contraction, every monomial from ι_xB has v-index *different from both* remaining u-indices; every monomial of ι_yL has v-index *one of* the remaining u-indices. They cannot cancel and the first map is injective on x. In the 3u2v wedge component, every monomial from B∧λ_V has a v-index equal to the missing u-index; the L∧λ_U monomials have both v-indices present among u-indices. Again disjoint supports and the B map is injective on λ_V. Finish as above. This proves the theorem for all primes of the actual family, without using finite sampling. The verification script also tests the 3 residue classes of the polynomial trace model at ℓ=3.

## 3. All ℓ-divisible-degree isogeny transfers are blocked; exact projected saturation

Let f:X→T be an isogeny of degree divisible by ℓ, with T any complex abelian fourfold. Its homology map mod ℓ has a nonzero kernel h, because its determinant/index is divisible by ℓ. For any integral Hodge class β on T, α=f*β contracts to zero with h mod ℓ. The theorem implies b(α) is divisible by ℓ.

Similarly, for any isogeny f:T→X of degree divisible by ℓ, the mod-ℓ cohomology pullback in degree one has a nonzero kernel λ. For an integral Hodge class γ on T, α=f_*γ obeys λ∧α=f_*(f*λ∧γ)=0 mod ℓ by the projection formula. Again b(α) is divisible by ℓ. This is valid for pushforward as well as pullback, any isogenous target/source, and arbitrary integral Hodge classes, whether or not the source has maximal quadratic order. It is not confined to the particular vertical deck action of Round XXI.

Let T_ℓ be the subgroup of integral Hodge classes on X generated by all such integral transfers through degree-ℓ-divisible isogenies (pullbacks or pushforwards). Then the exact saturation statement is
\[
 \boxed{b(T_\ell)=\ell\mathbb Z.}
\]
The inclusion proved above is sharp because q*B_Y=ℓ B_X lies in T_ℓ. For the algebraic-transfer subgroup the projection is contained in ℓZ and contains ℓn₀ Z, so equals ℓ Z localized at ℓ whenever ℓ∤n₀ (including all odd ℓ for d₀=1). This is a theorem about the generated transfer subgroup, not its rational saturation, and **not** about all actual intrinsic algebraic cycles. Dividing by the isogeny degree loses precisely the integral content we seek.

### Two source-family corollaries

For d₀=1 the full endomorphism ring of X is R⊕ℓ iR, as proved in Round XX by the transitivity and multiplier-ring argument. Hence i does not act integrally at ℓ. Any degree-prime-to-ℓ isogeny identifies the localized ℓ-integral homology lattices under a rational Hodge isomorphism, and identifies their localized endomorphism rings. Since rational End is the CM field and the unique specified K action transports by that isomorphism (conjugating i to −i would not change integrality), a maximal Gaussian-order source/target cannot be ℓ-locally isogenous via a prime-to-ℓ map. Thus **every integral push or pull from a source/target whose transported i acts integrally at ℓ is blocked**, even without a polarization-similitude assumption. This includes all Gaussian maximal-order cycles used in Round XX.

There is a second defect independent of maximal order. Any rational J-invariant symmetric bilinear form Q on H₁(X,Q) is E_X(·,S·) with S an anti-Rosati rational endomorphism. Because X is simple CM, S=iξ with ξ∈F for d₀=1 (or √−d₀ ξ generally). In the a+s b coordinates,
\[
 Q=\begin{pmatrix}C&0\\0&\ell^2 C\end{pmatrix}
\]
if S=iξ for d₀=1; for general fixed d₀ the analogous ratio is D=ℓ²d₀ with S=s₀ξ, so the ℓ-divisibility conclusion holds, and the exact displayed equality is asserted for d₀=1. Indeed the horizontal term for d₀=1 is Tr(ξaa'/ℓ f'), vertical term ℓ Tr(ξbb'/f'), mixed zero. If Q is ℓ-integral nondegenerate, C is ℓ-integral, hence v_ℓ(det Q)≥8. For d₀=1 equality occurs by S=ℓ i, for which C=T is unimodular. Therefore no Hodge-invariant ℓ-integral unimodular symmetric form exists on this conductor lattice. A degree-prime-to-ℓ isogeny preserves existence of such a form. Thus transfers from any abelian fourfold with such a conductor-free orthogonal lattice are also blocked, even if its K-action is nonmaximal. The integral orthogonal spinor lattices used in one Markman construction (see [van Geemen, spinor map](https://arxiv.org/abs/2205.00483)) motivate this test; an individual geometric construction must satisfy the stated integral hypothesis before applying it. We do not assert it for all recent hyperkähler/Kuga–Satake constructions.

## 4. Consequence for any actual non-transferred algebraic surface

Suppose an irreducible algebraic Z⊂X has b([Z]) a unit mod ℓ. If any nontrivial ℓ-torsion translation stabilizes Z, then the quotient by the order-ℓ subgroup gives an étale isogeny q_h with Z the full preimage of its image as an integral cycle. This contradicts §3. Thus its orbit under **the entire X[ℓ]**, of order ℓ⁸, is free, considerably strengthening the vertical ℓ⁴ statement of Round XXI.

Moreover let ν:Z̃→X be a resolution of the irreducible surface followed by inclusion (over C such a smooth proper resolution exists). Since ν_*1=[Z], the projection formula gives ν_*ν*λ=[Z]∧λ. By wedge injectivity, ν*:H¹(X,F_ℓ)→H¹(Z̃,F_ℓ) is injective. Dually the integral H₁ image surjects onto Λ_X/ℓΛ_X, hence onto every quotient of Λ_X of finite ℓ-power order. The latter follows by Nakayama / finite abelian ℓ-group generation (or quotienting by the image, which has zero mod-ℓ quotient). Any finite étale ℓ-primary isogeny cover of X therefore pulls back to a connected cover of Z̃. This cover is smooth and connected, hence irreducible, and its surjective image is the preimage of Z, so the latter is irreducible too. This is homological primitivity of any hypothetical witness, not an assertion that no such surface exists.

The precise next geometric problem becomes: find an intrinsic codimension-two cycle on the simple conductor lattice whose B coefficient is a unit mod ℓ and whose resolution has ℓ-primitive H₁ image, or prove a new restriction excluding all such cycles. Existing transfer constructions cannot suffice. For odd ℓ, the n₀ versus ℓn₀ dichotomy and the gcd/conjugation argument give the exact integral target; at ℓ=2 the possible factor two remains. No degree lower bound stronger than order ℓ follows from the primitivity statement alone.
