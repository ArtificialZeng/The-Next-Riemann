# Pointwise untwisted Pin(2) blindness and exact nonabelian cover marks

## 1. Equivariant sphere rigidity

Let G=Pin(2), acting by left multiplication on the quaternionic representation H. Let W be a sum of real sign representations (the circle acts trivially). Put V=H^a⊕W and A=S^W inside the one-point compactification S^V. Any two based equivariant maps S^V→S^V agreeing on A are equivariantly homotopic relative to A.

If a=0 this is immediate. Otherwise the unit sphere in H^a is a free G-manifold; its quotient is a smooth compact manifold of dimension 4a−2. The principal bundle over a closed triangulation cell is trivial, so lifting a triangulation gives relative free cells in (S^{H^a},S^0) of dimensions ≤4a−1 after suspension. Smash with S^W. Equivalently, take an invariant tubular neighborhood of A, retract to A and arrange the maps to coincide there by homotopy extension; its complement is a compact free G-manifold with boundary, quotient dimension dim V−1. Trivializing over cells of a relative triangulation gives free G-cells G×D^j of dimension index j≤dim V−1. An equivariant homotopy on earlier cells extends over each free cell precisely by filling a map S^j→S^{dim V}, which is possible because π_j(S^{dim V})=0 for j<dim V. This proves the assertion in the native representation universe, without using a complete-universe stabilization.

For a closed spin four-manifold with b₁=b⁺=σ=0, the spin monopole-map finite-dimensional approximation has equal source and target multiplicities of quaternionic spinors (Dirac index −σ/16) and real sign forms (difference b⁺); the restriction to the real part is the standard inclusion, here the identity. This is the classical finite approximation of [Baraglia, §2, pp.5–6](https://arxiv.org/pdf/1907.03949v2), not an assumption about the outcome of the 2026 literature. Use compatible identifications and the standard normalization on the real part. The sphere theorem shows the normalized pointwise untwisted spin Bauer–Furuta class is the identity, already at that stage. In particular this holds for every integral homology four-sphere (unique spin structure). Forgetting Pin(2) gives the corresponding circle statement. Arbitrarily framed maps, family invariants, nontrivial local systems, and smooth disk/cork invariants are not being identified.

## 2. An infinite actual family

Let P be the Poincaré integral homology sphere with binary icosahedral group I*, of order 120. Let Y_r be the connected sum of r≥1 copies of P, remove an open three-ball, and form the smooth five-manifold W_r=Y_r°×D². Let X_r=∂W_r with corners rounded. Y_r° is acyclic, hence W_r is acyclic; the long exact sequence of the pair and integral Poincaré–Lefschetz duality show X_r is an integral homology four-sphere. Its w₂ vanishes since H²(X_r;F₂)=0. The decomposition of the boundary into Y_r°×S¹ and S²×D² kills the S¹ factor by van Kampen, yielding
[
\pi_1(X_r) = *_{i=1}^r I^*, \qquad \pi_1(X_r)\simeq\pi_1(W_r).
]
These groups are pairwise different: if e=#End(I*)≥2, the number of homomorphisms into I* is e^r by the universal property of a free product. Thus no homeomorphism between distinct X_r, even though every untwisted normalized pointwise Pin(2) BF class and intersection form agree. The verifier independently computes e=121 by testing generator images in SL₂(F₅), but e≥2 suffices in the proof. This is not an exotic simply connected sphere construction.

## 3. Exact representation-marked rank recovery

For a complex unitary rank-m representation ρ of the free product G_r, set d₀=dim V^{G_r}, d_i=dim V^{I*_i}. Rank conventions use complex dimensions. Then
[
b_0=d_0,\quad b_1=(r-1)m+d_0-\sum_i d_i,\quad
b_2=2rm-2\sum_i d_i,\quad b_2^+=b_2^-=rm-\sum_i d_i.
]
Proof: degree-one cohomology with this local system depends only on π₁; crossed homomorphisms on a free product are independently specified on the factors. Every finite-group cocycle is principal, by averaging its values and using the cocycle equation. Thus dimension of the cocycle space is Σ(m−d_i), and global coboundaries have dimension m−d₀. This gives b₁. Unitary Poincaré duality gives b₃=b₁ and b₄=b₀; Euler characteristic with a rank-m local system equals 2m. Solving the alternating sum gives b₂. The local system extends over W_r by the π₁ isomorphism. The boundary Hermitian intersection pairing is metabolic: the image L of H²(W_r;V) in H²(X_r;V) has annihilator ker of the boundary connecting map, since the pairing of that connecting map with H²(W_r;V) is perfect by Poincaré–Lefschetz duality; exactness identifies ker with L. Hence b₂⁺=b₂⁻.

For the standard rank-two unitary representation of I*⊂SU(2) on every factor, d_i=d₀=0, giving b₁=2(r−1), b₂=4r, b₂^±=2r. If only t≥1 factors are marked by the standard representation, the others trivial, the same formula with t in place of r yields b₁=2(t−1), b₂=4t. For a finite quotient Q of order D and the regular representation, d₀=1 and d_i=[Q:image(I*_i)]; Shapiro's lemma identifies the dimensions with ordinary ranks on the corresponding D-sheeted cover. In particular the quotient sending every factor identically to I* gives b₁=119(r−1), b₂=238r, b₂^±=119r. This supplies actual nonabelian marked cover data varying on a constant untwisted class, not just a formal equivariant spectrum.

## 4. Sharp limitation of abstract 11/8 stable-map refinements

With even spin intersection form 2k(−E₈)⊕lH, 11/8 predicts l≥3k. The stable Furuta–Mahowald map existence problem in the native representation universe has already been computed by [Hopkins–Lin–Shi–Xu, Theorem 1.21 and Remark 1.18](https://arxiv.org/abs/1812.04052) (Annals 2022). For k≥2 its minimum L(k)=2k+δ(k), where δ=2 for k≡1,2,5,6 mod8; δ=3 for k≡3,4,7; δ=4 for k≡0.

The normalized class β at L(k) satisfies the Euler relation βa_{kH}=a_{L(k)D} (D the real sign representation). Postcompose with the Euler class a_D to obtain a normalized class at L(k)+1 whose entire circle restriction is zero: the sign rep restricted to the circle is trivial, so the Euler map S⁰→S¹ is null. This vanishes in stable cohomotopy, stronger than ordinary Hurewicz or tests factoring through that restriction. For every k≥5, L(k)+1<3k. Consequently even adding the requirement of zero circle restriction to existence of the abstract class cannot give 11/8. These are *abstract stable maps*; there is no claim they are monopole maps of actual smooth manifolds.

The Euler composition appears in [Liu–Qin, 24 Dec 2026, §5 Case 1 and §6](https://arxiv.org/html/2612.40427v1); this section is an explicit comparative synthesis, not a claim of new HLSX calculations. Their claim l≥2k+4 for k≡4 mod8 and resulting low-signature 11/8 cases uses an extra Hurewicz constraint and does not assert full 11/8. Neither this result nor the new marked cover calculation furnishes a second independent open Millennium/century pillar. A stronger architecture must encode actual gauge dynamics or family information, not merely stable existence and ranks.
