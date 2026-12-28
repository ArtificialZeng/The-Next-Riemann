# Relative spherical projections: exact cycle-marked reconstruction and arbitrary-arity obstruction

## 1. Canonical local objects

For an unoriented unit axis u in R^m, let K_u be its pointwise rotation stabilizer in SO(m) (unchanged on replacing u by −u). The subgroup is SO(m−1), a compact form of a spherical subgroup in the complex orthogonal group. In the defining representation the normalized Haar projector is P_u=uu^T: averaging fixes the axis and annihilates its perpendicular (m≥3). For an arbitrary unitary representation the average over K_u is its orthogonal projector onto invariant vectors. For ordered systems of marks define the cycle/word current Tr(P_{i₁}⋯P_{i_k}). No global automorphic period identification is assumed.

## 2. First distinguishing arity can be arbitrarily high

For m≥3 take a cycle graph C_m, assign all edge signs + in one system, and exactly one − in the other. Denote signed symmetric adjacency matrices A_± and choose 0<t<1/2. The matrices G_±=I+tA_± are positive definite, since |x^T A x|≤2||x||² by 2|x_i x_j|≤x_i²+x_j². Realize them as Gram matrices of m unit axes u_i^± in R^m. Every proper marked subsystem is simultaneously conjugate by SO(m): its induced graph is a forest, so root each component and flip axes recursively to erase the sign discrepancy; the equal resulting Gram matrices give an isometry of the spans. The proper span has an unused normal direction on which to adjust determinant, so extend to an orientation-preserving isometry.

This proves equality of all proper-subsystem embedded subgroup-data, in particular all relative Haar projector invariants in *every* representation, not solely the defining trace. But
[
\operatorname{Tr}(P_{u_1}\cdots P_{u_m})=\prod_{i=1}^m \langle u_i,u_{i+1}\rangle=\pm t^m,\qquad u_{m+1}=u_1.
]
The two full marked systems cannot be conjugate. In this uniform-cycle family the threshold t=1/2 is sharp: one switching class has an adjacency eigenvector of eigenvalue −2 (choose alternating signs; it is consistent precisely when cycle sign product equals (−1)^m). Simultaneous semidefiniteness forces t≤1/2, so the supremal gap is 2^{1−m}. Strictly positive configurations approach it. This is all-arity nonreconstruction inside actual compact spherical-subgroup geometry.

At m=3, the sharp universal triple bound for two systems with identical pair data but opposite triple signs is 1/4. Write pair absolute inner products x,y,z. Negative product Gram semidefiniteness implies 1≥x²+y²+z²+2xyz≥3(xyz)^{2/3}+2xyz. Hence xyz≤1/8. Equality occurs at x=y=z=1/2 with opposite triple sign classes (one rank two, one rank three). The strict full-rank supremum is 1/4.

## 3. A rational witness over every completion

In the rational quadratic space x₁²+x₂²+x₃², take
a=(1,0,0), b=(1,1,0), c=(1,1,3), d=(1,−3,1).
Norm squares are 1,2,11,11, with a·b=a·c=a·d=1 and b·c=2, b·d=−2. Corresponding ordered pairs of stabilizer tori are conjugate over Q: adjust axis signs so their dot products agree, form bases [u,v,u×v], and multiply the target basis matrix by the inverse of the source basis matrix. Their identical Gram and determinant signs give a rational SO₃ conjugator. The same equation holds over every completion. Yet the rational orthogonal projectors P_u=uu^T/(u·u) have
[
\operatorname{Tr}(P_aP_bP_c)=1/11,\qquad\operatorname{Tr}(P_aP_bP_d)=−1/11.
]
The determinants of [a,b,c] and [a,b,d] are 3 and 1. Thus the full triples are distinct even with all singleton/pair embedded spherical-subgroup data rationally identical. This is an algebraic local projection obstruction, not a claimed automorphic global-period discrepancy.

## 4. Positive reconstruction theorem: cycle marks exactly suffice

For any finite list of real rank-one orthogonal projectors choose unit vectors and form a support graph with edges where g_ij=⟨u_i,u_j⟩≠0. Pair traces give |g_ij|². A signed Gram matrix lies in a vertex-switching class (changing signs of axes). Choose a spanning forest and switch to make every tree edge positive. For each nontree edge the associated fundamental cycle has sign given by its projector-word trace; tree edges positive imply the cycle sign is exactly the normalized nontree sign. Thus pair traces plus one signed trace on each fundamental cycle recover Gram up to switching. Equal Grams imply simultaneous O(m) conjugacy. If span is proper, determinant adjustment yields SO(m), but full-span orientation is not recovered from traces alone. For complete nonorthogonal support graphs triangles through one fixed vertex suffice. If zeros are allowed, §2 proves that no bounded arity suffices as m grows.

This is a new operational comparison within the proposed relative-marked architecture. It does not disprove BZSV, which explicitly retains the geometry of the marked Hamiltonian spaces, and we have not proved a two-pillar theorem for global relative Langlands. No claim of logical independence or priority over all classical signed-graph reconstruction is made.
