# Rational joint-isotypic lattice gluing, local congruences and sharp two-site indices

28 December 2026. Unconditional results on the marked carrier, independent of any claimed open two-continent law. The standard integral-lattice discriminant and order/idempotent theory is credited; the point here is explicit joint spectral index and exact saturation.

## 1. Typed carrier and the correct index

Let L be free Z-module rank N with positive definite integral bilinear form G (Gram in any integral basis, q(v)=vᵀGv). Let M_1,…,M_d commute and be G-self-adjoint integral endomorphisms. The real orthogonal simultaneous joint eigenspaces E_λ exist; λ=(λ_1,…,λ_d) is a tuple of real algebraic integers. Write P_I=Σ_{λ∈I}P_λ for a marked spectral subset. Empirical law μ=(1/N)Σ_λ dim E_λ δ_λ; normalized metric mark (log det G)/N, Hermite mark min_{v≠0}q(v)/det(G)^{1/N}; shell measure T(k;I)=Σ_{q(v)=k}⟨P_Iv,v⟩_G, finite by positivity. These are invariant under integral isometric identification of tuples.

**Do not use the real-eigenline index naively.** For M²=2I on a Q-irreducible quadratic module, each real eigenvalue is irrational, every rational vector in one eigenspace is zero (integral M on a rational nonzero vector would give rational eigenvalue). Hence [L:⊕_λ(L∩E_λ)] is infinite, even for the trace lattice of Q(√2). Instead sum over rational Galois *orbits* of joint eigenvalues.

There exists integer linear separator T=Σc_j M_j distinguishing all distinct joint tuples (avoid the finite union of proper real hyperplanes c·(λ−λ′)=0; an integer vector on a suitably chosen power curve avoids finitely many roots). Thus A=Q[M_1,…,M_d]=Q[T]: over an algebraic closure interpolation expresses each M_j as polynomial in T; uniqueness of the degree-bounded interpolant and Galois invariance give rational coefficients. The algebra is a product of totally real fields K_i=Q[t]/f_i(t), where f_i distinct monic irreducible integer polynomials dividing the squarefree minimal polynomial of T. Accordingly rational spaces V_i=P_i(L⊗Q), P_i central rational orthogonal idempotents, carry multiplicity m_i over K_i. In a simple field block any invariant rational bilinear form is a trace pairing Tr_{K_i/Q}(h_i(u,v)) for a symmetric K_i-bilinear form: for each u,v use nondegenerate field trace to represent the functional a↦G(au,v); symmetry and balance imply K-linear in both slots. Real positivity is precisely total positive definiteness of h_i at each embedding; integrality imposes additional order-module conditions. Neither empirical support nor multiplicity records the integral module or its metric class.

L_i=L∩V_i, primitive in L (if kv∈V_i then v∈V_i). Put D=[L:⊕L_i] finite. Orthogonality and integral basis determinant give exactly
$$
\prod_i\det G_i=D^2\det G,
\qquad \log\det G=\sum_i\log\det G_i-2\log D.
$$
Here G_i restricted Gram in integral basis of L_i. This is the correct rational inter-orbit gluing mark, not the irrational single-eigenvalue splitting.

## 2. Resultant control and local congruence

Let g_i=∏_{j≠i}f_j. The polynomial resultant c_i=Res(f_i,g_i)≠0 lies in the ideal (f_i,g_i) of Z[t] by Sylvester adjugate. Thus integer u_i,v_i satisfy u_i f_i+v_i g_i=c_i (sign convention irrelevant). Evaluated at T, v_i(T)g_i(T)=c_iP_i. Consequently c_i P_i L⊂L_i. With c=lcm_i|c_i|, cL⊂⊕L_i and D≤c^N. More sharply the map L/(⊕L_i)→⊕_i(P_i L/L_i) induced by projections is injective and each component is killed by c_i, hence D divides ∏_i|c_i|^{dim_Q V_i}. In particular only primes dividing pairwise resultants can glue the summands. If f_i pairwise unit resultants, all P_i integral and D=1. This proves a coordinate-free spectral index obstruction using any separating integer combination; bounds can be optimized over separators, not asserted independent of choice.

For rational integer joint sites λ^{(i)}∈Z^d define h_{ij}=gcd_ℓ |λ^{(i)}_ℓ−λ^{(j)}_ℓ| >0 (ℓ ranges over coordinates). For each fixed i and each other site k choose integer Bézout coefficients a_{ikℓ} such that Σℓ a_{ikℓ}(λ^i_ℓ−λ^k_ℓ)=h_{ik}. The integer operator B_ik=Σℓa_{ikℓ}(M_ℓ−λ^k_ℓ I) vanishes on site k and equals h_ik on site i. Therefore product_{k≠i}B_ik=(∏_{k≠i}h_ik)P_i. This sharper **joint gcd resultant substitute** is independent of an arbitrary combining separator. Local gluing across distinct rational sites can occur at a prime p only when some two sites coincide modulo p; if no two sites coincide, all projections are integral over Z_(p). When all h_ik=1, globally split. For G=I_N every integral symmetric idempotent is diagonal 0/1: diagonal identity P_{ii}=Σ_j P_{ij}² forces 0 or1 and no off-diagonals. Thus pairwise jointly primitive differences force literal coordinate splitting in this Euclidean carrier, not merely real diagonalization.

## 3. Sharp two-site index law

**Theorem.** Suppose there are precisely two rational joint sites a,b∈Z^d, actual multiplicity r,s>0. Let h=gcd_ℓ |a_ℓ−b_ℓ|. Then D divides h^{min(r,s)}. In Euclidean G=I_N one also has
$$
\det G_a=\det G_b=D.
$$
Thus h=1 forces coordinate splitting and no gluing. The power bound is sharp for every h≥1 and every r if complementary rank can be chosen up to 4r (including a trivial complement for h=1 separately).

Proof. M_ℓ=b_ℓ I+(a_ℓ−b_ℓ)P_a, so hP_a integral by Bézout, hP_b integral too. Projection P_a induces isomorphism L/(L_a⊕L_b)≅P_aL/L_a: surjectivity tautological, if P_av∈L_a then v−P_av∈L_b. Analogous for b. These quotients inject into h^{-1}L_i/L_i≅(Z/h)^{rank}, proving divisibilities. If L unimodular then P_a L=L_a^*: since L_a primitive, any integral linear functional on L_a extends to L (extend integral basis of primitive sublattice); unimodular G represents extension by v∈L, restriction equals pairing with P_av. Conversely projections pair integrally. Thus |P_aL/L_a|=det G_a, analogously b.

For h≥2 choose primitive integer vector v=(1,v_2,…,v_5) with squared length h using Lagrange four squares on h−1 (zeros allowed). Put P=vvᵀ/h on Z^5. Take a−b=h c with c∈Z^d primitive coordinate vector; M_ℓ=b_ℓ I+c_ℓ vvᵀ integral symmetric, commuting. Rank-one L_a=Zv primitive, det G_a=h hence index h. Direct sum r copies gives D=h^r, s=4r; zero coordinates of v can be removed if desired (s at most 4r), preserving index. h=1 coordinate example D=1. Conversely same sites and multiplicities admit direct coordinate realization with D=1. Thus identical joint empirical laws record neither the gluing index nor the shell marks; this is an exact nonreconstruction on actual Euclidean integer tuples, not a formal model. QED.

## 4. Stabilization and metric variation

Orthogonal direct sums of identical carriers preserve μ, logdet G/N and D^{1/N}, as well as Hermite ratio (minimum unchanged, det normalized identical). Shell current itself is not simply additive at k>0: shell norm is sum across components, so let Z(z)=Σ_v z^{q(v)} with formal variable z, T_I(z)=Σ_v⟨P_Iv,v⟩_G z^{q(v)}. Direct sums obey Z_{L⊕L′}=Z_L Z_L′, T_{I,L⊕L′}=T_{I,L}Z_{L′}+Z_LT_{I,L′}. Thus m copies have T^{(m)}=m T Z^{m−1}, normalized theta-energy response T/(NZ) unchanged, but count series changes and absolute rank changes. Metric scaling G→kG (integer k>0) preserves operators, μ and D, shifts normalized log determinant by log k and multiplies every squared norm and shell energy by k (T_{kG}(z)=kT_G(z^k)). Hermite ratio unchanged. Therefore plain determinant cost of a chosen metric cannot be bounded by empirical spectral law alone; minimization or a specified primitive normalization is necessary.

These exact gluing laws are confined to the typed carrier. The empirical JASR asymptotic concerns generic single irreducible *orbit* laws. In that sector there is just one rational isotypic block and D=1; its real-eigenline index would instead be infinite. Gluing across rational orbits is thus additional arithmetic geometry, not a demonstrated independent JASR converse or packing proposition. See [five-gate audit](five-gate-audit.md).

## 5. Ordinary Gram eigenvalues and even local genera are not metric invariants

Explicit positive integral forms G₀=diag(1,26), G₁=[[17,12],[12,10]] are rationally orthogonally conjugate by U=(1/5)[[3,−4],[4,3]], hence same ordinary matrix eigenvalues {1,26}, trace 27 and determinant26. At every prime p≠5 U∈GL₂(Z_p), gives integral local isometry. At 5 both unimodular with same determinant square class, hence isometric by ordinary odd-prime unimodular form classification; they have same real positivity and integral genus. Yet G₀ minimum1 and G₁ minimum3: q₁≥x²+y² by eigenvalue1; to attain <3 only x²+y²≤2, and axis/diagonal tests give minimum3 at (1,−1). Thus Hermite marked values 1/√26 vs3/√26. Scalar operators (M_j integer multiples of identity) can be appended identically, with the same joint orbit and determinant/genus marks while minima differ. Conversely basis shear of Z² makes Gram I₂ congruent to [[1,t],[t,t²+1]] with diverging ordinary eigenvalue norm. Do not confuse coordinate Gram spectra or condition numbers with basis-invariant lattice geometry.
