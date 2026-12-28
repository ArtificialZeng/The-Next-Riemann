# CSSC: bounded blocks, tight dimension law and quantitative log-tail control

**Unconditional** extension of [Round VII](../round-vii/coefficient-spectral-current.md) to virtually abelian groups and general tight bounded-dimension approximations. No novel nonamenable small-singular-value theorem is claimed.

## 1. Theorem and proof

Let G finitely generated, e∈S finite, r fixed. Suppose finite-dimensional unitary representations σ_i of G have normalized traces converging at every g∈G to τ_G(g). Decompose them into irreducible blocks including multiplicities; let w_i(j) be the proportion of total vector dimension in blocks of dimension j. Assume

$$\lim_{k\to\infty}\sup_i\sum_{j>k}w_i(j)=0.$$

In particular this holds for uniformly bounded irreducible dimensions. Put A_i(X)=Σ_{g∈S} X_g⊗σ_i(g) on full independent complex coefficient space V=(M_r(C))^S. Then the normalized extended log determinants converge in L¹_loc to u(X)=log Δ_{tr_r⊗τ_G}(Σ X_g⊗λ_G(g)). Consequently normalized projective determinant-divisor currents converge to CSSC's canonical current.

Proof: write X_e=tI_r+Y, tr Y=0, using complex coordinates and a bounded product box K in (t,Y,other entries), with a common norm bound M≥1 on A_ρ(t)=tI_D+B and B, all block dimensions D=rj. The block log modulus f=D^{-1}log|det A_ρ| equals D^{-1}Σ_{l≤D}log|t−z_l|, roots |z_l|≤M. The extended value −∞ on zeros is immaterial to integration. Each logarithm has bounded L¹ on the t-disk uniformly in its center z_l, by local integrability and bounded roots. Thus f uniformly L¹(K), independent of D. Its regularization f_η=(2D)^{-1}logdet(A_ρ* A_ρ+ηI) has a uniform upper bound for η≤1, hence the integrated nonnegative defect f_η−f is uniformly O_K(1).

For D>1 put δ=min_l|t−z_l|. Since the product of singular values equals the determinant modulus and every other singular value ≤M, the least singular value is ≥δ^D/M^{D−1}. Therefore

$$
0\le f_\eta-f\le \tfrac12\log(1+\eta M^{2(D-1)}\delta^{-2D})
\le \tfrac12\sum_{l\le D}\log(1+\eta M^{2(D-1)}|t-z_l|^{-2D}).
$$

Integrate each term over the complex t-plane (upper bounds over a bounded disk). The integral of log(1+a|t|^{-2D}) is π² csc(π/D) a^{1/D}, by polar substitution u=|t|²/a^{1/D}, integration by parts, and ∫₀∞(1+u^D)^{-1}du=π csc(π/D)/D. For D=1 the bounded disk integral is O_K(η(1+|logη|)), obtained by separating r²≤η and r²>η. After integrating the other bounded coordinates and summing weights, for each fixed k the entire normalized finite-model defect obeys

$$
\int_K(u_{i,\eta}-u_i)\le C(K,r,k)\eta^{1/(rk)}(1+|\log\eta|)+C(K)\sum_{j>k}w_i(j).
$$

This gives a uniform explicit logarithmic-tail estimate for bounded blocks and a two-scale criterion for tight dimensions. Fix k large then η small; the uniform integral defect tends to zero. For fixed η the group-word trace convergence and uniform operator norm bound imply locally uniform convergence u_{i,η}→u_η by polynomial approximation to log(s+η) on a common compact spectral interval, exactly as VII §2.1. The limit u_η decreases to u; it is psh and not identically −∞ because u(I,0,…)=0. Hence u_η→u in L¹_loc by monotone convergence of a uniform upper bound minus u_η. Triangle inequality proves the theorem. Poincaré–Lelong and distributional dd^c on projective charts give the current statement (homogeneity removes the norm term). QED.

**Corollary.** CSSC holds for every finitely generated virtually abelian G and *every* nested residual normal chain, with no containment of chain terms in an abelian subgroup required. Choose normal abelian H of finite index k (core of any finite-index abelian subgroup). Its image in every finite quotient is abelian normal of index ≤k. A simultaneous eigenvector v for that image in an irreducible quotient representation generates a span of at most k coset-representative translates, since H acts on v by scalars. Irreducibility forces the span to be the whole representation. Every block dimension ≤k; normalized regular traces converge to τ_G by residuality. Apply the theorem. This extends the abelian Fourier result; it does not establish convergence in genuinely unbounded-block families.

## 2. Exact nonabelian dihedral five-coefficient calibration

Take G=⟨a,b | b²=e, bab=a^{-1}⟩, residual normal chain ⟨a^{n_i}⟩ with n_i dividing n_{i+1}, n_i→∞. For scalar A=c+αa+γa^{-1}+βb+δab, Fourier along ⟨a⟩ decomposes into two-dimensional blocks a=diag(z,z^{-1}), b=[[0,1],[1,0]], |z|=1. Specifically the two vectors ∑_l z^{-l}δ_(l,0) and ∑_l z^l δ_(l,1) give this pair. In the finite quotient z^n=1, n blocks even when z=±1 splits further. The block determinant is

$$
D(z)=d_0+d_1(z+z^{-1})+d_2(z^2+z^{-2}),\quad
d_0=c^2+\alpha^2+\gamma^2-\beta^2-\delta^2,\quad
d_1=c(\alpha+\gamma)-\beta\delta,\quad d_2=\alpha\gamma.
$$

Hence det A_n=∏_{z^n=1}D(z) and u=(1/2)∫_T log|D(z)| dz (probability Haar), one-half the Mahler measure of z²D(z). For c=3, α=β=1, γ=δ=0, D=9+3(z+z^{-1})>0 on the circle. Jensen gives u=(1/2)log[(9+3√5)/2]<log3, a non-tropical regime. For c=0, α=2, γ=0, β=δ=1, D=2−z−z^{-1}=−(z−1)²/z, u=0 but every finite determinant vanishes at z=1; the extended pointwise finite potential equals −∞ in this positive full-current example. This does not refute a pseudo-determinant convention omitting zero singular values. It is an exact demonstration that even bounded block current convergence does not imply pointwise convergence. The script independently verifies the determinant factorization via fraction-free integer elimination in the group basis and scalar circulant.

## 3. Quantifier boundary

The criterion is about Plancherel **dimension weights**, not raw counts of irreducible summands. There is no deduction from pointwise rank quantization alone, and no arbitrary coefficient restriction in the conclusion. Compact psh methods of VII and elementary singular-value/determinant identities are antecedents. [December firewall](firewall-operators.md) reviews Kammeyer and moving twists. The explicit integrated tail estimate and extension are mathematical deductions, not an independent priority or publication certificate.

## 4. Sharp identity-direction power (fixed slices, not whole coefficient ambient space)

For a fixed nilpotent Jordan upper shift J_D on C^D, A(t)=tI+J_D sends v=(1,−t,…,(−t)^{D−1}) to (0,…,0,t(−t)^{D−1}). Since ∥v∥≥1, least singular value ≤|t|^D. On |t|≤η^{1/(2D)} the block defect is ≥log 2/(2D) away from t=0, giving integrated lower bound π(log2)/(2D)η^{1/D}. For D>1 the power in §1 for the identity-direction integral cannot be improved on all such fixed slices. D=1 gives order η log(1/η) by direct radial integration. This is not a claim of sharp interpolation exponent on the unrestricted full coefficient space.
