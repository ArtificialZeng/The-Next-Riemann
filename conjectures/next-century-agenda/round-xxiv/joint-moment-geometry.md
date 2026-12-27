# Joint multiplicative moments: prime laws, cumulants and actual cuspidal nonfactorization

**Status:** unconditional consequences of the uniform bounded-weight theorem, conditional on finite-place RP when applying to general cusp forms. Explicit independent examples use classical theta series and Chebotarev. No new flagship: the joint tube is exactly the conjunction of the individual RP assertions.

## 1. Uniform cumulant formula and Gaussian bridge

Let x_p=(log a_1(p),…,log a_k(p)), a bounded vector. Let Y(n)=(log a_1(n),…,log a_k(n)); sample n≤X with probability proportional to exp(u·Y(n)), u∈[0,R]^k. Put H_X(w)=log Z_X(w), with the normalized branch from the theorem. For each fixed nonzero multi-index α,

    κ_α(Y;u)=∂^α H_X(u)=Σ_{p≤X} e^{u·x_p} x_p^α/p+O_α(1),    (2)

uniformly in real u and the allowed local weights, including arrays varying with X. Indeed derivatives of the log partition are precisely cumulants; differentiate the uniformly bounded analytic remainder from the previous manuscript by Cauchy's formula. Higher powers are encoded in the O(1) term, not discarded identically. This yields bounded errors even if there is no asymptotic prime distribution.

For any unit vector v (allowed to depend on X), write T=v·Y, m_X=E_u T, V_X=Var_u T, with V_X=Σ e^{u·x_p}(v·x_p)²/p+O(1). If V_X→∞ then

    sup_t |Pr_u((T−m_X)/√V_X ≤ t)−Φ(t)| = O(V_X^{-1/2}).      (3)

Proof: write b_p=v·x_p uniformly bounded. For |z|≤c small fixed, Taylor expansion of the prime exponentials to quadratic order bounds the remainder by C |z|³ Σ e^{u·x_p} b_p²/p. The analytic O(1) remainder has uniformly bounded derivatives to third order; center and normalize using the **actual** m_X,V_X. Thus at z=is/√V_X the log characteristic is −s²/2+O(|s|³/√V_X) for |s|≤c√V_X. Its real part is ≤−c' s² there (shrink c), using cos y−1≤−c'' y² for bounded small y and the analytic remainder's centered real part O(s²/V_X). Both this log and −s²/2 lie in the same negative-real-part half-plane bound. Integrating the derivative of exp along their segment gives pointwise difference ≤C |s|³ e^{-c'''s²}/√V_X. Classical Esseen smoothing at cutoff c√V_X implies (3), since the normal distribution has bounded density and the error integral ∫₀^T |φ(s)−e^{−s²/2}|ds/s is O(V_X^{-1/2}). This is a quantitative tilted one-dimensional CLT, including arbitrary moving projections, not a joint Sato–Tate theorem.

## 2. What finer prime laws the complex moments actually encode

Set L=loglog X and μ_X=(1/L) Σ_{p≤X} p^{-1} δ_{x_p}; its mass tends to 1. Its support is in a common compact set. For every weak subsequential limit μ, the uniform logarithmic estimate gives locally uniformly on the smaller tube

    H_X(w)/L → ∫(e^{w·x}−1) dμ(x).

Equicontinuity on compact w sets follows from bounded x; weak convergence therefore yields uniform convergence there. Conversely, knowing the local analytic limit determines μ: all nonzero multi-index moments follow by differentiation at zero, total mass is 1, and polynomials are dense in continuous functions on a compact box. Thus the complete logarithmic pressure records prime-law subsequential limits. It does **not** force their existence to be unique or prescribe their values. If the covariance matrix C=∫xxᵀ e^{u·x}dμ exists as the prime-law limit, then Y−E_uY normalized by √L converges to a (possibly degenerate) Gaussian of covariance C by one-dimensional expansion and the Cramér–Wold theorem. More generally (3) applies to projections with diverging variance without assuming any limit.

Arbitrary double-exponential blocks can be sharpened to a concrete nonconvergent pressure example with a(p^m)=4 on alternating prime blocks, 1 on the others, all m≥1. Choose T_j with loglog T_{j+1}≥j² loglog T_j. At the endpoint T_{j+1} the harmonic prime mass before T_j is negligible relative to L; therefore μ_X alternates between δ_log4 and δ_0 along block endpoints. The pressure alternates between 4^w−1 and 0, yet the uniform theorem gives a fixed tube across ALL blocks. The local growth premise alone forces no Sato–Tate law and a fortiori no unique prime-law limit. This explicitly answers the proposed extreme oscillation attack: it defeats a unique pressure limit, not zero-freeness.

## 3. Two actual pairs with identical marginals and different mixed laws

Let L_j be the splitting field of x³−j for j=2,5. These irreducible cubics have Galois group S₃, their discriminants having square class −3. They meet exactly in K=Q(ζ₃): L₂=K(∛2), L₅=K(∛5); the Kummer classes of 2 and 5 are independent modulo cubes by valuations at primes above 2 and 5. Thus their compositum has group G=(C₃×C₃)⋊C₂ of order 18, where C₂ inverts each factor. Equivalently the two S₃ projections have the same parity. For comparison, x³−x−1 is an irreducible cubic by the rational-root test with discriminant −23, hence S₃ splitting field L'. As its quadratic subfield differs from K, L' and L₂ have trivial intersection: a nontrivial common quotient of S₃ is either C₂ or S₃ and would share the quadratic subfield. Their compositum group is S₃×S₃, order 36.

The standard irreducible two-dimensional S₃ representations are odd (complex conjugation a transposition) and induced from nontrivial characters of the quadratic-field subgroup C₃. By the classical Hecke theta-series construction they are actual cuspidal unitary GL₂ weight-one forms, not virtual Euler products. At good primes the trace is 2,−1,0 on identity, 3-cycle, transposition respectively; the clipped prime weight a(p)=max(1,|λ(p)|²) is 4 only on the identity. Both pairs are non-twist-equivalent: Chebotarev gives positive density of primes with different absolute traces, impossible under a unitary twist; central characters of two unitary representations force any twisting character to be unitary.

The exact Frobenius tables are

| Pair | (a₁,a₂)=(4,4) | (4,1) | (1,4) | (1,1) |
|---|---:|---:|---:|---:|
| shared K (x³−2,x³−5) | 1/18 | 2/18 | 2/18 | 13/18 |
| disjoint fields (x³−2,x³−x−1) | 1/36 | 5/36 | 5/36 | 25/36 |

Chebotarev yields the corresponding harmonic prime law by partial summation (only qualitative prime density is needed for this limit); each marginal probability for 4 is 1/6. The exact joint pressure κ(w,v)−1 is

    (4^w−1)/6 + (4^v−1)/6 + c(4^w−1)(4^v−1),

with c=1/18 or 1/36 respectively. Both pairs satisfy Joint-RMDT by the elementary bounded-weight theorem, since finite image is tempered. Their scalar pressures are identical, but mixed pressures differ by (4^w−1)(4^v−1)/36. Thus even actual distinct non-twist-equivalent cusp forms have different joint-statistics behavior not determined by scalar or joint tube existence.

There is no contradiction with ordinary Rankin–Selberg orthogonality: the representations are distinct irreducibles of the compositum group, so by Schur orthogonality the average of the linear trace product is zero in both pairs. The clipped moments are nonlinear. In the shared K pair the raw trace squares product has expectation 2, despite each square having expectation 1 (enumerate the 9 even pairs in the order-18 group; traces on odd coset vanish). These are genuine statistical differences and not counterexamples to linear orthogonality.

## 4. Separate correlations of prime values from common divisibility

Let x_p=(b_{1,p},b_{2,p}) with each b=log a. The additive covariance in (2) at u=0 is Σ b_1 b_2/p+O(1), not the centered covariance of prime marks. Even independent prime marks exhibit positive additive covariance because the same prime divides n. To isolate genuine prime-law association, add ω(n) as an extra coordinate using local weight e at every positive prime power. When μ_X→μ, let m_j=∫x_j dμ and consider Y_j−m_j ω(n). By (2) at u=0,

    Cov(Y_1−m_1ω, Y_2−m_2ω)/loglog X → ∫(x_1−m_1)(x_2−m_2)dμ.

Both S₃ pairs have m_j=log4/6. In the shared-quadratic-field pair this residual covariance is (log4)²/36; in the disjoint pair it is 0. It is precisely the extra correlation not attributable to simultaneous divisibility. This illustrates a useful statistic provided by the moment deformation method, not a new independent conditional rigidity theorem.

## Literature and scope

The two-dimensional dihedral theta-series input is classical (see [Darmon–Harris–Rotger–Venkatesh](https://web.mat.upc.edu/victor.rotger/docs/DHRV.pdf)); Chebotarev for fixed fields is also classical. For non-CM holomorphic GL₂ forms, effective joint Sato–Tate results ([Thorner 2002.10450](https://arxiv.org/abs/2002.10450), recent improvements [2404.06482](https://arxiv.org/abs/2404.06482)) plus mean-value methods already give substantial joint prime-law information; we do not claim that these have been rediscovered through tubes. The moment formula above does not require Sato–Tate, but it cannot generate its law. Higher moment generating functions and mod-Poisson expansions are established paradigms in analytic/probabilistic number theory; no certified priority or claimed automatic full mod-Poisson limiting correction follows from our bounded analytic remainder. No proof of general joint automorphic orthogonality, effective Chebotarev for varying extensions, or generalized Ramanujan itself is claimed.

## 5. Bounded Euler correction need not converge even with unique prime law

A second, stronger scale-profile barrier. Construct extremely separated integer endpoints X_j and assign a(p^m)=2, for every positive m, on primes in the blocks (√X_j,X_j], otherwise 1. Choose X_j inductively so old blocks end before √X_j, loglog X_j≫j², and the periodic mean estimates below hold. Each block has harmonic prime mass log2+o(1) by Mertens (the sharper o(1) follows from partial summation of Σ log p/p=log y+O(1)). The harmonic empirical law at all X tends to δ₀: through j completed or current blocks total marked mass O(j), and loglog X at entry to the jth block grows much faster than j. Thus all loglog-scale limiting pressure is zero.

Fix w>0 and c=2^w−1>0. Before adding block j let g_j(n)=∏_{p in old blocks}(1+c 1_{p|n}), periodic modulo the integer P_j=∏_{p in old blocks}p, with mean E_j=∏_{old}(1+c/p) by the Chinese remainder theorem. Set B_j=max g_j/E_j, finite. Choose ε_j∈(0,1/4) tending to zero with B_j ε_j→0 and then choose X_j large enough so the relative periodic averaging error is o(1) for all y≥X_j^{ε_j}; indeed |Σ_{n≤y}g_j(n)/y−E_j|≤2P_j max g_j/y. Make X_j large enough also that B_j/log X_j→0. Along floor(√X_j), no new prime is selected, and the normalized Z/Euler-factor ratio tends to 1.

At X_j no integer≤X_j has two primes in the new block. The exact identity is

    Z_{X_j}(w)=X_j^{-1} Σ_{n≤X_j}g_j(n)
       + c Σ_{√X_j<p≤X_j} X_j^{-1} Σ_{m≤X_j/p}g_j(m).

For p≤X_j^{1−ε_j}, periodicity evaluates the inner mean at E_j(1+o(1)) uniformly; for the remaining primes the contribution divided by E_j is bounded by c B_j Σ_{p>X_j^{1−ε_j}} 1/p=O(B_j (ε_j+1/log X_j))=o(1). Thus Z_{X_j}(w)/E_j→1+c log2. The Euler normalization for such strongly multiplicative weights on each prime power equals ∏(1+c/p), and the factor from the new block tends to exp(c log2). Consequently

    Z_{X_j}(w)/E_{X_j}(w) → (1+c log2) exp(−c log2) < 1,

where E_X here denotes the full product in the uniform-tube theorem, not E_j for the old blocks. This gives two distinct subsequential normalized constants although the harmonic empirical prime law is unique and the same fixed tube is present. A universal convergent mod-Poisson correction cannot follow from bounded local weights or even just this harmonic prime law. This is an elementary explicit obstruction, not a statement about actual cusp forms; more detailed prime log-scale laws can restore sharper Selberg–Delange asymptotics.
