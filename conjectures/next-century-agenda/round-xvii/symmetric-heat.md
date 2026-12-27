# Finite-time gamma positivity beyond real hyperbolic geometry

Round XVII, 27 December 2026. Original positivity deductions from classical Harish-Chandra Plancherel formulas. Per-unit-volume heat traces are used throughout; multiplying by the volume of a compact locally symmetric quotient changes no signs. We prove all positive finite heat times on SL(3,R)/SO(3), and on complex hyperbolic spaces of complex dimensions 2 through 50. For complex dimensions 2 and 3 we give short analytic proofs; for the entire finite dimension range, a rigorous continuum coefficient certificate (positive Taylor inequalities with an infinite-tail proof) replaces a much longer family of algebraic inequalities. The dimension bound is explicit; general unbounded dimension and all symmetric spaces are not claimed.

## 1. Plancherel conventions and primitive degree multiplicities

For X=G/K a symmetric space of noncompact type, normalize the Riemannian metric by an invariant form on the Lie algebra. Let H(s,z)=Σ_p H_p(s)z^p, with H_p the von Neumann heat trace on p-forms per unit volume. Olbrich [Corollary 2.3, equations (7)–(8)](https://ftp.gwdg.de/pub/misc/EMIS/journals/DMJDMV/vol-07/11.pdf) writes the trace of the p-form Laplacian as the sum over associate classes of cuspidal parabolics P=MAN and discrete-series Levi types ξ of the scalar heat integrals
\[
 \int_{\mathfrak a^*}e^{-s(\|\nu\|^2+\|\rho_g\|^2-\|\Lambda_\xi\|^2)}
                  p_\xi(i\nu)\,d\nu
\]
weighted by dim[(W_ξ⊗Λ^p p_C^*)^{K_M}], where K_M=K∩M and Λ_ξ is the Levi infinitesimal character embedded in the full Cartan. This is Kuga's Casimir formula and Frobenius reciprocity. We may use the equivalent multiplicity of ξ or its dual in the exterior algebra; all the densities below are unchanged on passing to the dual. The [Knapp–Zuckerman root-factor formula, equations (8a,b)](https://math.stonybrook.edu/~aknapp/pdf-files/KZ-PNAS.pdf) and [Knapp–Stein, equation (6.3)](https://math.stonybrook.edu/~aknapp/pdf-files/bargmann.pdf#page=20) specify the factors in the Plancherel density: paired complex roots give polynomial factors, real roots additionally give tanh or coth depending on the parity character. We keep positive measure constants common only within a fixed parabolic class, not across different classes. This is essential in comparisons.

The gamma basis in formal degree n has z^j(1+z)^(n−2j). A change of metric scale merely rescales the positive heat time and the per-volume trace, so does not change the result.

## 2. Complex hyperbolic CH^m: an exact formula for every dimension

Let m≥2 be complex dimension and use holomorphic sectional curvature −4. G=SU(m,1), K=S(U(m)×U(1)). The metric on p is half the trace form in the usual matrix realization (holomorphic sectional curvature −2 for the trace form). Restricted rank one has one proper cuspidal parabolic. With the split A mixing the first and last coordinates, its compact M is the matrices diag(t,B,t) with B∈U(m−1), t² det B=1. Set r=m−1, W=t^(−1) B as representation of M. Then p_C restricts as 1²⊕W⊕W*, since the holomorphic tangent of the ball is the defining U(m) representation tensored by the inverse U(1) factor. The restricted Weyl group swaps the two equal-t endpoints, fixing M, so its normalization is common for all ξ.

Let l=a+b≤r, q=a−b, a,b≥0. Primitive exterior bitensors in Λ^a W⊗Λ^b W* have highest weight w=(1^a,0^(r−l),−1^b) on B and factor t^(−q), and dimension
\[
 d_{ab}=\binom r a\binom r b-\binom r{a-1}\binom r{b-1}.
\]
(Binomials outside their range are zero.) For completeness, contraction W⊗W*→C and its dual invariant bivector form a Lefschetz sl₂ on Λ(W⊕W*); the kernel of contraction in bidegree (a,b) for l≤r is irreducible with the displayed highest weight, by the exterior-power Pieri rule, or by taking the highest weight vector supported on the first a and last b distinct coordinate indices and comparing its Weyl dimension with the displayed surjective-contraction dimension. The sl₂ string extending it has degrees l,l+2,...,2r−l. Consequently its exterior multiplicity polynomial (including the two trivial tangent directions) is
\[
 P_l(z)=(1+z)^2 z^l\sum_{h=0}^{r-l}z^{2h}.
\]
This exhausts Λ(p_C) by the primitive decomposition, with each bitensor string counted once. Distinct listed (a,b) give distinct M highest weights on the quotient by its center, including the top degree.

### 2.1 Casimir and density

In the complex Cartan coordinates summing to zero, let λ>0 be the split spectral parameter, and ρ_M=( (m−2)/2,(m−4)/2,...,(2−m)/2 ). The infinitesimal parameter is
\[
 (-q/2+i\lambda/2,\ w+\rho_M,\ -q/2-i\lambda/2).
\]
The metric normalization gives dual squared length twice the coordinate sum of squares. The compact part contributes q²+2||w+ρ_M||², and the split part contributes λ². Since ||ρ_g||²−2||ρ_M||²=m² and q²+2||w||²+4<w,ρ_M>=2ml−l², the full Laplacian energy equals λ²+(m−l)².

The complex root pairs linking the endpoint coordinates to the middle coordinates give factors λ²+(m+q−2i+2w_i)², i=1,...,r. Relative to the list m+q−2h, h=0,...,m, the two omitted factors are h=a,m−b, whose values are +(m−l),−(m−l). There is one real root linking the outer endpoints. The sign character on exp(iπα∨)=diag(−1,I,−1) is (−1)^q and the restricted rho exponent 2<ρ_a,α>/|α|²=m. Knapp–Zuckerman (8b) therefore gives coth if m+q even, tanh otherwise (the scalar Jacobi c-function |Γ(iλ)/Γ((m+iλ)/2)^2|^{-2} gives the same parity, fixing the scale πλ/2). The compact roots yield the dimension d_ab of the compact Levi representation. Thus, up to one common positive constant c_m and integrating on λ>0 (the ± symmetry is absorbed in c_m), the density is exactly
\[
 \boxed{d_{ab}\lambda\,\tau_{m+q}(\lambda)
 \frac{\prod_{h=0}^{m}[\lambda^2+(m+q-2h)^2]}
      {[\lambda^2+(m-l)^2]^2},}
\]
where τ_even=coth(πλ/2), τ_odd=tanh(πλ/2). The denominator cancels two literal factors because m−l≥1. In particular no artificial poles have been introduced. The factor λ times the polynomial/cancelled denominator has the correct common large-λ leading power 2m−1; no relative formal-degree constants are left unaccounted for between compact M types. For a fully concrete check when m=2, the three characters give j=0,±3 on t, density j=0 proportional to λ³ coth(πλ/2), and density j=±3 proportional to λ(λ²+9) tanh(πλ/2), energies λ²+4 and λ²+1, respectively.

An independent classical formula check is [Roby, Advances in Mathematics 408 (2022), Appendix A, Eq. (70)](https://arxiv.org/abs/2011.14355): with spectral coordinate λ_α=λ/2, b_0=−q/2 and b_(i+1)=w_i, its polynomial roots and tanh/coth factor give precisely the density above, up to the stated overall constants. The relative constants can also be checked by the local Weyl coefficient rather than assumed. On the compact Levi M, the restricted determinant of the standard U(m) representation is t^(-1) and its standard representation restricts to t⊕B. Hence the virtual restrictions include t and the virtual B representation; taking exterior and Schur operations gives W and every listed primitive M type (indeed the characters of M are generated by t and the B representation ring subject to t² det B=1). In the general K-bundle heat trace formula the coefficient of s^(-m) is proportional to rank τ for any finite-dimensional K-representation τ. The continuous density for every M type has the same spectral leading power λ^(2m−1), so its leading coefficient A_σ satisfies Σ_σ dim Hom_M(σ,τ|_M) A_σ=C dim τ. The identity dim τ=Σ_σ dim Hom_M(σ,τ|_M) dim σ and the virtual restriction observation force A_σ=C dim σ on the types in use. This supplies an independent normalization check of the common constant even when a formula is written only up to a type-dependent factor. Any discrete terms and the fixed Casimir shifts do not contribute at this leading order.

By Olbrich's de Rham discrete spectrum result (equal complex rank), the remaining G discrete-series contribution to the p-form trace occurs only in the middle degree p=m, at energy zero; its weight is b_m^(2)>0 by Hirzebruch proportionality to CP^m or the classical complex hyperbolic L² Hodge computation. There is no additional positive discrete-spectrum contribution in the de Rham complex of X. Let K_l(s) be the sum of the scalar heat integrals above for all a+b=l. Then
\[
 H(s,z)=\sum_{l=0}^{m-1}K_l(s)P_l(z)+b_m^{(2)}z^m.
\]

### 2.2 Exact gamma conversion and why it is a positivity problem in one variable

For j≤m−1 the gamma coefficient of P_l is zero for l>j, and otherwise
\[
 [P_l]_{\gamma_j}=(-1)^{j-l}\binom{2m-1-j-l}{j-l}.
\]
Proof: write P_l=(1+z)^2 z^l(1-z^{2(m-l)})/(1-z²). The symmetric geometric sum of degree 2(m−1−l) satisfies the recurrence for the gamma expansion (or use the exact binomial identity for its coefficients): for N≥0, the gamma polynomial of Σ_{h=0}^{N} z^{2h} in formal degree 2N has coefficients (−1)^k binom(2N+1−k,k). For an explicit derivation multiply the geometric sum by (1+z), obtaining Q_(2N+1)=Σ_(k=0)^(2N+1) z^k. The identity Q_v=(1+z)Q_(v−1)−zQ_(v−2) with Q_0=1, Q_1=1+z gives coefficient (−1)^k binom(v−k,k) by Pascal's recurrence. Divide by (1+z) to obtain the stated finite-degree gamma formula. The extra z^l(1+z)^2 merely shifts and fixes the formal degree. The middle gamma G_m is exactly b_m^(2).

Let D_l=Σ_{a+b=l}d_ab=binom(2m−2,l)−binom(2m−2,l−2). Set x_l=l(2m−l), l=0,...,m−1. The nodes are strictly increasing. Since D_l=(2m−1)!(2m−2l)/(l!(2m−l)!), elementary multiplication of x_l−x_h=(l−h)(2m−l−h) proves the identity
\[
 G_j(s)=\frac{(2m-1)!}{(2m-1-2j)!}
       (K_l(s)/D_l)[x_0,\ldots,x_j],
\]
where on the right the indexed values are interpreted as a function on the nodes and brackets denote a divided difference. For j=0 this is direct. Thus the normalized primitive heat weights have the same Newton positivity mechanism as in XVI, but with a different Casimir node set from the de Rham degree itself.

At a fixed λ, take the density at s=0 divided by D_l as values f_l. If the initial divided differences of these values are nonnegative, multiplying by exp(s x_l) preserves this property. Indeed write f(x_l)=Σ_i c_i∏_{h<i}(x_l−x_h) in the Newton basis with c_i≥0. The divided difference of that product times exp(sx) at the initial nodes x_0,...,x_j is 0 for j<i and exp(s·)[x_i,...,x_j] for j≥i, by the divided-difference product rule, or by cancellation of the factors in its explicit barycentric denominator. These are positive for s>0 from the derivative mean value theorem. The actual heat exponent is exp(−s(λ²+m²)) exp(s x_l), with the first factor common positive; finite linear combinations commute with the convergent integrals. It therefore suffices to certify the s=0 **density** inequalities before the Casimir exponential weighting. This is an exact continuum reduction and not a small-heat-time extrapolation.

### 2.3 Two analytic calibrations

**CH².** With j as the torus character exponent on t, the exterior polynomial of the trivial character is (1+z)^2(1+z²), and those of ±3 are z(1+z)^2. Denote the associated heat integrals by C_0 and C_3=C_(−3). Then
\[
 G_0=C_0,\quad G_1=2(C_3-C_0),\quad G_2=b_2^{(2)}.
\]
For λ>0 the nontrivial/scalar density ratio is (1+9/λ²) tanh²(πλ/2)>1: this is equivalent to sinh²(πλ/2)>λ²/9, from sinh x>x. The nontrivial heat energy is smaller by 3. Therefore each gamma coefficient is strictly positive at every positive time, independently of the global quotient.

**CH³.** Put u=λ², h=tanh²(π√u/2). Strip the common positive density λ tanh(πλ/2) and common scalar heat factor e^(−s u). The four types scalar, W or W*, Λ²W or its dual, and adjoint W⊗W* primitive have density factors and shifts:
\[
 \begin{array}{c|c|c}
 \text{type}&\text{density factor}&\text{energy shift}\\
 0&(u+1)^2&9\\
 1&2u(u+16)/h&4\\
 20&(u+25)(u+9)&1\\
 11&3(u+9)^2&1
 \end{array}
\]
(the dimensions of the last two types are 1 and 3). In particular the Γ_1 integrand is −4 C_0+2 C_1, which is positive: u(u+16)/(u+1)^2>h. For u≥1/14 the ratio is at least 1, while for u≤1/14 use h≤π²u/4 and (u+16)/(u+1)²>π²/4. The Γ_2 integrand is 3 C_0−4 C_1+2 C_20+C_11. After factoring e^(−9s), this is
\[
 A-B e^{5s}+C e^{8s},\
 A=3(u+1)^2,\quad B=8u(u+16)\coth^2(\pi\sqrt u/2),\quad C=(u+9)(5u+77).
\]
Put a=π/2. By the positive Taylor series of sinh²,
\[
 u(u+16)\,\mathrm{csch}^2(a\sqrt u)\le
 \frac{u+16}{a^2+a^4 u/3}
 \le \max(16/a^2,3/a^4)<7.
\]
Then A−B+C=696−8u(u+16)csch²>0, and 8C−5B=336u+5544−40u(u+16)csch²>0. Thus the derivative −5B e^(5s)+8C e^(8s) is positive for all s≥0. Γ_2>0 along with Γ_0 and the harmonic Γ_3. These are not product-surface examples; CH² and CH³ are irreducible rank-one spaces with variable sectional curvature across planes.

### 2.4 Rigorous continuum certificate for complex dimensions 2 through 50

The preceding exact reduction allows proof in many more dimensions without numerical quadrature. Define the polynomials, using u=λ²,
\[
 S_l(u)=\sum_{a+b=l}d_{ab}\prod_{\substack{0\le h\le m\\|m+a-b-2h|\ne m-l}}(u+(m+a-b-2h)^2).
\]
Exactly two factors are omitted. Each S_l has integer nonnegative coefficients and degree m−1. Strip from all densities the positive common λ tanh(πλ/2). For m+l even the normalized density is S_l(1+csch²(π√u/2)), otherwise S_l, since q≡l (mod 2). For each j=1,...,m−1 define integer polynomials
\[
 g_j=\sum_{l\le j}(-1)^{j-l}\binom{2m-1-j-l}{j-l} S_l,\quad
 E_j=\sum_{\substack{l\le j\\m+l\text{ even}}}\binom{2m-1-j-l}{j-l}S_l,\quad
 \sigma=(-1)^{m+j}.
\]
The zero-heat-exponential gamma kernel sign is exactly the sign of g_j+σ E_j csch²(π√u/2). Multiply by the positive sinh²(π√u/2). The resulting entire real power series in u has constant term σE_j(0)=0 (in the even parity cases an uncancelled factor u remains). For k≥1 its coefficient, normalized by π^(2k)/(2(2k)!), is
\[
 \sum_{i<k}\frac{(g_j)_i(2k)_{2i}}{(\pi^2)^i}
       +\frac{2\sigma(E_j)_k(2k)!}{(\pi^2)^k},
\]
where (x)_a denotes falling factorial and missing coefficients are zero.

Here is an exact infinite-tail certificate. For each fixed (m,j), let d be the degree of g_j. The script checks (g_j)_d>0, then chooses K≥m+1 for which its positive contribution (g_j)_d(2K)_(2d)/π^(2d) strictly dominates the sum of all negative g_i contributions, using rigorous rational lower/upper bounds. This certifies every k≥K: E_j has degree ≤m−1, so its term is zero there; and the ratio (2k)_(2d)/(2k)_(2i) is strictly increasing in k for each i<d, hence the same strict dominance persists for the actual π. For 1≤k<K, check the entire coefficient by interval rational arithmetic. Use Machin's identity π=16 arctan(1/5)−4 arctan(1/239) with 100 alternating-series terms and the next-term bound to prove
\[
 314159265358979323846264338327950288419716939937510/10^{50}
 <\pi<
 314159265358979323846264338327950288419716939937511/10^{50}.
\]
For a signed summand v/(π²)^i use the upper squared endpoint in the denominator of a nonnegative v and the lower endpoint for negative v. Multiply by a positive common denominator and check integer inequalities. This is interval verification with exact integers, not evaluating floating-point polynomials at a finite grid.

The standalone standard-Python file [ch_certificate.py](ch_certificate.py), also invoked by [verify.py](verify.py), verifies all 2≤m≤50 and all 1≤j<m: 42,193 finite coefficient sign checks, largest tail threshold 56. All finite coefficients are nonnegative and the infinite tail is strictly positive by the preceding argument. Hence the entire series is strictly positive for **every real u>0**, yielding the s=0 density positivity in all these dimensions. Section 2.2 then proves strict positivity for every s>0 after weighting and integrating; the top harmonic gamma and scalar gamma are also strictly positive. Scaling and compact quotient volume preserve the result.

This is a continuum theorem with a finite dimension bound, logically very different from a finite grid test. The unbounded-m coefficient positivity question remains open here. In particular we do not infer all m from the verified finite range.

## 3. The irreducible rank-two space SL(3,R)/SO(3)

This is the five-dimensional, real-rank-two noncompact symmetric space explicitly requested. Take the trace normalization on symmetric trace-free matrices; the tangent representation is the five-dimensional isotropy representation of SO(3). It suffices to prove G_0,G_1,G_2>0 for all s>0. The two types of proper cuspidal parabolic, minimal and maximal (2,1) up to association, are the only ones in the heat Plancherel formula; G itself has no discrete series because its complex rank is 2 whereas K's is 1.

### 3.1 Minimal parabolic

Here M consists of determinant-one diagonal sign matrices, a Klein four group. Denote its three distinct nontrivial characters by χ_1,χ_2,χ_3 with χ_1χ_2χ_3=1. On p_C the diagonal trace-free subspace gives two trivial summands and the three off-diagonal symmetric matrices give these three characters. Therefore exterior powers give for the trivial character polynomial (1+z)^2(1+z³)=(1+z)^5−3z(1+z)^3 and for each nontrivial character z(1+z)^3.

Let A_0(s),A_χ(s) be the scalar minimal-parabolic heat integrals. Spectral parameter ν is trace-zero with real coordinates ν_i. In [Knapp–Stein, (6.3)](https://math.stonybrook.edu/~aknapp/pdf-files/bargmann.pdf#page=20) the three real-root factors have common constants and are |ν_i−ν_j| tanh(π|ν_i−ν_j|/2) for characters even on the indicated diagonal sign and the same factor with coth for odd characters. The trivial character has all even, and any nontrivial character is odd on two of these three signs. All types have the same Casimir energy ||ν||²+2 and the same formal degree factor (the finite M-types have dimension one); use the common Weyl normalization when summing all four characters over the complete parameter plane. Since coth x>tanh x for x>0, A_χ>A_0 for every nontrivial χ and every finite s>0. The minimal contribution to G_0 is A_0, to G_1 is Σ_(χ≠0)(A_χ−A_0)>0, and G_2 gets zero from this stratum.

### 3.2 Maximal parabolic

A=diag(e^t,e^t,e^(−2t)), M≅{B∈GL₂(R):|det B|=1}, embedded as diag(B,(det B)^(-1)). The compact Levi K_M is O(2). A normalizer cannot exchange the eigenspaces of dimensions two and one, so its restricted maximal Weyl factor is trivial; the two associated parabolics are counted once. The p_C representation restricted to the SO(2) rotation subgroup has weights −2,−1,0,1,2: the symmetric traceless block contributes ±2 and the symmetric off-block ±1 with the remaining diagonal fixed direction.

The discrete series of the disconnected M are induced from the holomorphic/antiholomorphic SL₂ discrete series of lowest/highest weights ±k, k≥2 (reflection interchanges the two), as described by Olbrich in Section 5 for this same parabolic. Their K_M restriction contains the distinct two-weight O(2) types ±(k+2j), j≥0, each once. Frobenius reciprocity from SO(2) gives the multiplicity from the positive weight only, not twice; reflection identifies the negative copy. In Λ(p_C), maximal absolute weight is 3. Expanding
\[
 (1+z)\prod_{a=1,2}(1+z w^a)(1+z w^{-a})
\]
shows that weight 2 occurs once in degrees 1,2,3,4 and weight 3 once in degrees 2,3; no higher types occur. Thus the only nonzero scalar heat integrals are D_2,D_3 with multiplication polynomials
\[
 (z+z^3)(1+z)=z(1+z)^3-2z^2(1+z),\qquad z^2(1+z).
\]

For lowest weight k put a=(k−1)/2. The infinitesimal parameter in the full Cartan is (a+iν,−a+iν,−2iν), with compact squared norm 2a², split squared norm 6ν² and ||ρ_g||²=2, hence energy 6ν²+2−2a². The complex paired root contribution to the density is a²+9ν²; the discrete series formal degree is proportional to 2a=k−1 with the same constant for both k=2 and k=3 (induction across the second component of M changes the normalization by the same constant, equivalently evaluate a matrix coefficient of a vector in one of the two inequivalent SL₂ components). The maximal-parabolic density is therefore a positive constant times (k−1)(a²+9ν²) in both cases. For k=3 relative to k=2 it is strictly greater than twice the density, and the energy shift decreases from 3/2 to zero. Consequently D_3(s)>2D_2(s)>0 for every s>0.

Combining the two strata yields the exact formulas
\[
 \boxed{G_0=A_0,\quad
 G_1=\sum_{\chi\ne0}(A_\chi-A_0)+D_2,\quad
 G_2=D_3-2D_2.}
\]
In fact the maximal packet integrates explicitly: for a common C>0,
\[
 D_k(s)=C\sqrt{\frac{\pi}{6s}}(k-1)e^{-s(2-(k-1)^2/2)}
 \left[\frac{3}{4s}+\frac{(k-1)^2}{4}\right],
\]
so
\[
 G_2(s)=2C\sqrt{\frac{\pi}{6s}}\left[\frac{3}{4s}+1
 -e^{-3s/2}\left(\frac{3}{4s}+\frac14\right)\right]>0.
\]
All three are strictly positive for every finite positive s, even though the individual packets need not have nonnegative gamma coefficients. This is a genuine rank-two nonproduct model; in fact D_3's binomial primitive is exactly the leading long-time term while every L² Betti number is zero. Compact quotients inherit the same sign via multiplication by volume. No 2025–26 preprint is used.

## 4. A general symmetric-space large-time structural calibration

For a noncompact-type symmetric space X=G/K of real dimension n, let δ=rank_C G−rank_C K be its fundamental rank, not its real split rank. For δ>0, [Olbrich Proposition 4.1, equations (11)–(14)](https://ftp.gwdg.de/pub/misc/EMIS/journals/DMJDMV/vol-07/11.pdf) identifies precisely the coexact leading zero-energy packets: the fundamental parabolic has split dimension δ, its relevant Levi types Ξ have Casimir energy ||ν||², and their coexact degree multiplicities are binom(δ−1,p−(n−δ)/2) when present. Every other contributing coexact packet has a spectral gap. The polynomial density of each member of Ξ is positive at ν=0. Since only finitely many relevant types occur, summing the coexact and exact partners gives
\[
 H(s,z)=J(s)z^{(n-\delta)/2}(1+z)^\delta+O(e^{-cs})
\]
coefficientwise for some c>0 as s→∞, with J(s) the common positive sum of the fundamental heat integrals and J(s)~C s^(−δ/2)>0 by Gaussian scaling. Thus the leading gamma primitive has a precise index (n−δ)/2 and width δ. For δ=0 only middle harmonic forms survive at zero, so H(s,z)=b_(n/2)^(2) z^(n/2)+O(e^(−cs)). This is an analytic explanation of the **binomial** basis from the underlying Lie-theoretic complexes, more than a formal Euler sign. The other gamma terms are exponentially small with undetermined signs in general: no all-time theorem for an arbitrary higher-rank space follows from the asymptotic. Products of the proved full-time models do satisfy full-time positivity by the BSP product formula.

### Evidence and limitations

The irreducible CH², CH³ and SL₃/SO₃ cases require no interval computations except ordinary finite-dimensional branching and explicit integral inequalities. The continuum certificate covers CH^m for 2≤m≤50, including all time and all λ>0, with an exact finite dimension bound. This proof depends on classical Harish-Chandra/Kuga formulas, as audited above; the general complex hyperbolic m formula is provided to make the unbounded question sharply testable. No general positivity claim is made for Sp₄/U(2) or other irreducible symmetric spaces, since the requested rank-two example is already handled by SL₃/SO₃. None of these results supplies a proof for arbitrary NPC variable metrics.

Classical primary references: [Olbrich 2002](https://arxiv.org/abs/math/0009039), [Knapp–Zuckerman 1976](https://math.stonybrook.edu/~aknapp/pdf-files/KZ-PNAS.pdf), [Knapp–Stein density formula](https://math.stonybrook.edu/~aknapp/pdf-files/bargmann.pdf#page=20), and [Pedon 1999 complex hyperbolic differential-form spectrum](https://doi.org/10.1016/S0393-0440(99)00026-1). The new claims are deductions and coefficient comparisons, not priority claims for these Plancherel formulas.
