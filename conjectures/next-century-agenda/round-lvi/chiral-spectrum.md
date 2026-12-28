# Exact middle-chirality spectral theorem and compact-dual atlas

Use the archived BSP normalization: trace per fundamental domain, not divided by volume. Let M be closed oriented of dimension n=4k, m=2k. On the lift write H_p(t)=Tr_Γ(e^{-tΔ_p}), P_±=(I±*)/2 in middle degree and H_m^±=Tr_Γ(P_±e^{-tΔ_m}). The star changes sign under orientation reversal.

**Theorem 1 (all positive energies are chirality-blind).** If μ_m^± are the two locally finite von Neumann spectral measures then
$$\mu_m^+-\mu_m^-=\operatorname{sign}(M)\,\delta_0,\qquad H_m^\pm(t)=\tfrac12(H_m(t)\pm\operatorname{sign}(M)).$$
The same identity holds after inserting any bounded Borel function supported at positive energy with finite trace: the two traces agree exactly.

Proof: on the harmonic complement the bounded operator J=P_exact−P_coexact has square identity. These projections are the spectral-calculus versions of dd*Δ^{-1} and d*dΔ^{-1}, not assumptions of bounded Δ^{-1}. The Hodge star interchanges them (closed exact/coexact subspaces, by the polar decomposition), so J\circ\star = −\star\circ J (with star the Hodge operator), while J is self-adjoint and commutes with Δ. It implements a Γ-equivariant unitary equivalence of the two positive-energy chiral spectral sectors. The zero-atom difference is the L² signature, the ordinary signature by Atiyah's L²-index theorem. This proves the identity as locally finite measures. Non-middle forms are paired by chirality between different degrees with zero trace on each paired-degree block. For τ=i^{p(p−1)+2k}* and D=d+d*, τD=−Dτ and D²=Δ, so Tr_Γ(τ e^{-tD²})=sign(M) at every t. The Euler supertrace separately counts χ(M).

A flat rank-r unitary twist is globally parallel-trivial on the simply connected lift. Its Laplacian kernel equals the untwisted kernel tensored with identity; the twisted Γ-action changes off-diagonal equivariance but not the diagonal trace over a fundamental domain. Every above measure and heat trace is multiplied by r. This applies to any finite-dimensional representation (not only irreducible).

## 2. Exact chiral gamma coefficients

Expand B_t(z)=Σ_p H_p(t)z^p=Σ_j γ_j(t)z^j(1+z)^{n−2j}, and define the reciprocal half-weighted polynomials
$$B_t^\pm=\tfrac12(B_t\pm\sigma z^m),\qquad \sigma=\operatorname{sign}(M).$$
The middle coefficient is exactly H_m^±, and all others are half the original. This is a bookkeeping split, not a new grading on each individual degree. Evaluating at −1 gives γ_m(t)=χ(M) (m even); uniqueness of the reciprocal expansion gives
$$\gamma_j^\pm(t)=\gamma_j(t)/2\ (j<m),\quad
\gamma_m^\pm(t)=(\chi\pm\sigma)/2.$$
Also as spectral measures, the top coefficients are (χ±σ)δ_0/2; the lower coefficients are each half of the original. Thus chiral positivity is exactly ordinary lower BSP positivity AND the numerical inequality χ≥|σ|. This inequality is not a second new independent conjectural endpoint for a Singer extension: Singer gives b_m^{(2)}=χ, and Atiyah gives b_m^{(2),+}−b_m^{(2),−}=σ, hence χ±σ=2 b_m^{(2),±}≥0.

Conversely BSP positivity alone does not yield this inequality by algebra alone. In a formal 4D reciprocal harmonic packet B=z(1+z)^2+z², γ=(0,1,1), χ=1 and b_2=3; choosing b_2^+=3,b_2^−=0 has σ=3>χ. Such a packet is an algebraic obstruction to an implication from positivity/Poincaré equalities, **not** a realization by an aspherical manifold or a counterexample to its topological conjectures.

## 3. Compact dual and orientation separation

Classical [Olbrich, Theorem 1.1(a) and Prop. 1.2](https://arxiv.org/pdf/math/0009039) gives the middle harmonic density χ(X_d)/vol(X_d) at equal rank, where X_d is the compact dual with matched metric. Compact-dual tangent curvature reversal R→−R leaves the top Euler and Hirzebruch L densities unchanged in real dimension 4k (they are homogeneous of degree 2k in curvature). Thus for M=Γ\X, oriented via dual tangent orientation, σ(M)/vol(M)=σ(X_d)/vol(X_d). The cohomology rings of the projective spaces are Z[u]/(u^{a+1}) in generator degrees 2,4,8 for complex, quaternionic, Cayley. Euler counts generators, signature is +1 when middle power exists and squares to the top generator, otherwise zero. For the sphere, middle cohomology is zero.

| X | compact dual | χ(X_d) | σ(X_d) | σ(M)/χ(M) |
|---|---|---:|---:|---:|
| RH⁴ | S⁴ | 2 | 0 | 0 |
| CH^{2a} | CP^{2a} | 2a+1 | 1 | 1/(2a+1) |
| HH^a, a even | HP^a | a+1 | 1 | 1/(a+1) |
| HH^a, a odd | HP^a | a+1 | 0 | 0 |
| OH² | OP² | 3 | 1 | 1/3 |

In particular CH², HH², OH² have ratio 1/3, but **not** general CH^{2a}; HH⁴ has ratio 1/5. All these quotients exist for cocompact torsion-free lattices in the indicated spaces; the identities hold for any such quotient. Under reversal the scalar heat trace in every degree, its entire spectral measure, and every γ are unchanged, while σ flips. On real hyperbolic 4k the pointwise L density vanishes: constant-curvature curvature matrix Ω_ij=κ e_i∧e_j gives Ω²=0 by repeated wedge factors, hence every positive Pontryagin form vanishes. Thus the compact-dual zero is also a pointwise statement.

All-time chiral formulas in the table are H_m^±(t)=½(H_m(t)±χ times the displayed ratio). Combined with the proved unsigned all-time heat models in XVI–XVIII and L this gives strict γ_j^±>0 on RH⁴, CH², HH², OH²; on CH^{2a} for 2a≤50, and HH³, HH⁴, HH⁵ (as covered by those proofs). Beyond those scalar-positive models no new all-time scalar positivity is asserted. In the nonzero-signature families the normalized absolute middle bias |σ|/H_m(t) increases strictly from 0 to |σ|/χ: the positive-energy spectral measure is nonzero, H_m(t) strictly decreases by spectral calculus, goes to b_m^{(2)}=χ, and diverges like a positive t^{-n/2} at zero.

## 4. Exact products and finite covers

B_{X×Y,t}=B_{X,t}B_{Y,t} for product metric, because Δ on each bidegree is Δ_X⊗I+I⊗Δ_Y, and trace per product fundamental domain multiplies. Hence gamma vectors convolve, with terminal zeros in odd-dimension cases. Ordinary heat positivity is preserved. The signature of a product of 4k factors multiplies; if some factor dimension not divisible by four, total signature (when defined) vanishes by Hirzebruch L-class product plus degree restriction. Products of the listed 4k rank-one families have harmonic signature ratio absolute value at most 3^{-r} for r factors, equality for χ/|σ|=3 in each. When both factors are 4k-dimensional, the marked polynomial itself satisfies B^+_{XY}=B^+_XB^+_Y+B^-_XB^-_Y and B^-_{XY}=B^+_XB^-_Y+B^-_XB^+_Y, by expanding and using σ_Xσ_Y. These are exact all-time identities; the top chiral gamma coefficients multiply according to the same two-by-two law. Odd-dimensional factors need not have any nonzero eta or torsion; those secondary invariants require own definitions and hypotheses.

Finite oriented covering of degree d scales all the Γ-traces, χ, σ and gamma coefficients by d because the heat kernel diagonal is deck-invariant, fundamental domain expands by d, and signatures multiply (L-class integral). This is not a statement about ordinary finite-quotient heat kernels at moving t. The next section supplies the free finite character boundary.

For a regular free finite cover X→M, deck H, equivariant signature supertrace Tr(h τ e^{-tD²}) is constant by oddness and cyclicity, and if h≠1 its short-time limit is zero by nonzero displacement and off-diagonal heat asymptotics. At h=1 it equals |H|σ(M). Thus the signature index virtual H-character is σ(M) times the regular representation. Every irreducible multiplicity is σ(M) dim ρ; characters cannot supply a new independent degree-zero index. This finite result is also the discrete counterpart of the full class orbital vanishing theorem in orbital-cutoffs.md.

## 5. Packet and positivity limitations

Round L's SL4(R)/SO4 minimal split-parabolic packet has dimension nine, **split rank three**, not a 4k-dimensional chiral model. The negative γ₂=-2γ₁ lies strictly below any middle signature correction and cannot be repaired: multiply the packet by a flat 3-torus heat polynomial h(t)(1+z)^3 to obtain formal degree twelve and the same lower gamma coefficient times h(t)>0, with signed top atom zero. It remains a packetwise failure, not a proof of a total negative heat coefficient.

Cumulative signed spectral positivity does not automatically multiply. The exact measure μ=δ_0−δ_1+δ_2 has nonnegative cumulative mass, but μ*μ has cumulative −1 on [1,2). Shifting support positive avoids any issue about a harmonic atom. The Laplace transform 1−e^{-t}+e^{-2t} is positive and hence its square is positive. Automatic product inheritance is heat positivity or positive heat mixtures, not cumulative positivity. No actual geometric measure with these three atoms is asserted.
