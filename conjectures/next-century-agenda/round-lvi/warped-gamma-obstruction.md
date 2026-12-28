# All-order integrated heat-gamma obstruction on explicit warped aspherical metrics

These are actual compact aspherical metrics with negative *integrated* small-time coefficients, not merely local jets. They do not have K≤0 or nonpositive curvature operator, and do **not** refute NPC-restricted BSP-heat.

## 1. Heat expansion

Use H_p(t)=Tr_Γ exp(−tΔ_p), B_t(z)=Σ_p H_p(t)z^p=Σ_j γ_j(t)z^j(1+z)^{n−2j}. With Lovelock scalar L_j=2^j tr(Q^j) for the curvature double form Q (sectional entry R_abab), the [Round XVII curvature-gamma theorem](../round-xvii/curvature-gamma.md) gives
$$\gamma_j(t)=(4πt)^{-n/2}\left[t^j I_j(g)/j!+O(t^{j+1})\right],\qquad I_j=\int_M(-1)^j L_j(g)dV.$$
For clarity: the local scalar heat invariant at heat order r has metric-jet weight 2r. A flat line multiplies the degree polynomial by (1+z), preserving the gamma coefficient. Restriction of such scalar invariants from dimension n>2r to n−1 is injective: in normal coordinates the nonzero metric jet factors have order a≥2 and at most a+2≤2a index slots; reflection invariance forces each index to occur an even number of times, so at most 2r distinct indices are needed. Permute an unused index to the flat-line direction. In dimension 2j the j-th coefficient is (−1)^j times the alternating local heat density, whose orders below j vanish and order j is L_j/j! by classical local de Rham index theorem ([Patodi 1971](https://doi.org/10.4310/jdg/1214429791)). Restriction and induction give the displayed leading coefficient and lower-order vanishing. Compactness of a fundamental domain gives uniform remainder after integration. The even top gamma is exactly (−1)^{n/2}χ(M) for all times.

## 2. Exact negative signed integral on warped tori

**Theorem 1.** Let T^{m+1}=S¹×T^m with S¹ length 2π and flat fiber volume V, and metric g=ds²+f(s)²g_flat for smooth positive nonconstant 2π-periodic f. For 1≤2j≤m,
$$I_j(g)=-\frac{V}{2j−1}\frac{m!}{(m−2j)!}\int_0^{2π}f^{m−2j}(f')^{2j} ds<0.$$
If m=2j−1, the critical top integral is zero. Hence every non-top positive-index gamma coefficient is negative for sufficiently small t. In odd dimension every available j≥1 is included. In even dimension the top gamma is identically zero.

Proof: in orthonormal warped frame e_0=∂s,e_a=f^{-1}E_a, A=K_{0a}=−f''/f, B=K_{ab}=−(f'/f)², all off-diagonal entries zero. These follow from ∇_{e_a}e_0=(f'/f)e_a, ∇_{e_0}e_a=0 and the normal correction −(f'/f)δ_ab e_0 to the flat vertical connection. The diagonal double form counts disjoint matchings of coordinate 2-planes in L_j: every unordered matching contributes 2^j j!, and choosing 2j fiber indices first gives α=m!/(m−2j)!; choosing the base and 2j−1 fiber indices gives 2jβ with β=m!/(m−2j+1)!. Thus
$$L_j=αB^j+2jβ AB^{j−1},\quad α=(m−2j+1)β.$$
Multiply by sign and volume to obtain
$$I_j=V\int[α f^{m−2j}(f')^{2j}+2jβ f^{m−2j+1} f''(f')^{2j−2}]ds.$$
Periodicity allows integration by parts using ((f')^{2j−1})'=(2j−1)f''(f')^{2j−2}, producing the coefficient −α/(2j−1). At m=2j−1 only the mixed term remains and its integral is a periodic derivative. Nonconstant f makes the noncritical integrals strict.

For f=2+cos s in dimension three, I_1=−2πV. For f_K=2+cos(Ks), K positive integer, volume is independent of K, and I_j(f_K)=K^{2j} I_j(f_1). Hence leading coefficients diverge negatively even at fixed volume (the small-time threshold may depend on K). On a compact periodic warp, f''<0 somewhere, so the metric is not NPC.

## 3. Stronger obstruction: fixed topology with a persistent positive middle atom

**Theorem 2.** Let Y^m be compact real hyperbolic (m even≥2, curvature −1) and Σ_g a closed oriented surface g≥2. On X=Σ_g×Y^m there exists a smooth metric with I_j<0 simultaneously for all 1≤j<n/2 where n=m+2, while γ_{n/2}(t)=(−1)^{n/2}χ(X)>0 for every t and all lower gamma tend to zero as t→∞. Taking m≡2 mod4 places this in dimension 4k, with χ(X)>0. Its unwarped locally symmetric metric has the same topological large-time profile and strict all-time gamma positivity by the prior real-hyperbolic theorem and product law.

Proof: put a smooth base metric on Σ exactly flat ds²+dθ² on a tubular collar of a simple closed curve, by positive convex interpolation with background metric beyond the collar. In that collar warp the Y fiber by f(s)², f positive identically 1 near endpoints; outside leave product metric. Flat θ contributes zero to the curvature contractions. For s,Y directions the warp has A=−f''/f and B=−(1+f'^2)/f². Write α,β as above and C=Vol(Y)·length(θ)>0. In every j≤m/2,
$$I_j(\mathrm{collar})=C\int[α f^{m−2j}(1+f'^2)^j+2jβ f^{m−2j+1}f''(1+f'^2)^{j−1}]ds.$$
Let P_j(u)=Σ_{l=0}^{j−1} binom(j−1,l)u^{2l+1}/(2l+1); then P_j'=(1+u²)^{j−1}. Integration by parts with f'=0 at endpoints and α=(m−2j+1)β gives the exact identity
$$
I_j(\mathrm{collar})=Cα\int f^{m−2j}\left[1-\sum_{l=1}^j\frac{\binom jl}{2l−1}(f')^{2l}\right]ds.
$$
The coefficient of u^{2l} in (1+u²)^j−2juP_j(u) is binom(j,l)−2j binom(j−1,l−1)/(2l−1)=−binom(j,l)/(2l−1). Choose 0<ε<1/2 and a smooth cutoff η supported in the collar interior, equal 1 on a fixed subinterval. For f_K=1+εη sin(Ks) the warp is uniformly positive and bounded; on the subinterval f_K'=εK cos(Ks), so ∫(f_K')^{2j}≥c_jK^{2j} by complete periods. The constant integral term stays bounded. Thus every lower I_j tends to −∞; outside contribution is independent of K. Choose a single large K. Total volume stays uniformly bounded above and below; scaling to fixed volume multiplies I_j by bounded positive factor (dimension exponent n−2j). Heat expansion proves the simultaneous signs for every sufficiently small t with this fixed smooth metric.

Topological comparison: χ(X)=χ(Σ)χ(Y) and signed χ(Y)>0 by hyperbolic Gauss–Bonnet. Equivalent Hilbert norms on lifted L² de Rham complexes for two metrics on a fixed compact base give identical maximal differential domains and image closures; hence reduced L² cohomology is equivariantly isomorphic with equal von Neumann dimensions. Complete Hodge decomposition identifies them with traces of harmonic projections. On the unwarped symmetric product, each factor has established middle L² concentration ([Olbrich](https://arxiv.org/abs/math/0009039)); Künneth yields only the positive middle atom. It persists on the warped metric. For any fixed t₀>0 dominate heat trace at t≥t₀ by that at t₀; spectral dominated convergence to zero projection and the finite gamma transform yield the limiting claim.

In the archive normalization, scaling g→c²g sends γ_j(t)→γ_j(t/c²), so a negative short-time range can be moved to *any prescribed positive time* by scaling. In j<n/2 the leading negative term tends to −∞ at that fixed time as c→∞. This changes volume; distinguish it from the fixed-volume leading-coefficient divergence above. Finite covers with lifted metric multiply integrated gamma by degree, so propagate the negative signs. These examples do not give any negative integral on K≤0 and cannot alter the original BSP scope.
