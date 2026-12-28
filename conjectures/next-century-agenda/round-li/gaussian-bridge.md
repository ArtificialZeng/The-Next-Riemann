# Weighted normal-Jacobi bridge: sharp moving-basepoint threshold, cones, and actual scale transport

## 1. Exact Gaussian conjugation and sharp moving-basepoint scale

Use Δ=div∇ (nonpositive), f=|x|²/4 on a smooth Euclidean self-shrinker. Signed stability operator J_sh=−Δ+∇f·∇−S−1/2 with S=|A|² in L²(e^{-f}dV). Multiplication U=e^{-f/2} is unitary to unweighted L², preserving Dirichlet domain at bounded smooth chart. Direct differentiation gives
$$
UJ_{sh}U^{-1}=-\Delta-S-\tfrac12-\tfrac12\Delta f+\tfrac14|\nabla f|^2
=-\Delta-S-\tfrac{n+2}{4}+\frac{|x|^2+|x^\perp|^2}{16}.
$$
Here Δx=−x^⊥/2, Δf=n/2−|x^⊥|²/4, ∇f=x^T/2.

For x=x₀+ry, induced scaled metric g̃, S̃=r²S, c_r=r x₀, multiply conjugated operator by r². It equals −Δ_g̃−S̃+W_r(y), where
$$
W_r=(|c_r+r^2y|^2+|(c_r+r^2y)^\perp|^2)/16-r^2(n+2)/4.
$$
On |y|≤R, ||W_r||∞≤(|c_r|+r²R)²/8+r²(n+2)/4. For bounded Dirichlet chart eigenvalues differ by ≤that quantity by Rayleigh min–max. At real z below both spectra resolvent difference ≤||W_r||∞/(dist(z,specA)dist(z,specB)) by resolvent identity. Compare on the *same* rescaled geometry, not an unrelated limiting metric.

**Theorem 1 (sharp scale).** On the flat shrinker plane through the origin, with moving center x₀ in plane, on a fixed bounded pulled-back probe, the scaled weighted eigensystem approaches the unweighted scaled one precisely when r|x₀|→0 (for eigenvalues and endpoint-separated windows). If rx₀→c≠0 the eigenvalues instead acquire common upward shift |c|²/16. If |rx₀|→∞ they diverge to +∞. Proof on plane x^⊥=0:
$$
W_r=|c_r|^2/16-r^2(n+2)/4+(r^2/8)c_r\cdot y+r^4|y|^2/16.
$$
Uniform potential remainder gives each eigenvalue equal to unweighted eigenvalue plus |c_r|²/16+O(r²(1+|c_r|R)+r⁴R²) for bounded c_r. For diverging centers use lower bound (|c_r|−r²R)²/16−r²(n+2)/4 (eventually positive radius difference). If convergence held while r|x₀| did not tend to zero, choose such a nonzero bounded or divergent subsequence. QED.

For actual smooth C²_loc rescaled shrinker limits with c_r→c, the rescaled equation H̃=−(c_r+r²y)^⊥/2 gives H̃=−c^⊥/2 (translator, not generally minimal). If limit is complete connected embedded minimal and c≠0, then c is tangent at every point. Its constant ambient tangent field integrates globally by bounded speed/completeness; integral curves y+tc show global line splitting. For divergent |c_r|, divide equation by |c_r|, pass to direction subsequence v, deduce v everywhere tangent. Thus complete nonsplitting minimal smooth limits require the full r|x₀|→0; noncompact fixed-shrinker moving centers cannot be silently discarded.

## 2. Static cone boundary: Hardy and the exact spectral transfer is an equivalence

Let closed minimal link M^n⊂S^{n+1}; Euclidean cone C(M) of dimension n+1 is smooth away from vertex, singular at apex unless plane. This section treats a **Friedrichs quadratic form** on the punctured cone, not a globally smooth shrinker. Set B=−Δ_M−S with discrete eigenpairs λ_j,φ_j. The cone Gaussian J_sh on radial components is
$$
-\partial_r^2-\frac n r\partial_r+\frac r2\partial_r+\frac{\lambda_j}{r^2}-\tfrac12
$$
in radial measure r^n e^{-r²/4}dr. Semiboundedness of the compactly supported form is equivalent to min λ_j≥−(n−1)²/4. For λ below that Hardy threshold, substitute u=r^{-(n−1)/2}v(log r) with long supported bump: near zero radial unweighted kinetic+potential =∫(|v′|²+(λ+(n−1)²/4)v²) ds<0. Dilate test annulus toward zero, Gaussian density tends to 1 and Rayleigh diverges −∞ (fixed negative numerator after homogeneous scaling; denominator has extra r²). For λ at or above threshold choose α=−(n−1)/2+√((n−1)²/4+λ). Ground-state substitution u=r^α h cancels inverse-square term:
$$
Q[u]=\int_0^\infty (|h'|^2+(\alpha/2-1/2)|h|^2)r^{n+2\alpha}e^{-r^2/4}dr .
$$
(Integrate cross term on compact support; α(α+n−1)=λ.) Lower bound uniform in j because α≥−(n−1)/2. Radial cutoff near zero converges in transformed form for bounded h: exponent n+2α=1+2ν, ν≥0, and at ν=0 use logarithmic cutoff with vanishing ∫r|h′|². Cutoff at infinity via Gaussian. Thus polynomial eigenfunctions below are in Friedrichs domain. Change variable z=r²/4; the resulting weighted Laguerre operator −z h''−(ν+1−z)h' has polynomial eigenbasis L_k^ν (degree k), weight z^ν e^{-z}; completeness by density of polynomials in this exponential weight. Consequently eigenmodes r^α L_k^ν(r²/4)φ_j have eigenvalues k+(α_j−1)/2, k=0,1,…; no remaining spectrum by tensor separation and complete bases. The spectrum is discrete with finite ranks in bounded windows, since λ_j→∞.

Hence for t>0 the heat trace is
$$
\operatorname{Tr}e^{-t J_{sh}}=\frac{e^{t/2}}{1-e^{-t}}\sum_j e^{-t\alpha_j/2}.
$$
The α↔λ dictionary is injective on the Friedrichs branch, so the complete cone Gaussian spectrum and complete link B spectrum determine each other, via the displayed transform and uniqueness of discrete Laplace transforms (peel off smallest exponent/multiplicity successively). The link normal sphere operator differs from B by constant −n. Thus this static radial construction is **an exact spectral equivalence on its domain**, not an independent parabolic pillar. At constant S, ground λ₀=−S; above Hardy threshold the cone loses semiboundedness. Example Clifford link S=n for link dimensions n=2,…,5, despite perfectly compact regular link. Stable links do not give arbitrary Chern, and a singular cone is not a smooth tangent or flow proof.

Explicit subcritical Clifford calibration n=p+q≥6: λ_ab=n[a(a+p−1)/p+b(b+q−1)/q−1]. λ< n only −n (constant) and 0 (two coordinate spaces, total n+2); λ=n only bidegree(1,1) dimension (p+1)(q+1). For λ=−n, α∈[−2,−1), exactly two negative radial modes k=0,1 and no zero. For λ=0 α=0 and exactly one negative radial mode; λ=n α=1 gives one zero, greater λ positive. Thus cone index n+4, nullity (p+1)(q+1); e.g. n=6, p,q=(1,5) vs (3,3) same S, index10 but nullities12 vs16. Established antecedent: [Huang and Park 2608.11011v1 §2.2 eqs42–48](https://arxiv.org/html/2608.11011v1) gives precisely Simons quadratic-cone spectral eigenvalues/multiplicities (rescaled MCF with opposite operator sign), and one-sided ancient flow cone hypotheses. The separation computation/Hardy condition here is a calibration, not a claim to have invented their cone decomposition. Cannot count static cone spectrum twice as independent elliptic/parabolic predictions.

## 3. Actual nonstationary Clifford-product MCF in the round sphere

Use x=(√s u,√(1−s)v) with unit sphere factors dimensions p,q and n=p+q. The induced metric is s g_p+(1−s)g_q; Δx+n x is its spherical MCF mean-curvature vector, giving s′=2ns−2p. Exact solution s(t)=p/n+(s₀−p/n)e^{2nt}. Choose 0<s₀<p/n; collapse s→0 at T, s∼2p(T−t). Normal shape magnitudes √((1−s)/s),√(s/(1−s)), so |A|²+n=p/s+q/(1−s). Fixed angular harmonics (l,m) have instantaneous normal variation growth rate
$$
\mu_{lm}=(p-l(l+p-1))/s+(q-m(m+q-1))/(1-s).
$$
Linearized normal equation ∂_t w=(Δ+S+n)w on this exact family in fixed angular coordinates. Integrate using s′=2n(s−p/n): writing c=p/n and a=p−l(l+p−1), b=q−m(m+q−1), the propagator multiplier is
$$
\left[\frac{|s-c|/s}{|s_0-c|/s_0}\right]^{a/(2p)}
\left[\frac{|s-c|/(1-s)}{|s_0-c|/(1-s_0)}\right]^{b/(2q)}.
$$
Indeed derivatives of log(|s−c|/s), log(|s−c|/(1−s)) equal 2p/s and 2q/(1−s). Fixed modes l=0 blow up like (T−t)^{-1/2}, l=1 finite nonzero, l≥2 decay. This is normal field amplitude, not fixed-measure Hilbert amplitude: L² unitary normalization to fixed angular measure multiplies by s^{p/4}(1−s)^{q/4}, shifting the exponent by p/4. Dropping evolving density gives wrong temporal spectral transport.

Morse index of instantaneous negative-sign J grows exactly asymptotically I(t)∼(2/q!)(p/s)^{q/2}∼(2/q!)(2(T−t))^{-q/2}. For small s, l≥2 never unstable (dominant negative a/s, b≤q), l=1 unstable only m=0 with multiplicity p+1, l=0 unstable precisely when m(m+q−1)<q+p(1−s)/s. Cutoff m∼√(p/s), summed harmonics through degree M equal binom(M+q,q)+binom(M+q−1,q), asymptotic 2M^q/q!. This proves divergence even on exact symmetric regular-time evolution. It is a separating calibration of actual scale-dependent index vs fixed-mode transport, not singularity classification. Classical harmonic resolution and symmetric flow ODE are antecedents; no global priority claim.
