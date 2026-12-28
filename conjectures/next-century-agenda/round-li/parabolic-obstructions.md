# Positive separation, time-scale instability and ambient intersheet capacity

These unconditional examples are statements on actual smooth hypersurfaces/flows or their explicitly described sequences. They are not counterexamples to the higher-dimensional multiplicity-one conjecture. Their purpose is to eliminate inadequate elliptic-to-parabolic transport mechanisms before any new axiom.

## 1. Pointwise-in-time identity and an exact compact saturation

Let J_t=−Δ_t−V_t on a regular hypersurface, V_t=|A_t|²+Ric(ν,ν). In a normal/no-tangential-speed parametrization let w>0 solve ∂_t w=−J_t w (linearized normal separation). For compactly supported smooth φ write ψ=φ/w and integrate the cross term by parts on the fixed time slice. This gives the exact ground-state identity

$$
Q_t(\phi)=\int(|\nabla\phi|^2-V_t\phi^2)
=\int w^2|\nabla(\phi/w)|^2+\int (J_tw/w)\phi^2
=\int w^2|\nabla(\phi/w)|^2-\int (\partial_t\log w)\phi^2.
$$

No derivative of moving volume enters this fixed-time equality. The same proof works with a fixed-time density and weighted Laplacian, with integration by parts against that density. Thus λ₁(J_t)≥−sup_U ∂_t log w, not necessarily ≥0. A positive *stationary* supersolution J_tw≥0 gives nonnegative form. A positive solution not satisfying Dirichlet boundary conditions is not a Dirichlet zero eigenfunction: on any regular bounded domain where w and 1/w remain bounded the Dirichlet Poincaré inequality makes the first term strictly coercive. It is not legitimate to infer λ₁=0 merely from a positive Jacobi field, even with collision of sheets.

**Theorem 1 (compact parabolic saturation).** Actual concentric embedded round sphere flows X_a(t,ω)=R_a(t)ω, R_a(t)=√(a²−2nt), t<a²/(2n), have positive infinitesimal normal separation w_a=∂_a R_a=a/R_a. Distinct radii give disjoint nested spheres up to smaller extinction. Since R′=−n/R, differentiation gives ∂_tw=(n/R_a²)w and spatial Δ_tw=0. Yet J_t=−Δ_{S^n(R_a)}−n/R_a² has lowest eigenvalue −n/R_a² (constants), nullity n+1 (degree one spherical harmonics), all other eigenvalues positive, and index exactly one. Hence the bound in the identity is attained and cannot be replaced by nonnegativity. Multiplying by R_a² still gives negative eigenvalue −n. These are smooth compact actual flows, not hypothetical weak limits.

For a spherical cap of opening angle θ, the hemisphere θ=π/2 has positive coordinate function ω_{n+1} inside and zero on the boundary, solving J_t f=0, so first Dirichlet eigenvalue zero. Strict domain monotonicity gives λ₁>0 below hemisphere and λ₁<0 above it. Indeed extension by zero of the smaller domain ground state into the larger would attain the larger Rayleigh minimum if equality held, contradicting positivity on the connected larger cap. Thus positive parabolic separation does not imply stationary stability even on genuine Dirichlet domains.

Rescale around T=a²/(2n) with τ=−log(T−t), X̃=(T−t)^{-1/2}X. The reference sphere radius √(2n) is stationary. An extinction-time variation of R=√(2n(T−t)) has w_T=n/R and rescaled w̃_T=√(n/2)e^τ. Accordingly ∂_τ log w̃_T=1. The rescaled self-shrinker stability operator is J_sh=−Δ−1 (tangential Gaussian drift zero on this sphere), with bottom −1. The merely rescaled spatial Jacobi (T−t)J_t=−Δ−1/2 has bottom −1/2. Thus even on perfectly regular exact solutions an instantaneous elliptic operator cannot be identified with the rescaled parabolic one without the dilation term. Another direct example: m horizontal planes at distinct heights ε a_j are stationary unrescaled flows; parabolic rescaling about the origin gives offsets εa_j e^{τ/2}. Along ε→0 on fixed bounded τ-intervals, the limit is a plane with weight m, while normalized sheet difference e^{τ/2} solves ∂_τ w=−J_sh w with J_sh w=−w/2, not zero. These are independent flows varying initial geometry, not blowups of a fixed closed initial flow.

## 2. Exact Gaussian ambient extension capacity across sheets

Use probability Gaussian dγ_d=(4π)^{-d/2}e^{-|x|²/4}dx. For ordered planes H_j=R^n×{a_j}, a_1<…<a_m, prescribe constant real traces b_j. Let E(a,b) be inf ∫ |∇U|² dγ_{n+1} among Gaussian H¹ functions with those traces.

**Theorem 2.**

$$
E(a,b)=\frac1{\sqrt{4\pi}}\sum_{j=1}^{m-1}
\frac{(b_{j+1}-b_j)^2}{\int_{a_j}^{a_{j+1}} e^{s^2/4}\,ds}.
$$

Proof: discard tangential-gradient terms. On almost every normal line, Sobolev slicing and fixed trace give b_{j+1}−b_j=∫_{a_j}^{a_{j+1}}∂_sU ds. Weighted Cauchy gives squared difference bounded by the product of ∫|∂_sU|²e^{-s²/4}ds and ∫e^{s²/4}ds. Integrate tangential Gaussian of mass one, sum over disjoint segments. Attain bound using 1D U constant outside outermost planes, piecewise absolutely continuous with derivative (b_{j+1}−b_j)e^{s²/4}/∫e^{u²/4}du on each interval. It is bounded and finite energy, hence Gaussian H¹. QED.

For a two-plane symmetric pair a=±δ/2 and b=±1, E=4/(√(4π)∫_{−δ/2}^{δ/2}e^{s²/4}ds)∼2/(√π δ). Meanwhile on identical intrinsic Dirichlet boxes D, all unweighted marked Jacobi traces (with fixed tangential marks, curvature contractions or fixed orientation labels) coincide for different δ: ordinary Jacobi operator on each is −Δ_D, independent of height. Even using the tangential Gaussian drift and fixed Hessian potential does not change any block trace, because translating the plane normally multiplies the restricted density by a positive constant and leaves tangential drift identical. Weighted total area can detect the centered symmetric pair through the factor e^{-δ²/16}; it cannot be claimed that *every* geometric observable is blind. The assertion of nonreconstruction concerns the specified trace data and unweighted mass. Retaining ambient position marks would recover distance; then a real global dynamical bound is still needed.

Thus the ambient cross-sheet energy diverges at exactly inverse separation while the intrinsic spectral blocks are unaltered. This is a sharp geometric reason for including ambient cross-sheet couplings, not a refutation of MCF multiplicity one. In particular the [Sun–Wang–Xue December 10 manuscript](https://arxiv.org/html/2612.16874v1) already uses orientation-marked extension energy and weighted heat evolution. Our exact plane formula calibrates that mechanism; it is not a novel substitute proof of their theorem.

## 3. Ward identities for sphere and shrinker symmetry modes

For a compact two-sided minimal hypersurface Σ⊂S^{n+1}, J=−Δ−(S+n). Test constants to obtain λ₁≤−n<0. For a closed self-shrinker Euclidean, weighted reference density e^{-|x|²/4}, J_sh=−Δ_f−(S+1/2). Test constants gives λ₁≤−1/2. Normal translations ⟨v,ν⟩ obey J_sh⟨v,ν⟩=−(1/2)⟨v,ν⟩; scalar mean curvature H obeys J_sh H=−H. These identities follow by differentiating the shrinker stationarity equation under translations and dilation, or the normal first variation. On a closed hypersurface, normal translation functions span dimension n+1, since a constant nonzero vector everywhere tangent would integrate a straight line in a compact set; dilation mode H≠0 since an everywhere minimal closed Euclidean hypersurface is impossible (integrate Δ|x|²=2n). Distinct eigenvalues separate them. Thus the full weighted normal index at least n+2; this does not mean every corresponding entropy variation is unstable after optimizing center and scale. Exclude the symmetry directions only with an explicit quotient and compatible operator restriction. Rotational Killing normal components give zero modes on the sphere and shrinker. Sections on bounded Dirichlet domains need not satisfy boundary conditions; do not subtract global symmetry counts blindly from local index.

## 4. Grim-reaper weighted/unweighted sign reversal in the same compact domains

Use arclength s and actual planar translator
X(s,t)=(arcsin(tanh s), log cosh s+t).
Tangent (sech s,tanh s), normal (−tanh s,sech s), curvature κ=sech s; the normal component of vertical translation equals κ, so this is a genuine MCF translator. Product with R^{n−1} gives embedded Euclidean hypersurface for any n, flat intrinsic metric ds²+dy², S=sech²s.

**Theorem 3.** The ordinary (instantaneous) Jacobi operator is J₀=−∂²_s−Δ_y−sech²s. On the line it has exactly one negative eigenvalue −ν², ν=(√5−1)/2. The translator-stationary weighted operator J_T=−∂²_s−tanh s∂_s−Δ_y−sech²s in density cosh s dsdy has bottom zero and is strictly positive on every bounded connected Dirichlet domain. There exist the *same smooth bounded probe domains* on which λ₁(J₀)<0<λ₁(J_T).

Proof. v=sech^ν s satisfies v″/v=ν²−ν(ν+1)sech²s, ν(ν+1)=1. Thus J₀v=−ν²v on the line. More explicitly A=∂+ν tanh, J₀+ν²=A* A, partner A A*=−∂²+ν²+ν(1−ν)sech²≥ν². Non-ground negative eigenfunction would map under A to a forbidden partner eigenvalue, proving uniqueness (any negative spectrum is discrete since decaying potential is relatively compact). Product gives corresponding transverse band. The weight is e^{vertical height}, dropping constant e^t. Vertical normal field w=sech s satisfies J_T w=0 by differentiation. Ground-state identity in weighted measure gives ∫cosh s w²|∇(φ/w)|²≥0; bounded-domain Dirichlet positivity strict by Poincaré as w positive on the closure. On the line w is weighted L²; multiplication by cosh^{1/2}s conjugates J_T to −∂²_s−Δ_y+1/4−(3/4)sech²s. Tensor with broad transverse bumps gives bottom zero for all n.

An explicit rational strict test avoids numerical assertion: set z=tanh s, a=49/50, φ(s)=1−(z/a)^4 on |z|≤a, zero elsewhere. Then

$$
Q_0(\phi)=\int_{-a}^a[(1-z^2)\phi_z^2-\phi^2]dz
=\frac{32}{a}(\tfrac17-a^2/9)-2a(1-\tfrac25+\tfrac19)
=-\frac{82384}{385875}<0.
$$

Also ||φ||²≤2a/(1−a²)=4900/99. Tensor with one-dimensional tents max(1−|y|/R,0) in each transverse variable; each adds kinetic Rayleigh ratio 3/R². At R=30n, Q₀/||φ||²+3(n−1)/R²<0 using the displayed upper bound on norm. For all n this follows 3(n−1)/900n²≤1/300< (82384/385875)(99/4900). Choose a smooth bounded connected domain containing this compact support, use H¹ density. Same domain positive weighted J_T. QED.

Classical translator stability theory (e.g. [Impera–Rimoldi 1410.1139](https://arxiv.org/abs/1410.1139) §2 and [Hoffman–Ilmanen–Martín–White notes](https://www.ugr.es/~fmartin/dvi/notes-tr.pdf)) is credited. The explicit common-domain sign-reversal certificate, not weighted stability itself, calibrates the necessity of retaining the correct drift. None of these examples breaks a properly typed weighted law or proves multiplicity one.

## 5. Dynamic warped obstruction: identical full spatial snapshot, opposite spectral motion

**Theorem 4.** Fix dimension n and flat unit N=T^n. On the same compact manifold S¹×N, consider positive warps
$$
f_k^\pm(s)=1+\tfrac14\sin s\ \pm\ \frac{\sin ks-\frac12\sin 2ks}{8k^2},\qquad
g_k^\pm=ds^2+(f_k^\pm)^2 g_N.
$$
Uniformly k≥1, f≥9/16, |f′|≤1/2, |f″|≤5/8, so all sectional curvatures bounded by a fixed constant (radial −f″/f, tangent −(f′/f)^2). At s=0, f=1,f′=1/4,f″=0, hence initial induced metric, full second fundamental form, mean curvature, entire ambient curvature tensor, J=−Δ_N−n/16 and all typed spatial marked currents of these data coincide. Actual closed MCF slices follow s′=−n f′(s)/f(s), s(0)=0. The first instantaneous Jacobi eigenvalue is
$$
\lambda_0(s)=n f''/f-n(f'/f)^2
$$
because J(s)=f^{-2}(-Δ_N)+λ₀(s) and constants minimize kinetic energy. Since f'''(0)=−1/4±3k/8,
$$
\lambda'_0(0)=n^2(7/128\mp 3k/32).
$$
Opposite signs and derivative gap 3n²k/16→∞, despite identical complete indicated initial geometry and uniform ambient sectional-curvature control.

Stronger: at t_k=2π/(nk)→0, λ₀^+(t_k)→n/16, λ₀^−(t_k)→−3n/16. Proof: uniform f,f′,f″ bounds imply uniform ODE velocity and acceleration; s(t)=−nt/4+O_n(t²), hence ks(t_k)=−π/2+O_n(k^{-1}), f→1,f′→1/4, f″→±1/8 by explicit formulas. Substitute. This establishes failure of **any uniform-in-k time modulus** based solely on this initial spatial snapshot and a curvature upper bound, not just derivative control.

One can use a smooth scalar spectral test χ equal to identity near the isolated ground level and supported away from the rest of the spectrum (choose N flat torus of sufficiently small common radius, if needed). Its ground trace therefore has the same spectral derivative difference. A sharp window ending exactly at initial λ₀ also splits rank one vs zero immediately, but the smooth test avoids that endpoint artifact. Normal derivatives of ambient curvature or time-history information are indispensable in such an arbitrary-ambient statement. This is beyond Round L's static warped obstruction, where initial Jacobi spectra themselves differed. It does not refute a law solely in flat Euclidean ambient or one retaining the requisite derivatives/history. QED.
