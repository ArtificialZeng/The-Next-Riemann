# A flat higher-index heat current lost by scalar heat and finite quotients

## 1. Exact marked signature-superconnection calibration

Fix d=2m (m even for the requested 4k signature domain), M=(R/2πZ)^d with oriented coordinates, Γ_group=Z^d. The dual torus θ∈R^d/Z^d parametrizes unitary characters and C*_rΓ=C(T^d). Use periodic forms in a θ-cube with transition θ→θ+a by multiplication e^{−ia·x}. On exterior forms c_j=i(ε_j−ι_j), so the c_j are Hermitian Clifford generators with c_j c_k+c_k c_j=2δ_jk. The chirality Γ_c=(−i)^m c_1···c_d acts on p-forms as i^{m+p(p−1)}*, by the exterior sign rule. It is the signature grading, not parity. Set D_θ=Σ c_j(−i∂_j+θ_j) and A_t=d_θ+√t D_θ, a superconnection on the Bloch family.

**Theorem 1.** The degree-marked normalized top component is
$$
(2πi)^{-m}\mathrm{Tr}(z^{\deg} Γ_c e^{-A_t^2})_{[d]}
=(-1)^m2^{-m}(1+z)^d g_t(θ)\,dθ_1\cdots dθ_d,\qquad
g_t(θ)=(t/π)^m\sum_{n∈Z^d}e^{-t|n+θ|²}.
$$
Every lower supertrace component vanishes. At z=1 this is the genuine signature family Chern character, with integral (−1)^m2^m. Under orientation reversal it changes sign, although all ordinary Hodge heat traces on the same lift, at every t, are unchanged and the scalar signature vanishes identically.

Proof: on Fourier block n the curvature is t|n+θ|²+√t C, C=Σ dθ_j⊗c_j, using the graded product (α⊗A)(β⊗B)=(-1)^{|A||β|}(α∧β)⊗AB. Each proper set I of Clifford indices in Γ_c c_I leaves a nonempty complement of indices toggling exterior occupancy bits, hence has zero degree-weighted diagonal trace. With d=2m, C^d=d!(-1)^m dvolθ⊗c_1···c_d, c_1···c_d=i^m Γ_c and Tr(z^{deg})=(1+z)^d. Insert this in the exponential and sum absolutely. The lower components vanish by the complement argument. Integrating g_t on the dual cube tiles R^d, giving 1. At z=1 the usual families superconnection theorem identifies the class with the index Chern character ([Bismut 1986](https://www.imo.universite-paris-saclay.fr/~jean-michel.bismut/Bismut/1986b.pdf)); alternatively near θ=0 all n≠0 Fourier blocks are uniformly invertible, while the n=0 block is the ordinary Bott Clifford symbol with exterior-module multiplicity 2^m. Thus this index class is nonzero, with normalization exp(−curvature) as displayed. The ordinary spin index would lack that multiplicity.

Meanwhile the ordinary lifted Hodge heat trace is binom(d,p)(π/t)^m (volume (2π)^d), tends to zero at large time in every degree, and scalar chirality is identically zero. This is a genuine geometry with all scalar signed/unsigned observables identical under orientation reversal and a differing higher pairing. It is an information nonreconstruction theorem, not a counterexample to Novikov or a logical independence statement about its truth. At z≠1 the degree insertion is just an exactly computed additional mark; it is not asserted to define a general cyclic cocycle.

The measures g_t dθ converge weakly to δ_0 as t→∞ by Gaussian tails (mass away from any fixed δ-neighborhood tends to zero). g_t tends pointwise to zero off 0 and diverges at 0. In particular an ordinary pointwise large-time approximation discards the entire higher index.

## 2. Exact time–cutoff transition and finite character sampling

Truncate Fourier modes by |n_i|≤R and use θ∈[−1/2,1/2]^d. Tiling just the finite cube gives
$$\int g_{t,R}=\mathrm{erf}(\sqrt t(R+1/2))^d.$$
The error from 1 is at most d e^{-t(R+1/2)²}/(√(πt)(R+1/2)), by the elementary Gaussian tail inequality. The order of R→∞ and t↓0 does not commute (1 versus 0). Truncation violates the Bloch shift transition at the exact boundary; it need not give an integral index.

For actual N-torsion characters θ=a/N, by quotient/remainder relabeling
$$N^{-d}\sum_a g_t(a/N)=(s/π)^m\sum_{n∈Z^d}e^{-s|n|²}=\sum_{k∈Z^d}e^{-π²|k|²/s},\quad s=t/N²,$$
by Gaussian Fourier transform and Poisson summation. This is >1 and strictly increasing in s>0; tends to 1 as s↓0; grows asymptotically (s/π)^m as s→∞. Thus critical t/N² fixed yields an explicit nonconstant theta correction, and above this scale the finite-character average diverges rather than converging to the index. Shift the grid by (1/2,...,1/2)/N instead: the sum has shifted n+(1/2,...,1/2), and tends to 0 when s→∞ by Gaussian decay. No moving-time or arbitrary-grid uniform approximation follows from fixed-time heat identities. These explicit formulas also illustrate why finite-cover eta/determinant approximation has separate low-energy hypotheses.

## 3. Higher cyclic cochain obstruction from actual commuting shifts

Even Γ=Z has cyclic 1-cocycle τ_c(a_0,a_1)=Σ_{n0+n1=0} a_0(n0)a_1(n1)n1 from c(n)=n. Its value on z^{-N},z^N is N while both reduced C*-norms are 1. Hence there is no bounded multilinear extension to the entire reduced C*-algebra even here. Smooth dense subalgebra pairings are a different assertion.

For Γ=Z² take regular shifts U,V, trace tr_Γ, and derivations δ_i=[X_i,·] with X_i coordinates on the Laurent polynomial domain. δ commute, tr_Γδ_i=0, and
$$φ(a_0,a_1,a_2)=tr_Γ(a_0(δ_1a_1δ_2a_2−δ_2a_1δ_1a_2))$$
is a cyclic Hochschild 2-cocycle: expansion by Leibniz cancels adjacent terms in bφ, cyclic rotation uses integration by parts under tr_Γ and commutation of δ_1,δ_2. Exact φ(V*U*,U,V)=1.

Compare box N×N compressed shifts S_i (not unitary) with cyclic finite quotient shifts W_i (actual commuting unitaries). With inner derivations on coordinate matrices X_i∈[0,N−1], δ_i S_i=S_i while δ_i W_i has amplitude 1 on interior and −(N−1) on wrap. Cross-derivations zero. Then normalized finite cochain gives
$$φ_N(S_2^*S_1^*,S_1,S_2)=(N−1)^2/N²,\qquad
φ_N(W_2^*W_1^*,W_1,W_2)=0.$$
The latter is the product of the two means [N−1−(N−1)]/N. The partial and cyclic shifts differ only by rank N (norm one); all bounded fixed *-word normalized traces converge to the regular ones, by telescoping rank/trace bounds, but the cyclic pairing differs by order one. This is not a counterexample to finite approximation of unmarked heat or to Novikov: it pinpoints an extra unbounded-coordinate weight.

For any finite projection p and commuting Hermitian coordinate matrices X,Y,
$$\mathrm{Tr}(p([X,p][Y,p]−[Y,p][X,p]))=\mathrm{Tr}(p[Y,X]p+[pXp,pYp])=0.$$
Expand using pδp=pδp(1−p) and δp p=(1−p)δp p; both terms have zero trace. Finite cutoff with inner coordinates cannot realize a nonzero higher Chern pairing by this formula alone. More generally Tr(P[A,B]P)=Tr(PA(1−P)BP−PB(1−P)AP) whenever all terms are defined with finite-rank P. Mere small boundary rank cannot control the weighted terms without norms/trace ideals.

## 4. Transgression and a noncommuting mark

At z=1, Duhamel and [A,A²]_s=0 give ∂_t Str(e^{-A_t²})=−d Str(\dot A_t e^{-A_t²}), assuming trace-class smooth terms (verified explicitly in the torus model). On a closed parameter space the integrated current is constant. For an even insertion M commuting with A² but not A the same calculation has an extra Str([A,M]_s \dot A e^{-A²}) term by the Leibniz rule. If M fails to commute even with A², retain the full Duhamel integral rather than cyclically moving it for free. Thus one cannot assert the BSP degree-resolved inserted heat current is topological simply because the signature total is.

The verifier checks Clifford signs, degree traces, finite shift and cocycle values, quotient grid relabeling, and exact Taylor series identities for normalized Gaussian cutoff polynomials. No floating-point simulation is used and these finite checks are not an independent proof of the general index theorem.

## 5. Covering towers: fixed-time convergence, critical-time obstruction

Let Γ_j≤Γ be finite-index subgroups of a compact-base universal cover. Normalized compact quotient heat traces satisfy the exact periodization formula: sum a_t(g) multiplied by f_j(g), the fraction of fixed right-action cosets of g on Γ_j\Γ. This follows by splitting an enlarged fundamental domain into translates of F and reindexing each subgroup heat sum by conjugation. The identity factor is one. Along a Farber chain f_j(g)→0 for g≠e; at t in each fixed compact positive interval the Gaussian domination from orbital-cutoffs.md proves **locally uniform** degreewise heat convergence and hence finite gamma convergence. For normal residual chains with minimal nonidentity word length R_j, f_j(g) is the indicator of Γ_j, and the error is O(e^{-c R_j²}) on that interval. No approximation of the logarithmic singularity at zero follows.

For the flat torus of coordinate period 2π and its N-period covers, Poisson summation gives the exact relative normalized ordinary heat ratio in each degree,
$$
\frac{H_p^{\mathrm{compact},N}(t)}{N^d H_p^\Gamma(t)}
=\sum_{m∈Z^d}\exp(-π²N²|m|²/t).
$$
The denominator is the same trace per base fundamental domain times the cover degree. This ratio is the very same theta series as in Section 2 with s=t/N². At fixed t it tends to 1; at critical t≈N² it is nontrivial; above critical it diverges. Absolute unmarked convergence can still hold along some such sequences since the denominator decays; the failure is of uniform **relative** approximation and of normalized higher-family current mass. Signature indices on the finite covers, unlike relative heat ratios, are exactly multiplicative. The order of limits and normalization must be specified separately for each current.
