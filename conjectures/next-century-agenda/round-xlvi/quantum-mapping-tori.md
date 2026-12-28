# Quantum mapping tori: exact cyclic-power envelope, finite-level blindness, and Ehrenfest aliasing

This is Corridor 1's positive and negative pre-flight calibration. The AMU, volume and classical entropy questions are carefully distinguished. No new independent two-pillar axiom is claimed.

## 1. Trace power envelope (all matrices, no asymptotic assumptions)

For A∈M_d(C) write ρ(A) for spectral radius, p_k=Tr(A^k), and M(A)=max_{1≤k≤d}|p_k|^{1/k}. Then
$$ \rho(A)/2\le M(A)\le d\rho(A). $$
The upper bound follows from |p_k|≤dρ^k (Jordan blocks do not affect traces). If M=0, Newton identities force all elementary symmetric coefficients zero, so ρ=0. Otherwise scale A by 1/M. Now |p_k|≤1. With e_0=1, the Newton identity
$$ k e_k=\sum_{j=1}^k(-1)^{j-1}p_j e_{k-j} $$
proves |e_k|≤1 successively. Every root z of its characteristic polynomial satisfies |z|≤2: for |z|>2 the leading monomial |z|^d exceeds ∑_{j=0}^{d−1}|z|^j. This proves the lower bound.

Take a closed genus g≥2 surface, pseudo-Anosov φ, odd quantum levels r, and the SO(3) WRT representation at the nonunitary volume root paired with Chen–Yang TV. Fix a lift A_r(φ) using the standard central extension with root-of-unity anomaly (so factors in the lift have modulus one). The standard gluing identity for closed mapping tori is RT_r(M_{φ^k})=Tr A_r(φ)^k up to anomaly; the SO(3) TV normalization at q=e^{2πi/r} satisfies TV_r=|RT_r|². See [Detcherry–Kalfagianni, Quantum representations and monodromies of fibered links, Adv. Math. 2019](https://doi.org/10.1016/j.aim.2019.05.014) for the trace/TV relationship and its application to AMU. We use this convention throughout, not an arbitrary rescaling of a projective matrix. The dimension d_r grows polynomially in r at fixed genus (Verlinde formula, or count admissible labelings of a fixed trivalent spine).

Define the *moving cyclic-power envelope*
$$ E_r(\phi)=\max_{1\le k\le d_r}\frac{2\pi}{rk}\log |TV_r(M_{\phi^k})| $$
with log0=−∞. The finite matrix inequality gives the exact error control
$$
-\frac{4\pi\log 2}{r}\le E_r-\frac{4\pi}{r}\log\rho(A_r)\le \frac{4\pi\log d_r}{r}.
$$
Thus the asymptotic spectral-radius exponent and the moving cyclic-cover envelope are equivalent up to O(log r/r), even if some traces vanish. This is an unconditional numerical bridge, not a proof of the value of either limit.

The hyperbolic volume of M_{φ^k} is exactly k Vol(M_φ), by the cyclic mapping-torus cover. Pointwise fixed-power TV volume asymptotics would give the correct lower spectral exponent from k=1, but obtaining the upper bound through the envelope requires a *uniform* upper growth control for k up to d_r. One cannot exchange these quantifiers from fixed powers alone. An explicit matrix countermodel: take dimension d_r→∞ polynomial, block diagonal with e^{ar},e^{-ar} and the d_r'-th roots of unity all scaled by e^{br}, plus their reciprocals scaled by e^{-br}, where d_r'→∞, b>a>0. Determinant modulus is one. For every fixed k and eventually d_r'>k, the root blocks have exactly zero power trace. The fixed-k trace growth exponent is ka, whereas spectral radius exponent is b. This is a model-category obstruction, not an actual WRT counterexample; it proves why fixed-k asymptotic numbers alone lose moving-power information.

At genuinely **unitary** WRT roots all eigenvalues have modulus one and |Tr A_r|≤d_r, so limsup (1/r) log|Tr A_r|≤0. Positive hyperbolic volume cannot be obtained from those trace growth scalings. One must switch roots/normalizations explicitly.

If A_r has finite projective order, A_r^m=cI, all eigenvalues have a common modulus. The standard mapping-class lift has determinant modulus one because it is a product of Dehn twist matrices with roots-of-unity eigenvalues and root-of-unity central anomaly factors. Thus the common modulus is one and |Tr A_r|≤d_r even at the nonunitary Galois conjugate. A positive exponential lower TV rate at every sufficiently large r forces infinite projective order there; finite projective order is invariant under cyclotomic Galois conjugation. This is precisely the known TV-growth-to-AMU implication (Detcherry–Kalfagianni 2019), not a new independent second open pillar.

## 2. Actual finite-level blindness on closed hyperbolic mapping tori

Fix a closed genus g≥2 and filling multicurves A,B (the union fills the surface). In the standard skein basis the eigenvalues of a Dehn twist are roots of unity (e.g. μ_j=(−1)^j A_root^{j(j+2)}). For the usual level conventions a common multiple 8r kills each projective twist at level r; using the actual projective orders instead gives the same argument without convention dependence. This property persists under Galois conjugation.

Given any finite list of levels, choose L divisible by all relevant twist orders for curves in A,B. The mapping class
$$ \phi_L=T_A^L T_B^{-L} $$
is pseudo-Anosov by Penner's construction (positive twists on one filling multicurve and negative on the other, each used). At **every chosen level** its quantum image is projectively the identity. Every power φ_L^m is also projectively trivial at all those levels, while h_top(φ_L^m)=m log λ(φ_L)>0 and Vol(M_{φ_L^m})=m Vol(M_{φ_L})→∞. Thus even the complete power-trace magnitudes at a finite set of quantum levels cannot bound stretch or hyperbolic mapping-torus volume uniformly over mapping classes.

The same holds for fixed marked curve operators tested through quantum conjugation: a scalar projective image acts trivially by conjugation, hence every such quantum word correlation is identical to its identity-evolution value. This uses exact topological covariance of TQFT curve maps, not an approximation. Classical iterates of curves under φ_L do not remain fixed.

The moving-class boundary can be sharpened. In Thurston's two-multicurve representation for a filling pair, the multitwists correspond, up to a coordinate convention, to [[1,√μ],[0,1]] and [[1,0],[−√μ,1]], where μ>0 is the Perron eigenvalue of the intersection-matrix product. Hyperbolic words have stretch equal to the greater eigenvalue of that 2×2 matrix (classical construction; [Agol–Leininger–Margalit, 1409.6983](https://arxiv.org/abs/1409.6983), §3). For T_A^L T_B^{-L} the product has trace 2+μL² and determinant one, so λ=(2+μL²+√((2+μL²)²−4))/2. Hence log λ=2log L+O(1). Taking L=8r at a single moving level gives actual pseudo-Anosovs of stretch Θ(r²), entropy Θ(log r), but projectively trivial quantum image at that very level. This refutes any unrestricted uniform AMU threshold over such moving classes, not the fixed-φ AMU conjecture.

For an independent geometric distinction, take ψ_N=T_A^N T_B^{-1}. Its Thurston trace is 2+μN and λ≈μN, so entropy diverges logarithmically. Nevertheless the mapping tori are Dehn fillings of a single compact 3-manifold obtained by drilling copies of A in a fiber of M_{T_B^{-1}}: performing integral twist surgery inserts the multitwist in the fiber gluing (cut along the fiber, attach the annular twisting collars). The drilled manifold has torus boundary. Relative simplicial volume does not increase under torus Dehn filling, and closed hyperbolicity gives volume v₃ times simplicial volume; hence Vol(M_{ψ_N}) is bounded independently of N. This proves that even exact scalar hyperbolic-volume recovery alone cannot recover unbounded entropy as a function of volume. It does not prove logical independence of all possible volume and entropy conjectures.

## 3. Exact quantum entropy calibration on a torus, with a sharp critical-time zero

The following is a genuine finite quantum model (genus one, not a genus≥2 claim). Let N odd, ω=e^{2πi/N}, U,V the clock/shift unitaries on C^N satisfying UV=ω VU, U^N=V^N=I. For k=(a,b) mod N set W_k=ω^{−ab/2}U^aV^b (the half is inverse of 2 mod N). Given integral k,l let ω_s(k,l)=a l_2−b l_1. Multiplication gives W_kW_l=ω^{ω_s(k,l)/2}W_{k+l}. Thus in the normalized Hilbert–Schmidt norm
$$ \|[W_k,W_l]\|_{2,N}=2|\sin(\pi\omega_s(k,l)/N)|. $$
For C∈SL₂(Z) the substitution W_k↦W_{Ck} preserves multiplication and adjoint, extends linearly to a *-automorphism of M_N because the W_k form a basis (distinct clock/shift words are trace orthogonal); by innerness of matrix *-automorphisms it is implemented by a unitary U_C. Choose the direction of the conjugation so U_C^{-n}W_kU_C^n=W_{C^n k} exactly. No semiclassical error is present.

Let C be hyperbolic with positive eigenvalues λ>1,λ⁻¹, and fix nonzero integral k,l. Both eigendirections have irrational slope (an integral hyperbolic matrix cannot have a rational eigenvalue other than the units ±1), so k has nonzero unstable component and the unstable direction has nonzero determinant pairing with l. Therefore |ω_s(C^n k,l)|∼c λ^n for some c>0. For any jointly growing n,N with n→∞ and λ^n=o(N), the sine argument tends to zero and
$$ \frac1n\log\big(N\|[U_C^{-n}W_kU_C^n,W_l]\|_{2,N}\big)\longrightarrow\log\lambda. $$
This exact pre-Ehrenfest quantum commutator captures the classical stretch.

But extending the positive lower bound to the critical logarithmic time without arithmetic restrictions is false. Take C=[[2,1],[1,1]], k=(1,0), l=(0,1). Its powers have top-left entry F_{2n+1}, where F_m are Fibonacci numbers (verify by induction from [[1,1],[1,0]]²). Hence ω_s(C^n k,l)=F_{2n+1}. Along indices with this integer odd, choose N_n=F_{2n+1}; then n=(log N_n)/log λ+O(1), but the exact commutator is **zero**, since sinπ=0. The classical intersection still grows as λ^n. This is an actual quantum arithmetic aliasing obstruction at the critical scale, not synthetic spectral cancellation. The classical torus mapping torus is Sol, not a hyperbolic 3-manifold; no higher-genus transfer is inferred.

## 4. Gate scope

Curve-interaction marks demonstrably reveal information beyond unitary trace magnitudes at appropriate scales, but no higher-genus marked asymptotic law with independent second open projection was established. At finite levels and at Ehrenfest time unqualified statements are false; at fixed φ the known TV growth law already implies AMU. The recent source firewall in [five-gate-audit.md](five-gate-audit.md) reinforces that distinction. This is an unranked TQFT calibration, not an SSS+ nominee.
