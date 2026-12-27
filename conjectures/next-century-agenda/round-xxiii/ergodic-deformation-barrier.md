# Bounded positive approximate invariance does not compactify in entropy

**Status:** unconditional obstruction derived in this round; no new flagship. Priority not certified. All circle integrals below are with normalized Haar measure. The mechanism distinguishes strong (density/entropy) compactness from weak convergence, which is indispensable when trying to transport an easy smooth regime to the singular corner of Furstenberg's measure-rigidity problem.

## 1. Exact smooth regime and joint shift geometry

Let T_m(x)=mx mod 1, U_m f=f∘T_m, and P_m f(x)=m^{-1}Σ_{j=0}^{m-1} f((x+j)/m). U_m is an L² isometry and P_m=U_m* is the push-forward operator on densities, with P_mU_m=I. The Fourier basis e_n(x)=exp(2πinx) is sent by U_m to e_{mn}. Every nonzero integer has the unique form 2^a3^b r, with a,b≥0 and gcd(r,6)=1. Thus the joint Koopman representation on mean-zero L² is an orthogonal direct sum of identical two-dimensional unilateral shifts. There is no joint L² spectral gap at the invariant value (1,1).

For an exactly T_2-invariant absolutely continuous probability f dx, Fourier coefficients satisfy f̂(2n)=f̂(n); Riemann–Lebesgue forces f̂(n)=0 for n≠0. Consequently f=1. The genuinely unresolved joint-invariance question concerns singular atomless measures; smooth approximation does not preserve exact invariance.

## 2. Quantitative positive-density obstruction (including polynomial densities)

**Theorem.** For every integer L≥2 there is a real trigonometric polynomial probability density p_L satisfying

* 1/2 ≤ p_L ≤ 3/2 everywhere;
* ∥P_2 p_L−p_L∥₂ + ∥P_3 p_L−p_L∥₂ = O(L^{-1/2});
* ∥p_L−1∥₁ ≥ 1/4096 and ∫p_L log p_L ≥ 1/24576;
* p_L dx tends weakly to Haar measure.

In particular no scale-free coercivity estimate controlling L¹, L² or relative entropy distance from Haar by the two invariance errors can hold, even on smooth uniformly bounded and uniformly positive probability densities. This is not a counterexample to exact joint rigidity.

**Proof.** Define

f_L=(√2/L) Σ_{0≤a,b<L} cos(2π 2^a3^b x).

Orthogonality gives mean zero, norm² one, and ∥U_m f_L−f_L∥₂²=2/L for m=2,3 by the two boundary strips. Also |f_L|≤√2 L, hence its fourth moment is ≤2L².

Write N=6^{L−1}, choose M=2L² and integer B>4N+1. Dilate f_L by the frequencies K_j=B^j, 1≤j≤M, and let F=M^{-1/2}Σ_j f_L(K_j x). Orthogonality of these disjoint bands and their m-dilates gives ∥F∥₂=1 and the same shift error² 2/L. In a product of at most four terms, each block has total signed frequency bounded by 4N. If Σ_j K_j c_j=0 with |c_j|≤4N, reduction modulo B after dividing by the smallest power of B shows every c_j=0. Thus mixed moments of total degree at most four factor exactly as for independent variables, not merely in a limiting approximation. Expansion yields

∫F⁴ = (∫f_L⁴)/M + 3(M−1)/M ≤4.

Let h=max(−8,min(8,F)), g=h−∫h. Then ∥F−h∥₂² ≤ (1/64)∫F⁴ ≤1/16. Since F has mean zero, ∥g−F∥₂≤1/2 and ∥g∥₂≥1/2. The clipping map is 1-Lipschitz and U_m preserves constants, so ∥U_mg−g∥₂≤√(2/L); also |g|≤16. Put p=1+g/32. It lies in [1/2,3/2], ∥p−1∥₂≥1/64, and ∥P_m p−p∥₂≤√(2/L)/32 by applying P_m to p−U_mp. 

To obtain polynomial densities without losing the bounds, convolve p with a Fejér kernel of sufficiently large order so that ∥p_L−p∥₂≤min(1/128,1/L). The positivity and mean are preserved. Then ∥p_L−1∥₂≥1/128 and each push-forward error increases by at most 2/L, by contraction. This directly gives ∥p_L−1∥₁≥2(1/128)²=1/8192 and ∫p_L log p_L≥(1/3)(1/128)²=1/49152 using the pointwise Taylor bound y log y−y+1≥(y−1)²/3 for y∈[1/2,3/2]. To obtain the slightly stronger stated constants, simply choose the Fejér order so that the L² error is ≤min(1/256,1/L); then ∥p_L−1∥₂≥3/256. This yields 18/65536>1/4096 and 3/65536>1/24576. Finally p is periodic under x↦x+1/B (all K_j multiples of B), and convolution preserves this period. Hence p_L has zero Fourier coefficients at any fixed nonzero frequency for all sufficiently large L. Trigonometric approximation of continuous functions proves weak convergence to Haar. QED.

The huge frequencies here are intentional. This theorem defeats a resolution-independent deformation estimate but says nothing against estimates that charge frequency, modulus of continuity, entropy of a generating partition, or localization of the measure. The bounded density hypothesis imposes a very strong uniform anti-concentration bound at every spatial scale, yet it does not furnish strong compactness.

## 3. Two complementary exact models

For jointly invariant atomic measures, let q≥5 be coprime to 6 and μ_q uniform on the qth roots of unity on the circle (the additive grid j/q). Both multiplications permute the grid. Its Fourier coefficients are 1 on qZ and 0 elsewhere. Thus μ_q converges weakly to Haar but stays singular, at total variation distance one in the probability convention. The heat-smoothed densities h_t*μ_q retain the exact Fourier formula exp(−4π²t n²)1_{q|n}; their push-forward obeys P_m(h_t*μ_q)=h_{m²t}*μ_q. At t=c/q² their L² deviation² is Σ_{k≠0}exp(−8π²c k²), independent of q, strictly positive for c>0. This exhibits the sharp crossover scale in a completely explicit deformation and shows why weak limits and entropy need not commute.

In contrast, if an approximating family of densities has a fixed H^s bound for any s>0 and both errors tend to zero, it converges strongly in L² to Haar: Fourier tails are uniformly bounded by C² R^{−2s}; every fixed low coefficient converges to zero by approximate invariance, compactness and exact rigidity. More explicitly, any subsequential strong limit (finite-mode compactness plus the tail bound) is exactly invariant by operator continuity, and must equal 1. No strong stability is possible at s=0 from the theorem. The required new input is a scale-sensitive estimate, not merely positivity of the density.

## 4. Literature boundary and proposed research use

Furstenberg's measure conjecture is not the already-proved closed-invariant-set theorem; Rudolph–Johnson proves the positive-entropy case, not arbitrary atomless measures. The exact Fourier representation is elementary and not claimed as new. The positive-density construction above is a supporting obstruction, not a new equivalence to Furstenberg. The following primary sources give existing stronger or adjacent mechanisms:

- Badea and Grivaux, [Around Furstenberg's times p, times q conjecture](https://arxiv.org/abs/2303.01089): non-equidistribution for generic atomless singly invariant measures, an obstruction to the naïve one-map bridge.
- [Formulations of Furstenberg's ×2 ×3 conjecture in complex analysis and operator algebras](https://arxiv.org/abs/2410.22701): existing exact equivalence formulations; replacing positive definite coefficients by analytic/trace data alone is not a new conjecture.
- [Entropic rates from eigenfunction structure for ×2 ×3](https://arxiv.org/abs/2610.04745) (October 2026): the reported finite-resolution entropy approach is directly relevant to a scale-sensitive bridge. We use none of its unreviewed claims in the proof.

No uniqueness/prize-scale priority claim is made. A surviving flagship would need an estimate that acts on the singular invariant sector without being defeated by the exact atomic and bounded-density approx-invariant models. The current result supplies the boundary, not such an estimate.
