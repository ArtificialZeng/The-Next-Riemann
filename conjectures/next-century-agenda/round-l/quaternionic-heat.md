# Full-time binomial spectral positivity in quaternionic dimensions 3–5 and the Cayley plane; split rank-three obstruction

## 1. Positive models

**Theorem 1.** Let X=Sp(m,1)/(Sp(m)×Sp(1)), m=3,4,5, or X=F4(-20)/Spin(9) (Cayley hyperbolic plane), with an invariant metric and torsion-free uniform lattice Γ. Put H_p(s)=Tr_Γ(e^{-sΔ_p})/vol(Γ\X). In formal degree n=dim X write Σ_p H_p(s)z^p=Σ_j γ_j(s)z^j(1+z)^{n−2j}. All γ_j(s)>0 for every s>0. For j<n/2 the continuous signed gamma spectral measures have nonnegative cumulative mass, strictly positive above their first support. The middle gamma coefficient is the positive harmonic atom (continuous part zero). In particular positive mixtures of heat kernels with finite trace also give positivity. Extends [XVIII's HH²](../round-xviii/equal-rank-heat.md) model, not unbounded quaternionic dimension or arbitrary negative curvature.

### Representation formulas and reduction

Use Kuga's formula and Harish–Chandra Plancherel in [Olbrich, Doc. Math. 2002, Cor.2.3, Prop.1.2, Thm1.1](https://arxiv.org/abs/math/0009039), [Knapp–Zuckerman 1976, eq.(8a,b)](https://math.stonybrook.edu/~aknapp/pdf-files/KZ-PNAS.pdf), and [Miatello 1979, Thm3.1(iv)](https://eudml.org/doc/154663). Classical density and spectrum are antecedents, cf. [Pedon 2004](https://doi.org/10.1016/j.bulsci.2004.06.004). The new computation is comparison of cumulative signed degree measures. We spell out the compact branching and shifted density so the finite certificate proves a continuum inequality rather than evaluating sample heat times.

For HH^m, compact Levi M=Sp(1)_diag×Sp(m−1), tangent complexification 1⊕Sym²V⊕(V⊗W), V,W defining modules. Indeed the quaternionic m-factor restricts as V⊕W and V⊗V=1⊕Sym²V. With coordinates x,y_i, exterior character

$$
(1+z)^2(1+zx^2)(1+zx^{-2})\prod_{i=1}^{m-1}\prod_{\epsilon,\delta=\pm1}(1+zx^\epsilon y_i^\delta).
$$

For a dominant highest weight L=(A;B_1≥…≥B_{m−1}≥0) extract coefficient x^A y^B after multiplying by the compact Weyl denominator ∏_{α>0}(1−e^{−α})=Σ_w det(w)e^{wρ_M−ρ_M}, ρ_M=(1;m−1,…,1). Indeed multiplying each irreducible character yields Weyl numerator Σ_w det(w)e^{w(L+ρ_M)−ρ_M}; a dominant term arises only for w=1. Extract each exterior multiplicity polynomial, convert to gamma vector g_{j,L} by triangular subtraction. Script checks all coefficients, palindromicity, total dimensions and middle continuous zero.

Choose complex Cartan C_{m+1} with infinitesimal parameter (b+iν,−b+iν,c_1,…,c_{m−1}), b=(A+1)/2, c_i=B_i+m−i, and ||ρ_G||²=Σ_{h=1}^{m+1}h². Up to common metric normalization Casimir energy is 2ν²+Σh²−2b²−Σc_i². Compact formal degree by Weyl dimension:

$$
d_L=(A+1)\prod_i\frac{c_i}{m-i}\prod_{i<j}\frac{c_i^2-c_j^2}{(m-i)^2-(m-j)^2}.
$$

The noncompact root pair (2e_1,2e_2) gives ν²+b²; e_1±e_{i+2},e_2±e_{i+2} give ν²+(b±c_i)². Single real root α=e_1+e_2 contributes ν times τ_A(ν), tanh(πν) for even A and coth(πν) for odd A: restricted multiplicities for α/2,α are 4(m−1),3, and 2<ρ_α,α>/||α||²=2m+1 odd, root central element −1 in diagonal Sp(1) acts by (−1)^A. This is the Knapp–Zuckerman parity and the scalar density agrees with the scalar quaternionic Jacobi density. All Weyl factors, scale and change u=ν² yield common positive constants. Put

$$
P_L(u)=d_L(u+b^2)\prod_i(u+(b+c_i)^2)(u+(b-c_i)^2),
\quad f_L=(\textstyle\sum h^2-2b^2-\sum c_i^2)/2.
$$

Then the exact continuous heat weight is C∫₀∞P_L(u)τ_A(√u)e^{-2t(u+f_L)}du for common rescaled time t>0. Equal-rank discrete de Rham spectrum contributes only the middle harmonic atom; positive Euler characteristic m+1 of compact dual HP^m and sign (−1)^{2m}=1 give its strictly positive density by proportionality.

For the exceptional Cayley plane compact Levi is Spin(7), tangent restriction 1⊕7⊕8 (radial, vector, spin), so doubled B3 torus weights are zero twice, ±2e_i, and eight (±1,±1,±1). Compact Weyl denominator uses doubled ρ=(5,3,1). Extract dominant multiplicities as above. F4 root coordinates e1,…,e4 with real short root α=e1, orthogonal compact subsystem B3 on remaining coordinates, restricted multiplicities 8,7 for α/2,α, hence odd root exponent 11. Central root element acts as +1 for integral B3 labels and −1 for half-integral (half-root spaces have odd α-coroot weight). Thus τ=tanh(πν) for integral, coth(πν) for half-integral. For L=(L1≥L2≥L3≥0) all integral or half-integral, put c_i=L_i+ρ_i, ρ=(5/2,3/2,1/2), d_L=∏c_i/ρ_i ∏_{i<j}(c_i²−c_j²)/(ρ_i²−ρ_j²). F4 ρ_G=(11/2,5/2,3/2,1/2), norm²=39. Infinitesimal parameter (iν,c_1,c_2,c_3) gives

$$
P_L(u)=d_L\prod_i(u+c_i^2)\prod_{\epsilon,\delta=\pm1}(u+(c_1+\epsilon c_2+\delta c_3)^2),\qquad f_L=39-\sum_i c_i^2.
$$

Pairs e1±e_{i+1} supply the first factors, half-root pairs the second (common factors absorbed); real root supplies ντ. This matches the explicit exceptional densities in [Roby 2011.14355, Eq.(73), p.41](https://arxiv.org/pdf/2011.14355#page=41), integral/half-integral parity as above. Heat integral C∫P_L τ e^{-t(u+f_L)}du differs from HH by time normalization only. Middle harmonic density positive from compact dual OP² Euler characteristic 3 and sign (−1)^8=1.

### Exact continuum cumulative certificate

For j<n/2 replace τ by 1 and define baseline density R_j(E)=Σ_{L:f_L≤E}g_{j,L}P_L(E−f_L). Split energy line at finitely many shifts. Expand on [f_i,f_{i+1}) in x=E−f_i. If all coefficients nonnegative, polynomial nonnegative; otherwise for bounded width h verify constant term > Σ_{a_k<0}|a_k|h^k, sufficient for strict positivity throughout interval. Last interval all coefficients nonnegative. The exact script checks nonzero first polynomial, all shifts positive, every terminal condition. HH labels 17,33,57 respectively and Cayley labels 20. These are exact coefficient inequalities for every real E, not sample-time tests.

Let B_j be baseline cumulative mass at first negative coefficient label (if any). Before that shift actual signed weights are nonnegative. Bound the loss uniformly over energy after this shift by

$$
L_j=\sum_{\text{tanh labels},\,g>0}g\sum_k P_{L,k}J_k^-+
\sum_{\text{coth labels},\,g<0}|g|\sum_k P_{L,k}J_k^+,
$$

since P_L has nonnegative coefficients. Here J_k^+=∫₀∞u^k(coth(π√u)−1)du=4(2k+1)!ζ(2k+2)/(2π)^{2k+2}=|B_{2k+2}|/(k+1), where B_{2k+2} denotes Bernoulli number; J_k^−=∫₀∞u^k(1−tanh(π√u))du=(1−2^{−2k−1})J_k^+. Substitute v=√u, expand geometric/alternating geometric series, integrate using absolute convergence of integrated terms, Euler's even-zeta formula. Compute Bernoulli numbers rationally by recurrence.

All HH B_j>7L_j; any bounded interval with negative coefficient has constant term >6.3 times pessimistic loss. Cayley 3B_j>20L_j and corresponding margin >5.7. These finite rational certificates prove actual cumulative mass >0 after the first negative shift, because the baseline is nondecreasing; before it actual weights positive on an interval. For j without negative label positivity is immediate. For signed measure μ with polynomial mass growth and cumulative F(E)≥0, integration by parts gives ∫e^{-atE}dμ=at∫₀∞e^{-atE}F(E)dE>0 (a=1 or 2), since F nonzero above its first shift. Middle atom and assumed integrability for positive heat mixtures complete proof. QED.

## 2. Split rank-three packetwise boundary

**Theorem 2.** On SL4(R)/SO4 (dimension 9, split rank 3), the minimal split-parabolic Plancherel packet alone satisfies γ_1(s)>0 and γ_2(s)=−2γ_1(s)<0 for every s>0. A proof treating each cuspidal parabolic association class independently as gamma-positive fails; this is **not** a refutation of total BSP-heat.

Proof. M={diag(ε_i): ε_i=±1, ∏ε_i=1}. Off-diagonal symmetric tensors have character ε_iε_j; complementary pairs coincide. Tangent restriction has three trivial weights and two copies each of χ_i=ε_1ε_{i+1}, i=1,2,3, distinct with χ_1χ_2χ_3=1. Exterior types in this Klein-four group. Put B=(1+z)^9, D=(1+z)^5(1−z)^4; on each nonidentity effective quotient M/{±I} element exactly two nontrivial characters are negative. Fourier inversion m_0=(B+3D)/4 and m_χ=(B−D)/4. Since D=B−8z(1+z)^7+16z²(1+z)^5, gamma vectors (1,−6,12,0,0) and (0,2,−4,0,0) respectively.

Split real-root density for each character and root e_i−e_j of multiplicity one has factor |ν_i−ν_j| tanh(π|ν_i−ν_j|/2) for even on m_ij (− at i,j), coth for odd, with common positive normalizations and Casimir exponent (see [Knapp–Stein primary formula](https://math.stonybrook.edu/~aknapp/pdf-files/bargmann.pdf#page=20), also XVII). Finite M degrees equal; integration over full split spectral parameter plane uses common Weyl normalization. Each nontrivial effective character is odd on exactly four of six m_ij (the edges crossing its two-element sign set), coth>tanh away from walls. Denote corresponding positive heat integrals A_χ, so A_χ>A_0. Therefore γ_1=2Σ_{χ≠0}(A_χ−A_0)>0 and γ_2=−4Σ_{χ≠0}(A_χ−A_0)=−2γ_1. QED.

The independent exact exterior-subset computation below checks these vectors. All four rank-one families now have explicit positive cases in the archive; unbounded quaternionic dimension and all-parabolic split rank-three sum remain distinct problems. Classical representation results credited; no claim of general originality of Plancherel formulas, nor certification of any conjecture by these supporting calculations.
