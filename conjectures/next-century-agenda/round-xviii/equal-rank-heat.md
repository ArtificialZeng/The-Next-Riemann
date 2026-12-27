# Full-time binomial spectral positivity on two equal-rank non-real-hyperbolic spaces

**Original supporting derivation, 27 December 2026.** Two exact finite-heat model theorems for BSP-heat. Classical representation theory is credited below. The new comparison works with cumulative mass at shifted spectral energy and handles signed sums for which pointwise comparison at an unshifted frequency is insufficient. No new general conjecture is admitted.

## 1. Shared Plancherel framework

For an irreducible Riemannian symmetric space \(X=G/K\) of noncompact type and a torsion-free compact quotient \(Y=\Gamma\backslash X\), write \(H_p(s)=\operatorname{Tr}_\Gamma e^{-s\Delta_p}/\operatorname{vol}Y\) and \(H(s,z)=\sum_p H_p(s)z^p\). For \(n=\dim X\), let
\(H(s,z)=\sum_{j=0}^{\lfloor n/2\rfloor}\gamma_j(s) z^j(1+z)^{n-2j}\).
We prove that all \(\gamma_j(s)>0\) for every \(s>0\) in two equal-rank examples.

Use Kuga's lemma, and Martin Olbrich, [L²-invariants of locally symmetric spaces](https://arxiv.org/abs/math/0009039), Doc. Math. 7 (2002), Cor. 2.3 and Proposition 1.2. Each continuous spectral stratum for a cuspidal parabolic \(P=MAN\) is a sum over discrete-series labels \(\sigma\) of \(M\), with the weight
\[
 e^{-s(\|\rho\|^2+\|\nu\|^2-\|\Lambda_\sigma\|^2)}
     \dim\operatorname{Hom}_{K\cap M}(\sigma,\Lambda^p\mathfrak p_{\mathbb C}^*)\,d\mu_\sigma(\nu).
\]
The multiplicities follow by compact-picture Frobenius reciprocity. We allow any common positive rescaling of the invariant metric, with the norm on dual weights a fixed \(\varkappa>0\) times the Euclidean norm; use \(t=\varkappa s\). The discrete contribution for the form Laplacian in equal rank is purely harmonic, in middle degree \(n/2\), with positive multiplicity per volume by the compact-dual Euler characteristic.

Use Harish-Chandra's root factors in [Knapp–Zuckerman 1976, equations (8a,b)](https://math.stonybrook.edu/~aknapp/pdf-files/KZ-PNAS.pdf): complex-root conjugate pairs contribute the corresponding quadratic absolute values; for the odd real root cases used below the factor is linear in the real frequency times \(\tanh(\pi\langle\nu,\alpha\rangle/|\alpha|^2)\) or \(\coth\) of that argument. The tanh choice is made when the central root element \(m_\alpha\) (the root SL₂'s \(-I\)) acts by \(-(-1)^{2\langle\rho_\alpha,\alpha\rangle/|\alpha|^2}\), the coth choice for the opposite sign; \(\rho_\alpha\) is half the sum of positive restricted roots proportional to \(\alpha\), including multiplicities. Prefactors within one stratum are common up to the formal degree of its label, and the Weyl association factor is common when summing all labels over all continuous parameters. We keep separate positive constants for nonassociate parabolics; no comparisons between them are required.

### Cumulative spectral dominance lemma

For locally finite signed measures on a half-line, of at most polynomial growth in total variation and supported above some \(E_0\ge0\), let \(F(E)=\mu([E_0,E])\). If \(F(E)\ge0\) everywhere and positive on an interval of positive length, then for any \(u>0\),
\[
 \int e^{-uE}d\mu(E)=u\int_{E_0}^\infty e^{-uE}F(E)dE>0.
\]
This is integration by parts (or Fubini for the Jordan decomposition); it includes possible atoms. Using energy instead of a common unshifted frequency is essential when labels carry different Casimir offsets.

## 2. The irreducible rank-two Siegel space

**Theorem A.** On \(X=\mathrm{Sp}_4(\mathbb R)/U(2)\), of real dimension 6, all four heat gamma coefficients are strictly positive at every finite \(s>0\).

*Proof.* The complexified cotangent \(K\)-module is self-dual,
\(\mathfrak p_\mathbb C=\operatorname{Sym}^2 U\oplus\operatorname{Sym}^2 U^*\)
for the standard U(2) module \(U\). The C₂ positive roots are \(e_1-e_2,e_1+e_2,2e_1,2e_2\), with \(\rho=2e_1+e_2\). There are three proper parabolic association types, split minimal, Siegel maximal (short compact root), and Klingen maximal (long compact root). The discrete G-spectrum contributes only in middle degree 3, with \(\gamma_3=b_3^{(2)}/\operatorname{vol}Y=4/\operatorname{vol}(X_d)>0\) by Olbrich Theorem 1.1, as the compact dual \(\mathrm{Sp}(2)/U(2)\) has Weyl-group Euler ratio \(8/2=4\). Here \(\mathrm{Sp}_4(\mathbb R)\) denotes real symplectic matrices of size four and \(\mathrm{Sp}(2)\) the compact quaternionic group.

### 2.1 Split minimal packet

\(K\cap M=M=(\pm1)^2\) via diagonal signs \(\epsilon_1,\epsilon_2\) on \(U\); put \(\chi=\epsilon_1\epsilon_2\). Restricted cotangent weights are \(1^4\oplus\chi^2\), yielding the multiplicity polynomials \((1+z)^4(1+z^2)=(1+z)^6-2z(1+z)^4\) for the trivial label and \(2z(1+z)^4\) for \(\chi\). Other characters are absent. Let \(A_0,A_\chi\) be the heat integrals without multiplicity. Both have compact weight zero and the same split heat exponent \(5+\|\nu\|^2\). All finite M characters have common formal degree and the split Weyl group divides the sum by its order. Split multiplicity-one real root factors for the trivial label are tanh. On long-root coroot elements \(\chi=-1\) (one sign flipped), on short-root elements \(\chi=+1\) (both signs flipped). Thus the \(\chi\) density changes just the two long tanh factors to coth. Since coth \(>\) tanh \(>0\) off the root walls, \(A_\chi>A_0>0\). The contribution is
\[
 A_0(1+z)^6+2(A_\chi-A_0)z(1+z)^4 .
\]

### 2.2 Siegel packet

A lies along \((1,1)\); \(M\simeq\{B\in GL_2(\mathbb R):|\det B|=1\}\), \(K_M=O(2)\). Each actual discrete series of \(M\) is induced from \(D_k^+\) of SL₂, \(k\ge2\), the reflection conjugating \(D_k^+\) to the distinct \(D_k^-\). Its restrictions have SO₂ rotation weights \(\pm k,\pm(k+2),\ldots\), paired once as O(2) weights. Formal degree is proportional to \(k-1\) with a common constant (a coefficient vector supported on one connected component has zero matrix coefficient on the reflected component).

The rotation weights of \(\mathfrak p_\mathbb C\) are \(0,0,2,2,-2,-2\). With \(x\) recording weight two the exterior polynomial is \((1+z)^2(1+zx)^2(1+z/x)^2\). The coefficients of \(x,x^2\) are \(2z(1+z)^2(1+z^2)\) and \(z^2(1+z)^2\). Thus multiplicity for \(D_2\) is their sum \(2z(1+z)^4-3z^2(1+z)^2\), for \(D_4\) it is \(z^2(1+z)^2\); no other series contributes.

The compact root is \(e_1-e_2\); put \(b=(k-1)/2\), full parameter \((b+i\nu,-b+i\nu)\). Compact norm squared is \(2b^2\) and split norm squared \(2\nu^2\). The remaining real root \(e_1+e_2\) evaluates to \(2i\nu\), and the pair \(2e_1,2e_2\) gives \(4(\nu^2+b^2)\) in modulus. Formal degree \(k-1\) now gives
\[
 B_k(t)=C_S(k-1)\int_0^\infty
   \nu(\nu^2+b^2)\tau_S(\nu)e^{-t(2\nu^2+5-2b^2)}d\nu .
\]
Both \(k=2,4\) are even on the same real-root element \(-I\) in GL₂, so the hyperbolic factor \(\tau_S\) is identical (indeed tanh \(\pi\nu\), since the three positive restricted roots all restrict to the same \(\alpha\) and \(\rho_\alpha=3\alpha/2\)). The Weyl association and Jacobian factors are independent of \(k\). The integrand of \(B_4/3\) strictly dominates that of \(B_2\) because \(b\) increases from \(1/2\) to \(3/2\), hence \(B_4>3B_2>0\). This packet contributes
\[
 2B_2 z(1+z)^4+(B_4-3B_2)z^2(1+z)^2 .
\]

### 2.3 Klingen packet: cumulative, not pointwise

A along \(e_1\); \(M\simeq\{\pm1\}\times SL_2(\mathbb R)\), \(K_M=\{\pm1\}\times SO_2\). Use \(\epsilon\) for the first sign and \(x\) for rotation on the second coordinate. The exterior polynomial is
\[
 (1+z)^2(1+z\epsilon x)(1+z\epsilon/x)(1+z x^2)(1+z/x^2).
\]
Weights +2, +3 occur with sign +, − and polynomials \(z(1+z)^2(1+z^2)\), \(z^2(1+z)^2\) respectively; negative weights are symmetric. Actual discrete series \(D_k^\pm\) contain one sign of weights \(k,k+2,\ldots\). Only \(D_2^\pm\) with trivial finite sign, \(D_3^\pm\) with odd finite sign contribute. Both signs give identical heat integrals, and their common factor is absorbed in the global constant. The polynomials are \(z(1+z)^4-2z^2(1+z)^2\) and \(z^2(1+z)^2\).

The compact root \(2e_2\) has parameter \(b=k-1\) in \((i\nu,b)\). The pair \(e_1\pm e_2\) gives \(\nu^2+b^2\), and the real root \(\alpha=2e_1\) gives \(\nu\). The proportional restricted roots \(\alpha/2,\alpha\) have multiplicities 2,1, so \(\rho_\alpha=\alpha\) has even parity exponent 2. The real-root coroot element is the independent first-coordinate sign. Thus \(D_2\) has coth \(\pi\nu/2\), \(D_3\) tanh \(\pi\nu/2\). Formal degrees 1,2 and heat shifts 4,1 give, with \(c=\pi/2,\ C_K>0\),
\[
 C_2(t)=C_K\int_0^\infty w(w^2+1)\coth(cw)e^{-t(w^2+4)}dw,\qquad
 C_3(t)=2C_K\int_0^\infty v(v^2+4)\tanh(cv)e^{-t(v^2+1)}dv.
\]
The densities cannot simply be compared at the same raw frequency. View \(C_3/(2C_K)\) and \(C_2/C_K\) as Laplace transforms at the actual energies. The first measure starts at \(E=1\) and the second at \(E=4\). For \(E\ge4\) align \(v=\sqrt{w^2+3}\), \(v\,dv=w\,dw\). On \(w\ge1/2\),
\[
 (w^2+7)\tanh(c\sqrt{w^2+3})\ge (w^2+1)\coth(cw).
\]
Indeed the left tanh is at least \(\tanh(cw)\), and the resulting inequality is equivalent to \(6\sinh^2(cw)\ge w^2+1\), which follows from \(c^2>2,\ w^2\ge1/4\). The total possible deficit on \(w\in[0,1/2]\) is at most
\[
 \int_0^{1/2}(w^2+1)(w+1/c)dw<1,
\]
using \(\coth x\le1+1/x\) and \(c>1\). Meanwhile the extra first mass below energy 4 exceeds \(\int_1^{\sqrt3}4v\tanh(c)dv=4\tanh(c)>2\). Consequently the cumulative signed mass is strictly positive at every \(E>1\), including the interval before \(E=4\). The lemma gives \(C_3>2C_2>0\). The Klingen contribution
\(C_2z(1+z)^4+(C_3-2C_2)z^2(1+z)^2\)
is positive in both nonzero coefficients. Adding the three packets and the harmonic atom proves the theorem. ∎

## 3. Quaternionic hyperbolic \(\mathbb H H^2\)

**Theorem B.** On \(X=\mathrm{Sp}(2,1)/(\mathrm{Sp}(2)\times\mathrm{Sp}(1))\), real dimension 8, all five gamma coefficients are strictly positive for every \(s>0\).

*Proof.* The compact dual is \(\mathbb H P^2\), Euler characteristic 3; the equal-rank discrete term contributes only the positive \(\gamma_4=3/\operatorname{vol}(X_d)\). The group is of real rank one, \(M=\mathrm{Sp}(1)_{\rm diag}\times\mathrm{Sp}(1)_{\rm other}\). If \(V,W\) are its two standard complex two-dimensional modules, then \(\mathfrak p_\mathbb C|_M=1\oplus\operatorname{Sym}^2V\oplus(V\otimes W)\): the U-dual tensor description restricts the first quaternionic factor to \(V\oplus W\), and \(V\otimes V=1\oplus\operatorname{Sym}^2V\). The torus exterior character is
\[
 (1+z)^2(1+zx^2)(1+z/x^2)\prod_{\epsilon,\delta=\pm1}(1+zx^\epsilon y^\delta).
\]
For dominant labels \(A,B\ge0\) (highest weights of the two SU₂ factors), extract multiplicity as \([x^Ay^B]-[x^{A+2}y^B]-[x^Ay^{B+2}]+[x^{A+2}y^{B+2}]\) of this character degree by degree. Expanding in the degree-eight gamma basis gives the following complete nonzero labels and vectors (continuous gamma4 always zero). The verifier independently enumerates exterior subsets then performs this Weyl subtraction and basis conversion.

| label (A,B) | gamma0 | gamma1 | gamma2 | gamma3 |
|---|---:|---:|---:|---:|
| 0,0 | 1 | -7 | 14 | -5 |
| 0,2 | 0 | 0 | 1 | -3 |
| 1,1 | 0 | 1 | -4 | 4 |
| 2,0 | 0 | 1 | -3 | 0 |
| 2,2 | 0 | 0 | 0 | 1 |
| 3,1 | 0 | 0 | 1 | -2 |
| 4,0 | 0 | 0 | 0 | 1 |

For the C₃ Cartan, choose the split dual direction \(e_1+e_2\) and parameter \((b+i\nu,-b+i\nu,c)\) where \(b=(A+1)/2,\ c=B+1\) (compact roots \(e_1-e_2,2e_3\)). The positive roots have \(\rho=(3,2,1)\), squared norm 14. Compact norm squared \(2b^2+c^2\), split norm squared \(2\nu^2\). The remaining real root \(\alpha=e_1+e_2\) has restricted multiplicities 4 for \(\alpha/2\) and 3 for \(\alpha\), so \(\rho_\alpha=5\alpha/2\), parity exponent 5 odd; \(m_\alpha=-1\) in the diagonal Sp(1) acts by \((-1)^A\). Its hyperbolic factor is tanh \(\pi\nu\) for even A, coth for odd A. The three complex pairs \(2e_1,2e_2\) and the pairs involving \(e_3\) give, up to label-independent factors,
\[
 P_{AB}(u)=(A+1)(B+1)(u+b^2)(u+(b+c)^2)(u+(b-c)^2),\quad u=\nu^2 .
\]
The prefactor dimension \((A+1)(B+1)\) is the compact M formal degree, with common Plancherel normalization. This explicit density also follows from R. Miatello, [On the Plancherel measure for linear Lie groups of rank one](https://eudml.org/doc/154663), Manuscripta Math. 29 (1979), 249–276, Theorem 3.1(iv); see the quaternionic root product there. The scalar label gives \((u+1/4)^2(u+9/4)\), the usual spherical density after \(\nu\) normalization. We do not use the potentially ambiguous sign in a later transcription of this product.

Put \(f=(14-2b^2-c^2)/2\), and let
\[
 I_{AB}(t)=C\int_0^\infty P_{AB}(u)\tau_A(\sqrt u)e^{-2t(u+f)}du
\]
with common \(C>0\), \(\tau_A(v)=\tanh(\pi v)\) for A even and \(\coth(\pi v)\) for A odd, absorbing the \(1/2\) from \(\nu\,d\nu\). The shift and polynomial coefficients (ascending powers of \(u\)) are:
    
| A,B | f | P0 | P1 | P2 | P3 |
|---|---:|---:|---:|---:|---:|
| 0,0 | 25/4 | 9/64 | 19/16 | 11/4 | 1 |
| 0,2 | 9/4 | 3675/64 | 3897/16 | 225/4 | 3 |
| 1,1 | 4 | 36 | 76 | 44 | 4 |
| 2,0 | 17/4 | 675/64 | 777/16 | 105/4 | 3 |
| 2,2 | 1/4 | 59049/64 | 13851/16 | 891/4 | 9 |
| 3,1 | 1 | 0 | 512 | 160 | 8 |
| 4,0 | 1/4 | 55125/64 | 9455/16 | 415/4 | 5 |

The first coefficient is \(I_{00}>0\); the next is \(-7I_{00}+I_{11}+I_{20}>0\): each root-square factor of \(I_{11}/4,I_{20}/3\) (matched in ascending order) is at least its scalar counterpart, and each shift is strictly smaller; odd coth dominates even tanh.

For the last two continuous coefficients use cumulative mass. Let \(g_{j,AB}\) denote the integer gamma vectors above. First replace each \(\tau_A\) by 1. The signed baseline density in energy \(E=u+f\) is
\[
 R_j(E)=\sum_{(A,B):f\le E}g_{j,AB}P_{AB}(E-f).
\]
The following polynomial coefficients are exact in \(x=E-\text{left endpoint}\), and zero before the first interval.

| interval for j=2 | constant | x | x² | x³ |
|---|---:|---:|---:|---:|
| [1,9/4) | 0 | 512 | 160 | 8 |
| [9/4,4) | 61635/64 | 19089/16 | 985/4 | 11 |
| [4,17/4) | 3720 | 1852 | 128 | -5 |
| [17/4,25/4) | 133097/32 | 14155/8 | 91/2 | -14 |
| [25/4,infty) | 7770 | 1800 | 0 | 0 |

| interval for j=3 | constant | x | x² | x³ |
|---|---:|---:|---:|---:|
| [1/4,1) | 57087/32 | 11653/8 | 653/2 | 14 |
| [1,9/4) | 3066 | 946 | 38 | -2 |
| [9/4,4) | 264429/64 | 4815/16 | -553/4 | -11 |
| [4,25/4) | 4320 | 20 | -20 | 5 |
| [25/4,infty) | 4320 | 0 | 0 | 0 |

These densities are nonnegative on every interval: all negative coefficients occur on bounded intervals, and the positive constant alone exceeds the sum of their possible absolute negative terms at the right endpoint. First interval j=2 is strict off its left endpoint. Integration gives cumulative baseline at the first energy with a negative label, \(E=4\) for j=2 and \(E=1\) for j=3, respectively \(4594653/1024>4000\), \(918873/512>1700\). Thereafter it is nondecreasing.

Now bound the *entire* loss incurred by replacing 1 with the exact hyperbolic factors. For nonnegative integer \(k\),
\[
 J_k^+=\int_0^\infty u^k(\coth(\pi\sqrt u)-1)du
       =\frac{4(2k+1)!\zeta(2k+2)}{(2\pi)^{2k+2}},\qquad
 J_k^-=(1-2^{-2k-1})J_k^+ .
\]
The minus integral is \(1-\tanh\) in place of coth minus one. Substitute \(u=v^2\) and expand \(2/(e^{2\pi v}-1)\), respectively \(2/(e^{2\pi v}+1)\), as geometric series and integrate the moments; absolute integrated convergence follows for all \(k\ge0\). For \(k=0,1,2,3\), \(J^+=(1/6,1/60,1/126,1/120)\) and \(J^-=(1/12,7/480,31/4032,127/15360)\). The polynomials \(P_{AB}\) have nonnegative coefficients. Negative corrections can occur only for even A with positive signed coefficient and odd A with negative signed coefficient. Thus for every energy cutoff the total possible loss is bounded by the full integral loss
\[
 L_j=\sum_{\substack{A\ {\rm even}\\g_{j,AB}>0}}
  g_{j,AB}\sum_{k=0}^3 P_k J_k^-+
 \sum_{\substack{A\ {\rm odd}\\g_{j,AB}<0}}
 |g_{j,AB}|\sum_{k=0}^3 P_k J_k^+ .
\]
Exact arithmetic gives \(L_2=12969973/322560<41\), \(L_3=31009667/161280<193\). Before the first negative label, all actual densities carry nonnegative coefficients with positive mass past the lowest support. After that cutoff, actual cumulative signed mass is at least baseline cumulative minus the full loss, which is strictly positive by the huge explicit margins. The cumulative dominance lemma at Laplace parameter \(2t>0\) now gives both requested continuous gamma2, gamma3 positive for every \(t>0\). Together with the first two coefficients and the middle harmonic atom this proves Theorem B. ∎

## 4. Boundary and reproducibility

The finite exact checks accompanying this paper reconstruct the full character decompositions, all Plancherel polynomial expansions, the interval sign bounds and integrated rational moments. The noncompact frequency and heat-time assertions follow from the analytic proofs, not from numerical quadrature. The classical spectrum and formal-degree theory is not claimed new: compare [*The differential form spectrum of quaternionic hyperbolic spaces* (2004)](https://www.sciencedirect.com/science/article/pii/S0007449704001149) and Miatello (1979). We searched the current 2025–2026 literature for these heat gamma inequalities; no matching statement was identified in that search, not an exhaustive proof of novelty. This result establishes neither all quaternionic dimensions nor general higher-rank/nonpositive curvature operator positivity. It is evidence for the protected heat conjecture with a reusable order on shifted spectral measures. Pointwise unshifted-density dominance is not an appropriate requirement for all packets.
