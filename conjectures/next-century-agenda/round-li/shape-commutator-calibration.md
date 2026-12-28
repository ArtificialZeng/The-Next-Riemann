# Shape-marked rotational Jacobi kernel and principal-commutator defect

Let M^n be closed connected smooth two-sided minimal immersed hypersurface in unit S^{n+1}, x position, ν normal, A=−dν, Δ=div grad, J=−Δ−(|A|²+n). Scalar normal variations, Hilbert projectors in L²(dV). Reversing normal reverses odd marks but not squared defects. Established antecedents: [Simons, Annals 1968](https://annals.math.princeton.edu/1968/88-1/p04), [Rivera weighted local Weyl laws, Thm2.2](https://arxiv.org/pdf/1801.07598), [Cheng–Yau 1977](https://doi.org/10.1007/BF01425237) (the order-two shape mark below equals the classical first Newton-transformation operator at H=0), [Perdomo 2002](https://doi.org/10.1090/S0002-9939-02-06451-1) Clifford classification from first stability eigenvalue. New deductions concern exact marked observables, not invention of these operators/theorems.

## 1. Universal rotational zero-mode frame

Define F=x∧ν∈Λ²R^{n+2} and C(x,y)=⟨F(x),F(y)⟩. |F|²=1. In a tangent orthonormal frame Δx=−n x and Δν=−|A|²ν by differentiating dν=−A, tracing, using div A=grad tr A=0 by Codazzi and tr A=0. Thus ΔF=−(n+|A|²)F; cross term −2Σe_i∧Ae_i=0 by symmetry. All bivector coordinates give rotational Jacobi zero modes. dF(X)=X∧ν−x∧AX with orthogonal summands, so
$$
d_xd_y C|_{diag}=g+A^2,qquad J_x C=J_y C=0,qquad C(x,x)=1.
$$
Here A² denotes its quadratic form. This is frame kernel, generally not full unweighted projector. Let R(v)=⟨v,F⟩ to L². RR* kernel C, G=R*R=∫F⊗F, tr G=Vol, range R⊂ker J. Operator inequality 0≤RR*≤||G||P_0≤Vol P_0. Positive finite-rank smooth difference expresses Gram sum, whose diagonal and mixed diagonal derivative are nonnegative. Thus P_0(x,x)≥1/Vol and d_xd_yP_0(w,w)|diag≥(g+A²)(w,w)/Vol, sharper denominator ||G||. Note A²=(n−1)I−Ric intrinsically by Gauss on this minimal sphere; second-derivative reconstruction is a concrete spectral encoding, not proof of literal independence of metric data.

## 2. Exact Clifford null-projector reconstruction

M=S^p(r)×S^q(s), p,q≥1,n=p+q, r²=p/n,s²=q/n, unit factors u,v, x=(ru,sv), ν=(su,−rv), principal a=−s/r,b=r/s. S=n, J=−Δ−2n. Bidegree eigenvalues E_k+F_l−2n, E_k=n k(k+p−1)/p, F_l=n l(l+q−1)/q. Degree harmonic multiplicity d_p(k)=binom(p+k,p)−binom(p+k−2,p) (binomial zero when upper<p; harmonic decomposition). Negative bidegrees just (0,0),(1,0),(0,1), since degree≥2 has energy>2n. Index n+3, null bidegree(1,1), nullity d₀=(p+1)(q+1). Zero kernel equals d₀/Vol×⟨u,u′⟩⟨v,v′⟩ by coordinate harmonic covariance. Direct wedge x∧ν=−Σu_i v_j e_i∧e′_j, so C=P_0(z,z′)/P_0(z,z) exactly.

For product geodesic γ_w(t) with initial w=w_p+w_q, normalized projector equals cos(αt)cos(βt), α=||w_p||/r, β=||w_q||/s. Its second derivative at zero −(α²+β²), fourth α⁴+6α²β²+β⁴. Thus **fourth derivative minus square of second =4α²β²**. Zero set is union of principal distributions; maximal linear subspaces in that set are exactly the two distributions, since a vector sum with both components nonzero has positive defect. Therefore full normalized Jacobi null kernel reconstructs principal splitting up to exchange even if p=q and A²=I (second derivative isotropic). This is not a scalar eigenvalue-list reconstruction. At the equator normalized projector ⟨x,x′⟩ gives identically zero quartic defect.

For f(A) a function on principal spectrum, differential mark D_f=−div(f(A)∇) diagonalizes in same bidegrees, eigenvalue f(a)E_k+f(b)F_l. Thus J and D_A recover energies by 2×2 system determinant b−a≠0, unique degree pairs and explicit multiplicities.

## 3. Exact high-energy mixed commutator and zero-defect geometry

For smooth real selfadjoint endomorphism B, define D_B=−div(B∇) and T_B=Sym∇B with lowered indices. This is differential (not a bounded multiplication mark); on finite J windows all products below are defined via regularity, not arbitrary unbounded operator traces. For P_Λ=1_{(-∞,Λ]}(J), geodesic normal coordinate symbol gives order-three commutator principal symbol −2i T_B(ξ,ξ,ξ) (scalar potential contributes lower order). Differentiated local Weyl law ([Rivera Thm2.2](https://arxiv.org/pdf/1801.07598), differential order6 for the product; harmless fixed positive shift of J) yields
$$
\lim_{\Lambda\to\infty}\Lambda^{-n/2-3}\Re\langle[J,D_B]P_\Lambda,[J,D_C]P_\Lambda\rangle_{HS}
=(2\pi)^{-n}\int_M\int_{|\xi|\le1}4 T_B(\xi^3)T_C(\xi^3)d\xi dV.
$$
Same with continuous spatial test χ inserted in energy integrals, by differentiated local Weyl density. Six-index unit sphere moment is sum over all 15 pairings divided by n(n+2)(n+4), from Gaussian Wick and radial sixth moment. Six all-cross pairings give 6⟨T_B,T_C⟩, nine remaining give 9⟨tr T_B,tr T_C⟩. Radial ∫_0^1 r^{n+5}dr=1/(n+6). Set
$$
c_n=24|S^{n-1}|/[(2\pi)^n n(n+2)(n+4)(n+6)].
$$
Cross limit is c_n∫(⟨T_B,T_C⟩+(3/2)⟨tr T_B,tr T_C⟩). For B=C=A, Codazzi gives fully symmetric ∇A and trace-free by minimality, hence exactly c_n∫|∇A|². With spatial χ recovers the measure |∇A|² dV. This exact leading law is unconditional; the asymptotic theorem is classical, not certified by finite checks.

Vanishing mixed A limit iff ∇A=0. [J,D_A]=0 implies same via principal cubic polarization; conversely parallel A yields constant eigenvalues/local parallel product, D_A weighted sum of factor Laplacians commuting with Δ, S constant. Parallel eigendistributions give mixed sectional curvature zero; Gauss yields ab=−1 for distinct eigenvalues, so at most two. Single eigenvalue minimal means A=0, image equator. Two eigenvalues with p a+q b=0. Set Y=(b x+ν)/(b−a), Z=(−a x−ν)/(b−a); dY,dZ are E_a,E_b projections, lengths² p/n,q/n, orthogonal. Ambient spans span(Y,E_a), span(Z,E_b) are constant: ambient derivative of E∈E_a lies in E_a+span(aν−x), and aν−x=a(b−a)Y, dY∈E_a; similarly other. Thus image local spherical product, open and closed by full rank/compactness, entire product; immersion may cover. For embedded connected M classification equator/Clifford, already related to classical rigidity. No inference of quantitative proximity merely from small defect.

## 4. Isoparametric principal-mark Gram and blind even marks

For a minimal isoparametric hypersurface, standard Cartan–Münzner angles λ_i=cot(θ+iπ/g), multiplicities periodic mod2, g=1,2,3,4,6 (see [Tang–Yan 2014](https://www.sciencedirect.com/science/article/pii/S002212361400086X) §2). Derive S=(g−1)n: odd g common multiplicity m, Σcot=g cot gθ via log sine product, minimality forces cot gθ=0, differentiated csc² sum g²; subtract g then multiply m. Even g=2r alternating m1,m2: minimal m1 cot rθ=m2 tan rθ, tan²=m1/m2, csc² weighted sum r²[m1 csc²(rθ)+m2 sec²(rθ)]=2r²(m1+m2)=gn. Subtract n. Simons identity ½ΔS=|∇A|²+nS−S² gives |∇A|²=n²(g−1)(g−2). Thus normalized A-defect per unit volume c_n n²(g−1)(g−2), zero g1,2, positive g3,4,6. Do not count the global A-defect as independent scalar spectral data on constant S: J's bottom=−(S+n), Weyl volume known, Simons gives global defect already from these.

Richer principal-block calculation: in principal frame h_ijk=(∇_k A)_ij vanishes when i,j in same block since eigenvalues constant; Codazzi full symmetry gives same whenever any two indices in same block. For smooth B=f(A) (f given on finite spectrum), if distinct blocks a,b then (∇_k B)_ij=s_ab h_ijk with s_ab=(f(λ_a)−f(λ_b))/(λ_a−λ_b) by differentiating moving frame. Thus T_B(i,j,k)=r_f(a,b,c)h_ijk on distinct triples, r_f=(s_ab+s_bc+s_ca)/3, zero otherwise. Trace-free, so cross-commutator leading Gram equals
$$
c_n\int_M\sum_{ijk}r_f(a,b,c)r_g(a,b,c)h_{ijk}^2 dV .
$$
Same spatially localized. For principal projector f indicator of individual eigenvalue this is an exact marked triple density.

Cartan minimal g=3 has λ=(−√3,0,√3), one unordered triple, elementary slopes r_f=(f(√3)−f(−√3))/(2√3). Therefore three principal-projector leading Gram is exactly (c_n·2n²·Vol/12) times [[1,0,−1],[0,0,0],[−1,0,1]], **rank one**. Central principal mark and every even f (not only A²) blind to nonparallel A at the leading cubic order; exactly functions with equal values at ±√3 vanish in this Gram. These marks need not commute at lower order. This identifies precise lost signed/principal-triple information beyond unmarked trace tests. No full higher-g spectrum or Chern proof claimed.

## 5. Four-block reconstruction: an exact simplex boundary and one missing marked equation

For constant distinct principal curvatures λ_a in increasing order and multiplicities m_a, set W_abc=Σ_{i∈a,j∈b,k∈c}h_ijk², indexed by unordered triples (full symmetry). The Ricci commutation constraints on principal pairs have the pointwise formula
$$
2\sum_{c\ne a,b}\frac{W_{abc}}{(\lambda_c-\lambda_a)(\lambda_c-\lambda_b)}
=m_a m_b(1+\lambda_a\lambda_b).
$$
To see it, in local principal frame h_{ii;j}=0. Differentiate covariantly: h_{ii;jj}=−2Σ_k Γ_{ji}^k h_{ik;j}=2Σ_k h_{ijk}²/(λ_k−λ_i), using h_{ik;j}=(λ_i−λ_k)Γ_{ji}^k and same-block zero. Codazzi interchanges the differentiated components so h_{ii;jj}−h_{jj;ii}=h_{ij;ij}−h_{ij;ji}=(λ_i−λ_j)K_{ij} by Ricci commutation (K=1+λ_iλ_j). Divide by λ_i−λ_j and sum the two principal blocks, obtaining the formula.

Set V_abc=(λ_b−λ_a)(λ_c−λ_a)(λ_c−λ_b)>0 for a<b<c, u_abc=W_abc/V_abc. After division by 2(λ_b−λ_a) these are precisely the oriented simplex boundary equations
$$
(\partial_2 u)_{ab}=m_a m_b(1+\lambda_a\lambda_b)/[2(\lambda_b-\lambda_a)] .
$$
Indeed ∂[abc]=[bc]−[ac]+[ab]. On the complete simplex with g vertices, contract at vertex 0 to see cycles are boundaries, rank ∂₁=g−1, rank ∂₂=binom(g−1,2), ker dimension binom(g−1,3). In particular g=4 pair equations leave exactly one homogeneous linear direction, generated by ∂[0123], signs (−,+,−,+) on 012,013,023,123.

**Theorem (g=4 pointwise reconstruction).** Known principal spectrum/multiplicities plus the localized leading commutator density for the minimum principal projector P_min determine all W_abc at each point, within the linear pair-equation system. Proof: divide its density by 6c_n to obtain Σ_{abc} V_abc r_min² u_abc (six permutations each triple). Put x=λ₁−λ₀<y=λ₂−λ₀<z=λ₃−λ₀. On triple (0,i,j) the coefficient is (v−u)(u+v)²/(9uv), u,v the two positive differences, while 123 gives zero. Along generator (−,+,−,+) this linear functional changes by
$$
\frac{(y-x)(z-x)(z-y)(x+y+z)}{9xyz}>0 .
$$
Expansion proves identity, so one extra measured equation removes the sole null direction. Localization of §3 gives density pointwise because smooth coefficients and equality against all continuous tests. This is an exact marked inverse problem even on possibly nonhomogeneous isoparametric examples. Pair constraints alone have one real linear freedom; no claim that two genuine hypersurfaces realize different values on that line, nor that positivity/extra geometric constraints could not fix it. This is not a general Chern classification.
