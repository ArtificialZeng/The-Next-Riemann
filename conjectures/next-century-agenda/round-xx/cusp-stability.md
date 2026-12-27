# Integral cusp stability in codimension two

The flat metric and unnormalized degree are as in CCNR. It is useful to divide the degree by (g−2)! when considering codimension two; then the degree of an effective cycle is its flat volume. All conclusions below concern actual integral signed cycles, not rational approximations of calibrated forms.

## 1. Exact, non-diagonal, unbounded-isogeny cusp

Let \(E_{\ell i}=\mathbb C/(\mathbb Z+\ell i\mathbb Z)\), \(E_i=\mathbb C/(\mathbb Z+i\mathbb Z)\), \(\ell\in\mathbb Z_{>0}\). The identity on C induces an isogeny \(\phi:E_{\ell i}\to E_i\) of degree \(\ell\). Let \(S=E_{\ell i}\times E_i\) with product principal polarization \(\theta=\theta_1+\theta_2\), and let
\[
 D=[\Gamma_\phi]-\ell\theta_1-\theta_2.
\]
The graph intersects the two factor polarizations in degrees 1 and ℓ, so D is a pure mixed integral divisor class. Its flat Hermitian matrix has zero diagonal and off-diagonal entry of magnitude \(\sqrt\ell\) in area-one orthonormal coordinates; equivalently, \(D^2=-2\ell\) and \(\|D\|^2=2\ell\). Here the graph class has sign choice irrelevant to all estimates.

We claim
\[
 \boxed{\ D_{\theta,1}(D)=2\lceil2\sqrt\ell\rceil.\ }
\]
For any effective divisors whose class difference is D, their translation-average currents are positive semidefinite Hermitian forms with equal nonnegative integral diagonals a,b. The off-diagonal lattice is \(\sqrt\ell\,\mathbb Z[i]\): a morphism \(E_{\ell i}\to E_i\) is multiplication by a Gaussian integer, since the source contains 1, and every such integer works. Thus at least one of the two off-diagonals has magnitude at least \(\sqrt\ell\). Positivity forces ab≥ℓ, hence total degree \(2(a+b)\ge2\lceil2\sqrt\ell\rceil\).

For equality put \(s=\lceil2\sqrt\ell\rceil,\ a=\lfloor s/2\rfloor,\ b=\lceil s/2\rceil\). Then ab≥ℓ. Choose the two matrices with these diagonals and off-diagonals respectively the entry of D and zero. They are integral numerical divisor classes and positive semidefinite. Every such class on an abelian variety admits an effective representative: if positive definite, apply Kodaira vanishing and Riemann–Roch for the ample line bundle; if semidefinite, the rational kernel of its integral alternating form is J-invariant, so quotient by the resulting subtorus. The descended integral positive definite form is an ample class, pull its effective representative back (the zero class permits the zero cycle). This proves equality.

With \(X=S\times F\) for any elliptic curve F, set \(\alpha=D\boxtimes[pt_F]\), a mixed codimension-two class. Both norm and optimal signed degree are unchanged: the upper bound is obtained by taking products with the point; the projection \(X\to S\) pushes any signed curve certificate forward to D and cannot increase degree, since \(\theta_X\ge\pi_S^*\theta_S\). Consequently
\[
 \frac{D_{\theta_X,1}(\alpha)}{\|\alpha\|}=\frac{2\lceil2\sqrt\ell\rceil}{\sqrt{2\ell}}\to2\sqrt2.
\]
This is an actual Siegel-moduli cusp as \(\ell\to\infty\); the shortest flat lattice vector in \(E_{\ell i}\) tends to zero. The naive graph-minus-coordinate certificate has degree \(2(\ell+1)\), which is superlinear in the norm. The optimal norm avoids the blow-up, even without a denominator.

## 2. All mixed blocks for a large class of elliptic products

**Theorem.** Let \(X=\prod_{i=1}^gE_i\) have the product principal polarization, and suppose every elliptic isogeny class occurs at most three times among the factors. Then for every integral codimension-two Hodge class
\[
 D_{\theta,1}(\alpha)\le (g-2)!\sqrt{\binom g2+32g\binom{g-1}{2}+16384\binom g4}\,\|\alpha\|_\theta.
\]
All CM orders and periods may vary independently, including cusp degeneration. In dimension 3 the hypothesis is automatic. The result also includes non-CM factors.

Proof. Use the integral Künneth decomposition of \(H^4(X)\): each degree pattern is a direct saturated lattice summand, Hodge-stable, and orthogonal in the flat metric. Only 2+2, 2+1+1, and 1+1+1+1 occur. The Hodge group of a product of elliptic curves is the product of the Hodge groups for distinct isogeny classes, acting diagonally on repeated copies (classical [Imai, 1976](https://projecteuclid.org/journals/kodai-mathematical-seminar-reports/volume-27/issue-3/On-the-Hodge-groups-of-some-abelian-varieties/10.2996/kmj/1138847263.pdf)). For non-CM groups this follows from the absence of a diagonal identification unless there is a Hodge isogeny; for CM groups the different imaginary quadratic characters are independent as rational Galois modules; mixed CM and semisimple factors cannot have a common quotient. In particular each isogeny-class factor contains the central −1 acting on its H¹. Any odd count of degree-one slots in a group has zero invariants.

For a 2+2 block, the scalar multiple of a coordinate subvariety supports the whole class at normalized cost equal to the absolute coefficient, its norm.

For a 2+1+1 block, the two degree-one slots must come from one isogeny class. Regard the mixed Hodge class as a traceless Hermitian integral divisor on their coordinate abelian surface. Its eigenvalues are ±a, norm \(\sqrt2 a\), with \(a^2=-D^2/2\in\mathbb Z_{>0}\) for nonzero D. Pick \(k=\lfloor a\rfloor+1\le2a\). Both \(D+k\theta_S\) and \(k\theta_S\) are ample and effective (RR), degrees \(2k\) apiece. The signed normalized cost is ≤\(8a=4\sqrt2\|D\|\). Take the product with a point in the degree-two factor and all unused factors. Normalized degree and norm are unchanged.

For 1+1+1+1, the multiplicity hypothesis and central −1 imply a nonzero pattern must consist of two pairs from different isogeny classes. For each mixed pair let L be its integral divisor Hodge lattice inside \(H^1(E_i,\mathbb Z)\otimes H^1(E_j,\mathbb Z)\); it has rank ≤2 by the elliptic endomorphism description (1 non-CM, 2 CM). The independent Hodge-group factors give precisely \(L_\mathbb Q\otimes M_\mathbb Q\) as the rational invariant space. The integral invariant lattice is exactly L⊗M: both L and M are saturated kernels of rational Hodge projections in free lattices, so choose abstract integral direct complements and intersect the tensor decomposition. No discriminant denominator appears.

Pick Gauss-reduced bases of the pair lattices (rank at most 2). For rank 2 a shortest-vector reduced basis satisfies \(|\langle b_1,b_2\rangle|\le\|b_1\|^2/2\le\|b_1\|\|b_2\|/2\), so the normalized Gram matrix has least eigenvalue at least 1/2. For rank 1 this is trivial. Write the four-slot class \(\alpha=\sum a_{ij} b_i\otimes c_j\) with integral coefficients. The normalized tensor Gram matrix has least eigenvalue ≥1/4. Cauchy–Schwarz gives
\[
 \sum|a_{ij}|\|b_i\|\|c_j\|\le2\sqrt{rs}\|\alpha\|\le4\|\alpha\|.
\]
Use the preceding signed divisor certificates for the two surfaces, multiply both differences and collect positive and negative products. The normalized degree of the product of effective curves in the two surfaces is the product of their normalized degrees, by the binomial expansion of the polarization. Thus each tensor basis term costs at most \(32\|b_i\|\|c_j\|\), total ≤128||α||. Product with all remaining factors preserves normalized degree. This proves the block estimates.

Finally sum over at most \(\binom g2\), \(g\binom{g-1}{2}\), \(\binom g4\) respective patterns, applying weighted Cauchy–Schwarz to the orthogonal decomposition. Restore the factorial in the original degree normalization. QED.

For g=3 the constant is \(\sqrt{99}\). More generally Round XIX already handles any ppav in codimension g−1, so the important extension here is the genuinely four-degree-one block in g≥4 with independently varying isogenies, not the g=3 case alone. The all-four-same-isogeny-class but heterogeneous-orders case does not follow by this factorization; the equal-factor case is handled by Round XIX. Nonproduct polarizations and higher-dimensional simple CM cusp degenerations remain open.

### Simultaneous four-slot cusp

Use S above and \(T=E_{m i\sqrt2}\times E_{i\sqrt2}\). In the second pair the analogous identity isogeny has degree m and off-diagonal morphism lattice \(\sqrt m\,\mathbb Z[i\sqrt2]\), of least nonzero magnitude \(\sqrt m\) (verify both generators in the period lattices). For \(\alpha=D_\ell\boxtimes D_m\) the norm is \(2\sqrt{\ell m}\). Product of the exact two surface certificates bounds normalized signed degree by
\[
 4\lceil2\sqrt\ell\rceil\lceil2\sqrt m\rceil.
\]
Conversely the parallel form \(\alpha\) has absolute evaluation ≤\(\sqrt{\ell m}\) on any oriented complex two-plane of volume one. To see this, diagonalize the pair Hermitian matrices: the wedge has coefficients ±√(ℓm) on coordinate complex two-planes with one from each surface, and zero on the other coordinate planes. Its value on a plane is the weighted sum of these coefficients with weights the squared Plücker minors of the orthonormal complex frame, totaling one by Cauchy–Binet. Its self-pairing is 4ℓm. Testing the signed currents gives normalized degree ≥\(4\sqrt{\ell m}\), an explicit linear lower bound. The ratio of unnormalized degree to norm therefore stays bounded independent of both cusp parameters. Do not claim the product upper bound is minimal.

## 3. Exact product transfer of exceptional classes along arbitrary cusps

Let A be a ppav of dimension a, B any ppav of dimension b, and \(X=A\times B\) product polarized. For an integral Hodge class \(\alpha\) of codimension p on A, p≤a, we have
\[
 \|\pi_A^*\alpha\|_X=\|\alpha\|_A,\quad
 D^X_{\theta_X,m}(\pi_A^*\alpha)=\frac{(a+b-p)!}{(a-p)!}\,D^A_{\theta_A,m}(\alpha).
\]
The upper inequality follows by taking the product of each effective certificate with B; normalized degree is multiplicative since B has normalized volume one. For the lower inequality restrict each effective cycle to a general fiber A×{b₀} of projection to B. Non-dominant components miss the fiber; dominant components have effective proper fibers and cohomology equals the restriction (generic flatness and algebraic intersection). The fiber degree is precisely the pairing against \(\theta_A^{a-p}\theta_B^b/b!\). In the full degree expansion all terms are nonnegative, including this term multiplied by \(\binom{a+b-p}{b}b!\). This gives the lower inequality and handles also infinite costs. Norm equality follows from the volume-one flat product. Non-divisor-generation is preserved: pulling back along the fiber inclusion takes any product of divisors to a product of divisors on A.

In particular append arbitrary degenerating CM elliptic factors to the genuine exceptional simple CM fourfold of the companion manuscript. Its exceptional Weil plane retains the fixed multiplier 32 and, after the explicit dimension factorial, its uniform linear certificate throughout those product cusps. This tests a real exceptional class, though a pulled-back one; it does not establish control on every class mixing a simple degenerating CM fourfold with other factors. The heterogeneous four-slot theorem and this exact identity address different cusp mechanisms.

## 4. Literature and conclusion

Classical Lefschetz (1,1), Imai product Hodge groups, Riemann–Roch and lattice reduction are the only external mathematical inputs. Contemporary work on integral Hodge lattices of elliptic powers (e.g. [December 2026 manuscript](https://zenodo.org/records/21778251)) concerns integral generation, not the uniform signed-degree/norm estimates derived here; no reliance on the new manuscript. The 2025–26 Markman results concern rational algebraicity, not uniform quantitative certificates. The global cusp problem for arbitrary CM ppav and arbitrary nonproduct polarizations is not resolved; these exact positive families do not certify CCNR. The head-on variable imaginary-quadratic-field exceptional degree test remains the highest-leverage falsifier.
