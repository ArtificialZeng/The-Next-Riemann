# Optimal linear cycle certificates on elliptic powers and boundary obstructions

**Original supporting proofs for CCNR.** All results here are unconditional; none uses a 2026 proof claim. Qualitative Hodge algebraicity for elliptic self-powers and similar products is classical. The point is uniform fixed-denominator degree control over varying elliptic curves, which is substantially different from generation by divisor classes on one fixed variety.

Throughout use the degree and norm of the main [CCNR manuscript](cm-cycle-norm-rigidity.md).

## 1. Intrinsic discrete norm and endpoint cases

For any ppav of dimension \(g\), the Hodge norm of an integral \((p,p)\)-class is discrete away from zero in a dimension-uniform sense, despite degenerations of the metric. Indeed the rational Lefschetz decomposition with \(L(\beta)=\theta\wedge\beta\) is determined by the symplectic lattice. Over a symplectic basis its projectors are fixed rational matrices depending only on \(g,p\). Write a Hodge class as a sum of \(L^j\beta_r\) with primitive \(\beta_r\) of degree \(2r\) and type \((r,r)\), \(p=r+j\). The primitive Hodge-star formula is
\[
 *L^j\beta_r=(-1)^r\,\frac{j!}{(g-2r-j)!}\,
      L^{g-2r-j}\beta_r .
\]
All coefficients, denominators, and matrices are fixed by the polarized integral cohomology. Consequently \(\|\alpha\|_\theta^2=\int_A\alpha\wedge *\alpha\) is a rational number with denominator dividing a constant depending only on \(g,p\). It is positive for \(\alpha\ne0\). The formula also proves the norm remains exactly constant along the Hodge locus of a fixed marked class. This is different from the norm of a general non-Hodge vector.

**Theorem 1.** CCNR holds uniformly in codimensions \(p=0,1,g-1,g\) on all ppav (not merely CM).

For the endpoints \(p=0,g\) take signed multiples of the entire variety or a point. They give a linear estimate with \(m=1\). For \(p=1\), represent the integral type-\((1,1)\) class by its constant real form, equivalently by a \(\theta\)-Hermitian operator \(S\) in a unitary frame, with \(\alpha(u,v)=\omega(Su,v)\). Its eigenvalues \(s_i\) are real, \(\|\alpha\|_\theta^2=\sum_i s_i^2\), and \(\int_A\alpha\theta^{g-1}=(g-1)!\operatorname{tr}_{\mathbb C} S\). Let \(N=\lfloor\|S\|_{\rm op}\rfloor+1\). Then \(\alpha+N\theta\) and \(N\theta\) are positive integral classes and hence are ample divisor classes by Lefschetz (1,1) and the Riemann bilinear relations. They admit effective divisors by Riemann–Roch and vanishing of higher cohomology of ample line bundles on an abelian variety. Their signed difference equals \(\alpha\). Their total degree is bounded by \(C_g(1+\|\alpha\|_\theta)\le C'_g\|\alpha\|_\theta\) for nonzero integral Hodge classes by the discrete norm fact above; zero uses empty cycles. This proves the desired inequality with \(m=1\). It also shows the norms of the two ample classes separately are \(O_g(1+\|\alpha\|_\theta)\).

For \(g\ge2,\ p=g-1\), the map \(L^{g-2}:H^2(A,\mathbb Q)\to H^{2g-2}(A,\mathbb Q)\) is an isomorphism by hard Lefschetz, with rational inverse respecting Hodge type. The matrix of \(L^{g-2}\) on the exterior algebra of a fixed principal symplectic lattice is integral, with nonzero determinant depending only on \(g\). Its inverse has a denominator cleared by a fixed integer \(m_g\). The inverse operator norm in the flat Hodge metric is dimension-bounded: every principal compatible metric is related to the fixed standard one by a real symplectic isometry and the operator is symplectic-equivariant. Thus \(\beta=m_g (L^{g-2})^{-1}\alpha\) is integral Hodge of degree two, with norm at most \(C_g\|\alpha\|\). Apply the divisor construction and intersect each effective divisor with \(g-2\) general translates of an effective theta divisor. General translates preserve class and give proper effective intersections. The resulting total degree is \(\int_A (D_++D_-)\theta^{g-1}\), hence still linear in \(\|\alpha\|\). The class represented is \(m_g\alpha\). For \(g=1\) the cases were endpoints. ∎

In these arguments a positive integral class may be represented by a particular ample line bundle; its effective representative need not have basepoint-free linear system. General translations suffice: the usual incidence dimension argument using the transitive translation action gives proper intersection for any finite list of subvarieties after independently generic translates. Empty intersections are allowed. For classes \(\beta_1,\ldots,\beta_p\) of effective divisors, their proper intersection has degree bounded by
\[
 |\int_A\beta_1\cdots\beta_p\theta^{g-p}|
 \le C_{g,p}\prod_i\|\beta_i\|_\theta ,
\]
since harmonic representatives and the volume form on a flat torus are constant and the wedge product is a bounded finite-dimensional multilinear operator in orthonormal coordinates.

## 2. Every codimension on elliptic self-powers, uniformly to the cusp

**Theorem 2 (uniform linear fixed-multiplier theorem).** Fix \(g,p\). There are positive integer \(m\) and \(C<\infty\), independent of the complex elliptic curve \(E\), such that every integral Hodge class \(\alpha\) on \(A=E^g\) with its product principal polarization admits effective integral algebraic codimension-\(p\) cycles with
\[
 [Z_+]-[Z_-]=m\alpha,\qquad
 \deg_\theta Z_++\deg_\theta Z_-\le C\|\alpha\|_\theta.
\]
This includes every CM and non-CM elliptic curve, arbitrary CM orders and all codimensions, including middle codimension in arbitrary-dimensional products. The cost grows at the optimal linear order by Lemma 1 of the main paper.

*Proof.* We give the tensor construction to control both arithmetic denominators and norms, not merely show rational divisor generation.

### 2.1 Fixed rational decomposition

Let \(L=H^1(E,\mathbb Z)\), a symplectic oriented rank-two lattice, and \(U=\mathbb Z^g\) indexing copies. In rational cohomology consider \(V=\Lambda^{2p}(L_{\mathbb Q}\otimes U_{\mathbb Q})\). Embed it equivariantly into \((L_{\mathbb Q}\otimes U_{\mathbb Q})^{\otimes 2p}\) using the antisymmetrizer divided by \((2p)!\); exterior projection composed with this embedding is identity. Fix a symplectic basis of \(L\) and the standard basis of \(U\). Group terms by their \(U\)-index lists; only finitely many lists depend on \(g,p\). Each coefficient in \(L_\mathbb Q^{\otimes 2p}\) is Hodge-circle invariant if \(\alpha\) is, since the circle acts only on \(L\). Their rational denominators are bounded by \((2p)!\), and the sum of their norms is bounded by a fixed constant times \(\|\alpha\|\).

For clarity we use rational Clebsch–Gordan decomposition of tensor powers of \(L\). It yields a fixed equivariant rational isomorphism from \(L_\mathbb Q^{\otimes 2p}\) into a direct sum of copies of \(\operatorname{Sym}^{2k} L_\mathbb Q\), \(0\le k\le p\). Only even highest weights occur because \(-I\) acts trivially. Moreover the reconstruction maps of each component are rational linear combinations of insertions of the symmetric \(2k\) input slots and \(p-k\) copies of the invariant alternating tensor \(\varepsilon=e_1\otimes e_2-e_2\otimes e_1\), followed by permutations/symmetrizations. Here is an elementary construction of the maps. Use recursively
\(\operatorname{Sym}^r L\otimes L=\operatorname{Sym}^{r+1}L\oplus\operatorname{Sym}^{r-1}L\) for \(r\ge1\): multiplication maps onto the first summand, split it by averaging the last slot; the second injection appends \(\varepsilon\) and symmetrizes the first \(r\) slots. The latter lies in the multiplication kernel, is nonzero on the highest-weight vector, and by dimension/irreducibility is exactly the kernel. The case \(r=0\) just tensors with \(L\). Induction yields the described insertions. This is also the special \(\mathrm{SL}_2\) invariant-pairing theorem. All rational coefficients of the intertwiners, and of their inverse projections, form a fixed finite list relative to standard monomial symmetric lattices.

Metric control is uniform even for highly elongated lattices: the metric on \(L_{\mathbb R}\) induced by the area-one elliptic metric has determinant one. Therefore an element of \(\mathrm{SL}_2(\mathbb R)\) is a linear isometry to the fixed Euclidean metric. Every equivariant reconstruction/projection map is conjugated by the corresponding isometries on its source and target. Its operator norm is consequently independent of \(E\), and the tensor/exterior normalization factors only depend on \(p\). In the decomposition, the integral \(\alpha\) now produces fixed-lattice rational components with denominators dividing some common integer \(D_0(g,p)\).

### 2.2 Control Hodge-circle invariants at every CM discriminant

The Hodge circle on \(L_\mathbb R\) is the rotation group of this oriented inner product. Over \(\mathbb C\), its weights on \(L\) are \(+1,-1\), so its fixed line in \(\operatorname{Sym}^{2k}L_\mathbb R\) is generated by \(Q^k\), where \(Q\) is an invariant positive quadratic tensor in \(\operatorname{Sym}^2 L_\mathbb R\). In an oriented orthonormal basis \(Q\) is a scalar multiple of \(X^2+Y^2\). If any nonzero rational component exists for \(k\ge1\), its invariant quadratic line is rational: for \(Q=aX^2+bXY+cY^2\) with \(a>0\), the ratios of the \(X^{2k-1}Y\) and \(X^{2k-2}Y^2\) coefficients of \(Q^k\) to its \(X^{2k}\) coefficient are \(kb/a\) and \(kc/a+\binom{k}{2}(b/a)^2\). A rational multiple of \(Q^k\) thus determines the rational ratios \(b/a,c/a\). If there are no such components, use only \(k=0\).

Choose the primitive integral polynomial \(Q=aX^2+bXY+cY^2\) with positive definiteness. Its symmetric tensor matrix is \(\left(\begin{smallmatrix}a&b/2\\ b/2&c\end{smallmatrix}\right)\); put
\(\Delta=4ac-b^2>0\), a positive integer. Under the area-one isometry its matrix becomes \((\sqrt\Delta/2)I\), as determinant is unchanged. Consequently the induced norm of \(Q^k\) is exactly \(c_k\Delta^{k/2}\) for a positive fixed constant \(c_k\) (depending only on the symmetric tensor normalization). By Gauss's lemma, the polynomial \(Q^k\) has integral primitive coefficients, so any component \(\lambda_{k,j}Q^k\) lying in the \(D_0^{-1}\)-scaled integral monomial lattice has \(\lambda_{k,j}\in D_0^{-1}\mathbb Z\). For \(k=0\) take \(Q^0=1\), \(\Delta^0=1\). Uniform equivariant norm control gives
\[
 \sum_{k,j}|\lambda_{k,j}|\Delta^{k/2}\le C_1(g,p)\|\alpha\|_\theta .
\]
Here the index \(j\) includes all multiplicity and \(U\)-index lists. If \(E\) is non-CM, a rational positive quadratic invariant would give a non-scalar rational Hodge endomorphism by contracting its symmetric matrix with the alternating form; on an elliptic curve such an endomorphism gives, after clearing denominators, a holomorphic lattice map, contradicting \(\operatorname{End}^0(E)=\mathbb Q\). Thus only \(k=0\) occurs, and the same estimates apply. The construction needs no special-case Hodge theorem.

### 2.3 Reconstruct by degree-two tensors at matching cost

Evaluate an inverse intertwiner on \(Q^k\) by symmetrizing \(k\) copies of \(Q\) in distinct slots. The reconstruction inserts \(p-k\) invariant \(\varepsilon\)'s; permuting output slots and applying the exterior projection with the fixed \(U\)-labels makes each term a wedge of \(k\) degree-two \(Q\)-type tensors and \(p-k\) degree-two \(\varepsilon\)-type tensors. Explicitly a \(Q\)-type factor for two copy labels \(i,j\) is a fixed choice of
\(\sum_{a,b}Q_{ab}(e_a\otimes u_i)\wedge(e_b\otimes u_j)\);
a factor may be zero if labels coincide. The \(\varepsilon\)-type factor uses its alternating coefficients. The list of slots and rational combinatorial coefficients is fixed solely by \(g,p\). Multiply \(Q\)-type factors by 2 to clear half-integers (put the matching powers of \(1/2\) in the fixed coefficients); \(\varepsilon\)-type factors are integral. Each factor is circle-invariant, hence a class of type \((1,1)\). Their norms are bounded by \(C\sqrt\Delta\) and \(C\), respectively, by equivariance and the orthonormal calculation in Step 2.2. All are integral divisor classes by Lefschetz (1,1).

Use the divisor decomposition of Theorem 1 on each nonzero factor into two effective ample classes, each of norm \(O(\sqrt\Delta)\) for \(Q\)-type and \(O(1)\) for \(\varepsilon\)-type, since \(\Delta\ge1\). Distribute each product of \(p\) such signed factors and intersect using general translations. By the intersection degree inequality, the total unsigned degree of this expression is \(O_{g,p}(\Delta^{k/2})\). The number of terms from distribution is at most \(2^p\), independent of \(E\). Zero factors contribute nothing.

Choose a single \(m=m(g,p)\) clearing all denominators in \(D_0^{-1}\), the reconstruction intertwiners, symmetric/exterior normalizations, and the powers \(1/2\) just described. Then the expression for \(m\alpha\) is an integer-signed combination of the effective intersections, and its total degree is at most
\[
 C_2(g,p)\sum_{k,j}|\lambda_{k,j}|\Delta^{k/2}
 \le C(g,p)\|\alpha\|_\theta .
\]
Collect positive and negative integer multiplicities into \(Z_+,Z_-\). All constants depend only on the dimensions of the fixed tensor representations and their fixed rational maps, not on the period of \(E\) or the primitive quadratic discriminant. This proves the theorem. ∎

Notice the sharp improvement relative to simply taking a basis of divisor products and using Cramer's rule in a discriminant-dependent Gram matrix: those determinants would generally introduce powers of \(\Delta\) in both the multiplier and the coefficient bound. The \(\mathrm{SL}_2\) reconstruction matches the cost of each irreducible component before introducing denominator-clearing, and so yields a fixed multiplier and linear rather than polynomial degree cost. This is essential for the strong CCNR model.

### 2.4 A nontrivial middle-degree scaling calculation

On \(E^4\) with a CM quadratic invariant \(Q\) as above, let \(D_{12}\) and \(D_{34}\) be the integral \(2Q\)-type divisors coupling the disjoint pairs of factors. In area-one orthonormal frames \(2Q\) has matrix \(\sqrt\Delta I\). Each cross-pair degree-two form therefore has squared norm \(2\Delta\), and Hermitian eigenvalues on its two elliptic coordinates \(\pm\sqrt\Delta\) (trace zero and squared norm \(2\Delta\)). The degree-four Hodge class
\[
 \alpha=D_{12}\wedge D_{34}
\]
is nonzero and has \(\|\alpha\|_\theta=2\Delta\) by orthogonality of the two factor pairs. On each \(E^2\) block choose \(N=\lfloor\sqrt\Delta\rfloor+1\), split \(D\) as \(D+N\theta_{\rm block}-N\theta_{\rm block}\). Both positive divisors have block degree \(2N\). Their external products give four effective codimension-two cycles in \(E^4\); each has total polarization degree \(2(2N)(2N)=8N^2\) since the square of the product polarization restricts to mixed term \(2\theta_{12}\theta_{34}\). Thus \(D_{\theta,1}(\alpha)\le 32N^2=O(\Delta)=O(\|\alpha\|)\) while Lemma 1 gives \(D_{\theta,1}(\alpha)\ge4\Delta\). This explicit middle-degree example nontrivially varies with the CM discriminant, and tests the exact exponent of the theorem. It is not an exotic Hodge class outside the divisor-generated ring; those classes remain the main risk of extrapolating to all CM higher-dimensional abelian varieties.

## 3. A distinct exact multi-field calibration

**Theorem 3.** Let \(A=\prod_{i=1}^g E_i\) with product principal polarization, where the CM elliptic curves \(E_i\) have pairwise distinct imaginary-quadratic CM fields \(K_i\). Then for every integral codimension-\(p\) Hodge class \(\alpha\) write \(\alpha=\sum_{|I|=p}a_I e_I\), where \(e_i\) is the degree-two principal class on factor \(i\), and \(e_I=\prod_{i\in I}e_i\). These form an integral basis of Hodge classes; precisely
\[
 D_{\theta,1}(\alpha)=(g-p)!\sum_{|I|=p}|a_I|,\qquad
 \|\alpha\|_\theta^2=\sum_{|I|=p}a_I^2.
\]
Thus the strong law holds with multiplier 1 and \(C_{g,p}=(g-p)!\sqrt{\binom gp}\).

*Proof.* Each \(H^1(E_i)\) has norm-one CM torus \(\mathrm{Res}^1_{K_i/\mathbb Q}\mathbb G_m\) as its Hodge group. The direct sum's Hodge group is a rational subtorus of the product, considered over the finite Galois compositum of these fields. The Hodge circle cocharacter has components \((\pm1,\ldots,\pm1)\) (choose the signs as 1 by selecting the local generator). Its Galois translates give all vectors \((\chi_1(\sigma),\ldots,\chi_g(\sigma))\) in these coordinates, with \(\chi_i\) the distinct quadratic characters. Orthogonality of distinct characters shows the rational span is the entire \(g\)-dimensional cocharacter space (sum after multiplication by each \(\chi_i\)). Hence the Hodge group equals the full product torus. In the exterior/Künneth algebra each \(H^1(E_i)\) has two opposite nonzero weights; only its degree-zero and degree-two parts are invariant. Independent factors force the stated product basis. Their integrality and norm follow from the product lattice and area-one factor metrics.

For an effective codimension-\(p\) cycle \(Z\), the coefficient of \(e_I\) in its class is \(\int_Z e_{I^c}\), which is nonnegative because the pullbacks of the elliptic area forms are semipositive and their wedge evaluates nonnegatively on complex \((g-p)\)-planes. The degree equals \((g-p)!\sum_I a_I\) for that effective class. Thus for a signed effective representation of \(\alpha\), the degree sum is at least \((g-p)!\sum|a_I|\). Take signed sums of coordinate subtori defined by fixing the \(E_i\) factors in \(I\) at the origins; their classes are \(e_I\) and they attain the lower bound. ∎

This is genuinely multidirectional: the space has dimension \(\binom gp\), and the quotient cycle degree is exactly an \(\ell^1\) norm whereas the Hodge metric is \(\ell^2\). The equality of these norms up to explicit constants is not being asserted for general CM tori.

## 4. Sharp unconditional early kill: degrees cannot be bounded independently of the class

**Theorem 4.** There are principally polarized CM abelian surfaces \(A_\ell\) with primitive integral Hodge divisor classes of norm \(\sqrt{2\ell}\), for integers \(\ell\to\infty\), such that every signed certificate of \(m\alpha_\ell\) has total degree at least \(2m\sqrt\ell\). Moreover no fixed-degree bound on effective divisors suffices to span their rational Hodge divisor spaces, even in dimension two with principal product polarization. For \(m=2\) the lower bound is sharp to additive \(O(1)\).

*Proof.* Let \(E=\mathbb C/(\mathbb Z+i\mathbb Z)\), \(E_\ell=\mathbb C/(\mathbb Z+i\ell\mathbb Z)\), both CM, with principal area-one polarizations. Set \(A_\ell=E\times E_\ell\) and denote by \(\phi:E_\ell\to E\) the degree-\(\ell\) isogeny induced by the identity complex coordinate; the lattices are nested with index \(\ell\). For every homomorphism \(E_\ell\to E\) the complex multiplier is \(a\in\mathbb Z[i]\) (because it maps 1 into the target lattice), and conversely each such \(a\) maps both source lattice generators into the target. The degrees of its nonzero members are \(\ell|a|^2\ge\ell\). In particular \(\phi\) is primitive in the homomorphism group. Under the product principal polarization, divisor classes correspond integrally to Rosati-symmetric endomorphisms (via the usual line-bundle homomorphism into the dual), and \(\alpha_\ell\) is the class of
\[
 S_\ell=\begin{pmatrix}0&\phi\\ \phi^\dagger&0\end{pmatrix}.
\]
This is primitive since its off-diagonal entry is primitive. One can also check the integral class directly via the integral pairing of \(H^1\) lattices. The adjoint satisfies \(\phi^\dagger\phi=\ell I\); in area-one unitary frames \(S_\ell\) has eigenvalues \(+\sqrt\ell,-\sqrt\ell\). The norm calculation \(\|\alpha_\ell\|^2=2\ell\) and degree trace formula follow from Theorem 1.

Every effective divisor class corresponds to a positive semidefinite Hermitian form: average its closed positive current under all translations to obtain the harmonic translation-invariant positive form in the same class. If positive semidefinite \(P,Q\) satisfy \(P-Q=mS_\ell\), test in the two unit eigenvectors for eigenvalues \(+\sqrt\ell,-\sqrt\ell\). Their nonnegative diagonal entries imply \(\operatorname{tr}(P)+\operatorname{tr}(Q)\ge2m\sqrt\ell\). In dimension two the degree of a divisor equals this trace. For \(m=2\), take \(P=N I+S_\ell,\ Q=N I-S_\ell\) with \(N>\sqrt\ell\) the next integer. These are positive integral symmetric endomorphisms corresponding to effective ample classes, their difference is \(2S_\ell\), and the sum degree equals \(4N=4\sqrt\ell+O(1)\). This matches the lower bound.

For the generator obstruction, every effective divisor corresponds to a matrix
\( \left(\begin{smallmatrix}a&f\\ f^\dagger&b\end{smallmatrix}\right)\)
with \(a,b\ge0\) and \(ab\ge\deg f\) (positive semidefinite determinant). If \(f\ne0\), then \(\deg f\ge\ell\), so its degree is \(a+b\ge2\sqrt\ell\). For fixed bound \(B\) and \(\ell>B^2/4\), all effective classes of degree at most \(B\) are diagonal two-dimensional classes. Yet the Hodge lattice has independent off-diagonal integral classes such as \(\alpha_\ell\). Thus such effectives cannot span the full rational Hodge lattice. This is an obstruction within the **CM** locus, not one depending on unresolved non-CM algebraicity. ∎

The bound in CCNR cannot discard the norm by only parameterizing dimension, codimension, polarization type or the number of Hodge directions. Moreover adding sign cancellations does not evade the linear cost: the two-sided trace-norm estimate applies to every integral signed decomposition.
