# Sharp variable-d calibrated lower bound and an integral positivity no-go

The Round XX family admits an exact norm computation for the entire exceptional plane. This round strengthens the geometric lower bound and proves that no stronger exponent can follow from the cone of integral strongly-positive Hodge classes alone. The latter cone is not the algebraically effective cone.

## 1. Exact complex-plane comass

Fix t,d and the flat principal metric. Reorder complex orthonormal coordinates so that the K eigenspace with eigenvalue s has two holomorphic and two antiholomorphic one-forms. Put
\[
 Ω=dz_1\wedge dz_2\wedge d\bar z_3\wedge d\bar z_4,
\]
where dz_j=dx_j+i dy_j for orthonormal real coordinates. Up to a constant phase, η=dΩ: its squared L² norm is 16d² by the determinant calculation, and Ω has squared norm 16. Absorb the phase in one coordinate. Thus any real Weil class \(\alpha=aA+bB\) is \(R\operatorname{Re}(e^{iφ}Ω)\) for some φ with \(R=\sqrt{d^2a^2+db^2}\); its squared norm is 8R².

Let a complex two-plane have a complex orthonormal frame v,w. Write the 4×2 complex matrix of its vectors in blocks X,Y (two rows each for the + and − eigenspaces). Then X*X+Y*Y=I₂. Evaluation on the real oriented orthonormal frame (v,Jv,w,Jw) gives, up to an overall sign,
\[
 Ω(v,Jv,w,Jw)=4\det X\,\overline{\det Y}.
\]
Indeed the J columns multiply each holomorphic row by i and each antiholomorphic row by −i; elementary column operations separate the two blocks with absolute determinant factor 4. Diagonalize the 2×2 Hermitian X*X, with eigenvalues λ₁,λ₂ in [0,1]; the eigenvalues of Y*Y are 1−λ₁,1−λ₂. Therefore its absolute value is
\[
 4\sqrt{λ_1(1-λ_1)λ_2(1-λ_2)}\le1.
\]
Equality holds exactly when X*X=Y*Y=I/2; these are graphs of unitary maps between the two complex two-dimensional eigenspaces, with determinant phase prescribed for equality of the real part. Such planes realize ±R for every phase φ.

For any effective complex surface Z, positivity and Wirtinger give
\[
 \left|\int_Z\alpha\right|\le R\,\operatorname{mass}(Z)=R\,\deg_\theta Z/2.
\]
If \([Z^+]-[Z^-]=m\alpha\), test by α itself (primitive middle real (2,2) Hodge star +1). The left side is m∫α²=8mR². Hence for nonzero α,
\[
 \boxed{D_{\theta,m}(\alpha)\ge16mR=4\sqrt2\,m\|\alpha\|.}
\]
In particular the B direction has lower bound 16m√d, compared to Round XX's general Euclidean norm bound 4m√(2d). All formulas are independent of t and d.

## 2. Strict inequality for algebraic representatives on a simple fourfold

Suppose a nonzero irreducible algebraic surface Z realizes equality in the preceding absolute-value estimate. On the smooth locus the tangent planes attain the same signed extremum everywhere: equality almost everywhere follows from integration of a continuous pointwise inequality, then equality everywhere by continuity. Orthogonal projection of a local lift in C⁴ onto either K-eigenspace is a holomorphic local biholomorphism because X and Y are invertible. Thus locally Z is a holomorphic graph F from one complex two-space to the other, with unitary differential dF at every point. Its holomorphic matrix entries must be constant: each column has constant squared norm one and the Laplacian of its squared norm is the sum of squared derivatives. Hence the local lift is open in an affine complex two-plane.

The inverse image of Z under the immersion of that entire affine plane into A is closed analytic and contains an open subset; it therefore contains the whole plane. Its translate through the origin is a connected immersed subgroup whose closure is a compact real subtorus. Since the closure is contained in Z, which has real dimension four, and contains the original four-dimensional tangent subspace, it has dimension four, is closed and J-invariant. It is thus a proper nontrivial complex subtorus of A, an abelian subvariety by the projective polarization. This contradicts simplicity of the explicit S4 CM fourfold. So every nonzero effective surface has strict inequality. For a signed representative at least one component is nonzero, giving
\[
 D_{\theta,m}(B)>16m\sqrt d.
\]
The two degrees must be equal since θ²α=0; hence total degree is an even integer. A convenient integer bound is \(D_{\theta,m}(B)\ge2(\lfloor8m\sqrt d\rfloor+1)\) (infinite cost included). Strictness at each d is not a uniform quantitative gap as d varies.

## 3. Sharp relaxation: real strongly-positive currents attain 16mR

Define the relaxed class norm by minimizing the total degree (twice total mass) over translation-invariant closed positive currents supported in the convex cone of oriented complex two-plane vectors on the flat torus, with difference Poincaré dual to mα. Equivalently these are strongly-positive real (2,2) forms, identified by the flat volume; finite convex combinations suffice because the plane Grassmannian is compact finite-dimensional. These forms are not assumed rational, integral or algebraic.

Take a maximizing graph plane for α and a minimizing graph plane obtained from it by a diagonal unitary phase changing Ω to −Ω. Average each oriented unit plane vector over the compact diagonal phase torus of angles obeying θ1+θ2−θ3−θ4=0. It preserves Ω and complex-plane positivity. To check the surviving terms, write a (2,2) form as a coefficient matrix in dz_I∧dbar z_J, |I|=|J|=2. Its phase character is 1_I−1_J. The only characters zero on the averaging torus are zero and ±(1,1,−1,−1). Thus the allowed forms are exactly the six coordinate pair products θ_iθ_j plus the real Weil plane. The two averaged graph currents have identical diagonal components because changing a phase does not change squared Plücker magnitudes. Their Weil components are opposite, with the orthogonal Weil direction zero by choice of graph determinant phase. Each has mass one and pairs with α by ±R. Their difference is therefore the Poincaré dual of \(\alpha/(4R)\), since ∫α²=8R². Multiplying both by 4mR gives a relaxed representative of mα of total mass 8mR and degree 16mR. Together with §1 this proves the exact relaxed optimum
\[
 D^{\mathrm{rel}}_{\theta,m}(\alpha)=16mR.
\]
We have determined the precise positive-cone obstruction including its scale; it is linear, not superlinear in the variable-d cusp. Enlargement to this cone is a mathematical relaxation only.

## 4. Even integral multiplier: lattice rounding still attains the relaxed exponent

More surprisingly, imposing integrality of the *strongly-positive class* does not create a superlinear obstruction either. Fix t. The diagonal six-dimensional real subspace spanned by θ_iθ_j has a full-rank integral lattice generated by divisor products independent of d in these embedding metric coordinates. Indeed for each r in R the cross trace form
\[
 E_r(a+sb,a'+sb')=\operatorname{Tr}\big(r(ab'-a'b)/f_t'\big)
\]
is an integral (1,1) class; its coordinates along the flat orthonormal factor Kähler forms are the real numbers σ_j(r), independent of d. The four power-basis vectors span the real diagonal degree-two space by the Vandermonde matrix of distinct embeddings. Their pair products span all six coordinate products. Choose six independent products of integral divisor classes; these give a full-rank lattice L in the real diagonal degree-four subspace. They need not be individually effective.

The optimal relaxed pair in §3 is \(C\pm m\alpha/2\), with common diagonal C. For even m the exceptional part ±mα/2 is integral. Round C to a nearest point C' in L using a fixed fundamental parallelepiped. Because the lattice coordinates are independent of d, the real coordinate errors along θ_iθ_j are bounded by constants depending only on t. Add a fixed integer N_t θ², where θ²=2∑_{i<j}θ_iθ_j, so that each of the six diagonal coordinate differences
\[
 C'+N_tθ²-C
\]
is nonnegative. This correction is itself strongly positive, because each coordinate pair product is the Poincaré dual of an oriented complex coordinate plane. Consequently
\[
 \beta^\pm=C'+N_tθ²\pm m\alpha/2
\]
are integral, strongly-positive Hodge classes, with difference mα. Their total degree, a linear functional of the common diagonal, is \(16mR+O_t(1)\), with a nonnegative bounded correction independent of d, α and even m. Formally for the optimum D^pos over integral strongly-positive Hodge classes:
\[
 16mR\le D^{\mathrm{pos}}_{\theta,m}(\alpha)\le16mR+C_t\qquad(m\ \mathrm{even}).
\]
For arbitrary positive m one may use the relaxed pair for 2m, round its common diagonal, and use that diagonal alone and its sum with mα (average and one endpoint); this yields ≤32mR+C_t. The even-m theorem is enough for the fixed-multiplier question.

Neither these integral classes nor the averaged oriented plane currents are algebraic effective cycles. Even qualitative rational Hodge algebraicity does not give positivity of effective algebraic representatives at such degrees. We do not apply King's theorem to these diffuse real currents: rectifiability/integral-current hypotheses fail. Thus this is an exact no-go against all proposed lower bounds depending solely on the strongly-positive integral Hodge cone. Any genuine refutation of CCNR by variable d must exploit the gap between this cone and actual algebraic effectiveness. That is a more precise open problem, not a proof of CCNR.

## 5. Relation to known positivity and cusp results

The Grassmannian determinant computation and the fixed-lattice rounding use standard calibrated and convex geometry; their application to the explicit CM cusp gives the constants above. [Debarre–Ein–Lazarsfeld–Voisin](https://arxiv.org/abs/1003.3183) distinguishes positivity cones in higher codimension on abelian varieties; no equality between algebraic effectiveness and strongly-positive forms is assumed here. If that link could be proved with a field-independent fixed-multiplier and controlled degree, the target upper bound would follow, but that is exactly the difficult missing input. See the [conductor-descent obstruction](conductor-descent.md) for a separate integral-algebraic restriction invisible in the cone.
