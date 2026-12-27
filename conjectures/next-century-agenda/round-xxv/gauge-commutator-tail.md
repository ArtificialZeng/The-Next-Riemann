# Nonabelian local commutator rigidity and the massless weak-coupling tail

**Status:** exact unconditional finite-box/iterated-limit theorem for pure compact lattice Wilson measures, in particular both U(1) and SU(N). The local diagnostic genuinely distinguishes the Lie bracket (not scalar spectrum). The infrared result is a no-go for an overly uniform lattice-unit estimate, not a proof or refutation of physical Yang–Mills mass gap, continuum existence, or confinement. Classical gauge/Laplace inputs are explicit; the quantitative local combination is a supporting result with uncertified priority.

## 1. Statement and normalization

Let Λ_L be a finite contractible cubical subcomplex of Z^d (free boundary boxes or the small examples below), d≥2. For oriented links U_e∈G, with reversed orientation inverse, use normalized Haar measure and Wilson density proportional to

    exp(−β S₀),   S₀=Σ_p (N−Re Tr U_p),

where G=SU(N), N≥2, or G=U(1) with N=1 in its defining representation. Count each plaquette once with a fixed orientation. Lie-algebra real inner product is ⟨X,Y⟩=−Re Tr(XY), no 1/N. Write d₁ for lattice coboundary on one-cochains. P_L is the orthogonal projection onto exact real 2-cochains. The two local observables are

    E_β(p)=β(N−Re Tr U_p),
    Q_β(p,q)=β²(N−Re Tr(U_p V_q U_p^{-1} V_q^{-1})),

where V_q transports the holonomy of q to the base point of p by a fixed path (in infrared calculation below this is a single perpendicular link). Both are gauge invariant. For U(1), Q_β=0 identically. For SU(N), for any pair of distinct plaquettes, with c=P_pp,d'=P_qq,e=P_pq,

    lim_{β→∞} E Q_β(p,q) = N(N²−1)(cd'−e²)>0.               (1)

In particular this distinguishes nonabelian structure by an actual locally transported commutator, not merely the number of Gaussian components. For the parallel 12-plaquettes p at 0 and q one step along e₃ in increasing free boxes in d≥3, even this nonabelian observable has a positive polynomial connected correlation tail in the iterated weak-coupling and infinite-volume limit. We compute its constant below.

## 2. Finite box Gaussian limit, with gauge and moments

Fix a spanning tree T and root. Gauge-transform uniquely with the root group element fixed to identity so all T links are identity. Haar invariance (sequential change of variables along T, then multiplication of the remaining independent Haar links) factorizes the tree gauge variables from the remaining independent links; a gauge-invariant observable can be integrated in tree gauge. In this gauge S₀≥0, and a zero means all plaquettes identity, hence flat on the simply connected box. The remaining links are then identity by tree gauge, the unique minimum. On the compact remaining configuration space the complement of any fixed neighborhood has a positive action gap.

Use exponential coordinates A_e∈g on the remaining links, zero on tree links. Haar density is smooth positive near the origin. Log U_p=d₁A+O(||A||²), and N−Re Tr exp X=||X||²/2+O(||X||⁴) for skew-Hermitian X. Thus the Hessian of S₀ is d₁*d₁ restricted to the tree-gauge subspace. This is positive definite: d₁A=0 gives A=d₀φ since H¹=0, zero increments on the tree force φ constant, hence A=0. Rescale B=√β A; elementary Laplace expansion gives convergence in all fixed polynomial moments of B to the centered Gaussian with inverse-Hessian covariance. Indeed local domination is C exp(−c||B||²), and the fixed complement contributes exponentially small mass relative to normalizing β^{-D/2}; the observables scaled here grow only polynomially in β outside the chart. These statements are at each FIXED finite box, not uniform in L.

The scaled curvature F=d₁B has covariance P_L⊗Id_g: the restriction of d₁ to tree gauge has the same image as full d₁ (subtract a gradient to zero out a tree), so d₁(d₁*d₁)^{-1}d₁* is the orthogonal projection. It follows jointly in moments that

    E_β(p) → ½||F_p||²,
    Q_β(p,q) → ½||[F_p,F_q]||².

For Q, BCH gives log of the holonomy commutator equal to [d₁A_p,d₁A_q]+O(||A||³), including transportation, whose adjoint conjugation is I+O(||A||) for fixed paths in tree gauge. Local Q_β≤Cβ²||A||⁴, enabling moment convergence by domination. For E no analogous path is needed. By Wick's rule

    lim Cov(E_β(p),E_β(q))=(dim g/2)P_pq².                  (2)

For Q, write independent standard Lie-algebra Gaussians X,Y and decompose F_p=√c X, F_q=e X/√c+√(d'−e²/c)Y. Then [F_p,F_q]=√(cd'−e²)[X,Y]. For SU(N), an orthonormal skew-Hermitian traceless basis T_a satisfies Σ T_a X T_a=−Tr(X)I+X/N and Σ T_a²=−(N²−1)I/N (take the full u(N) trace-orthonormal basis and remove iI/√N). Expanding the double commutator gives Σ[T_a,[T_a,X]]=−2N X for traceless X; pairing gives Σ||[T_a,X]||²=2N||X||². Thus E||[X,Y]||²=2N(N²−1), proving (1). For distinct plaquettes the boundary row functionals on C¹ are linearly independent: the oriented edge boundary vectors are distinct with distinct support, hence not proportional. They vanish on gradients; tree gauge preserves independence. Their Gaussian covariance minor is therefore positive definite, giving strict positivity.

Two exact nondegenerate calibrations: (a) two adjacent plaquettes of a rectangular planar complex, where d₁ is onto C² and P=I, so E Q→N(N²−1), equal to 6 for SU(2); (b) the six faces of one 3-cube, with P=I−nnᵀ/6, n_i=±1 the oriented cube relation. Then c=d'=5/6,e=±1/6 and cd'−e²=2/3, hence E Q→(2/3)N(N²−1), equal to 4 for SU(2). U(1) gives zero in both examples, though its energy limit is nontrivial. These are geometric, gauge-invariant, finite models, not surrogate static spectra.

## 3. Infinite free-box projection limit and axial coefficient

Let Λ_L exhaust Z^d. Contractibility gives im d₁=ker d₂ in finite boxes. For any compactly supported 2-cochain f extend P_L f by zero to the full lattice. This sequence is bounded in ℓ². Any weak subsequential limit z is closed by testing d₂ on finitely supported cochains, and satisfies ⟨z,d₁a⟩=⟨f,d₁a⟩ for all compactly supported 1-cochains a. Fourier transformation on full ℓ² gives coboundary q∧ with q_j(k)=e^{ik_j}−1. For q≠0 the exterior complex is exact (contract with conjugate q divided by |q|²), so the kernel equals the closed image of d₁ since the exceptional k=0 has measure zero. Thus z=P_∞ f uniquely; the finite-box entries converge pointwise. The infinite orthogonal projector on exact curvature has multiplier (q∧ι_{conj q})/|q|². In particular for two 12-plaquettes displaced by x, its scalar same-orientation entry is the inverse Fourier coefficient of

    (|q₁|²+|q₂|²)/Σ_j |q_j|².

The diagonal entry c=P(0)=2/d by symmetry. The multiplier is discontinuous at k=0 (directions e₁ vs e₃ for d≥3); exponential decay would force continuity. More precisely, for axial displacement ne₃, integrate k₃ first. Put A=Σ_{j≠3}(2−2cos k_j), B=(2−2cos k₁)+(2−2cos k₂), γ(A)=arcosh(1+A/2). The elementary Fourier series for (A+2−2cos k₃)^{-1} (sum two geometric series with r=e^{-γ}) gives

    P(ne₃)=∫_{[-π,π]^{d−1}} B e^{-nγ(A)}/sqrt(A(A+4)) · dk_⊥/(2π)^{d−1}.  (3)

The integrand is nonnegative, positive on an open set. Rescale k_⊥=y/n. On the full cube A≍|k_⊥|², γ(A)≳|k_⊥|, B/sqrt(A(A+4))≲|k_⊥|. Thus dominated convergence by C|y|e^{-c'|y|} yields

    n^d P(ne₃) → (2π)^{−(d−1)}∫_{R^{d−1}} (y₁²+y₂²)/(2|y|)e^{−|y|}dy
               = |S^{d−2}| Γ(d−1)/(2π)^{d−1}=2/|S^{d−1}|=:c_*.

The radial integral uses the angular averages y_i²=|y|²/(d−1). In d=4, c_*=1/π². By (2) the scaled plaquette energy covariance in the iterated limit is asymptotic dim(g)/(2π⁴)·n^{-8}, both for SU(N) and U(1). This is a gauge-invariant algebraic tail, not a colored gauge-dependent propagator.

## 4. A genuinely nonabelian local observable also has the exact polynomial tail

Fix d≥3 and the two plaquettes p,q=p+e₃, transporting on a single link, and their translated pair by ne₃. All are compact local observables; their support separation is n−O(1). Let e=P(e₃); (3) gives e>0 and ∫ multiplier·(1−cos k₃)>0 gives e<c. For a pair of curvatures the scalar covariance matrix is Σ=[[c,e],[e,c]]. Whiten the pair (X,Y)=Σ^{-1/2}(F_p,F_q) to independent standard Gaussians in g. Since the bracket is alternating, [F_p,F_q]=det(Σ^{1/2})[X,Y]. Thus the limiting local Q=(c²−e²)H/2, H=||[X,Y]||².

Gaussian Hermite decomposition of H, a polynomial bidegree (2,2), is

    H=2N dim g +2N(:||X||²:+:||Y||²:)+H₄,

where colons subtract the expectation and H₄ is purely fourth Gaussian chaos. Indeed the conditional expectation given X is 2N||X||² by the Casimir identity, similarly for Y; odd components vanish by separate sign symmetry. This accounts for all degree-two terms. For the translated whitened pair X',Y', its per-color cross-covariance matrix is

    C(n)=Σ^{-1/2} (P((n+b−a)e₃))_{a,b=0,1} Σ^{-1/2}
         ∼ c_* n^{-d} u uᵀ,  u=Σ^{-1/2}(1,1)ᵀ.

Different Gaussian chaos orders are orthogonal even between these jointly Gaussian pairs, and the Wick-ordered fourth covariance is O(||C(n)||⁴) since each Wick pairing must go across the two factors. The exact degree-two covariance of the centered sums of squares is 2 dim(g)||C(n)||_F² by Wick. Therefore

    Cov(Q(p,q),Q(p+ne₃,q+ne₃))
      ∼ 2 dim(g) N²(c²−e²)² c_*² ||u||⁴ n^{−2d}
       = 8 dim(g) N²(c−e)² c_*² n^{−2d} >0,

as ||u||²=2/(c+e). In d=4 c=1/2,c_*=1/π², giving exact coefficient 8(N²−1)N²(1/2−e)²/π⁴. Here e is explicitly given by (3) at n=1. For U(1) the same commutator observable is identically zero at every β and L, not just leading order. Thus nonabelian local interaction is genuinely detected and itself has a polynomial Gaussian covariance tail.

## 5. Precise uniformity no-go, not a mass-gap counterexample

Suppose for all β≥β₀ and all free cubes a connected covariance of the scaled energy (or, for SU(N), the scaled two-plaquette commutator) were bounded by C exp(−m dist) with fixed C,m>0 in **lattice units**. Take β→∞ first at every fixed box, using moment convergence, then enlarge the box, using projection convergence. The two displayed axial asymptotics yield strictly positive multiples of n^{-2d}, contradicting the bound. Therefore no such uniform exponential lattice-unit estimate holds for either energy, or even for this specifically nonabelian commutator in SU(N). This is consistent with the physical mass gap: a physical mass M corresponds to lattice mass Ma→0 as lattice spacing a→0, and the iterated β,L,n limits here are deliberately not the interacting renormalization trajectory. One cannot infer physical masslessness, physical confinement, or a continuum limit by interchanging them. Likewise no proposed universal bridge that assumes a lattice-unit gap independent of β and volume can be correct for these observables.

## Literature firewall

The lattice weak/strong coupling distinction and Gaussian/free-field limits are longstanding. [Osterwalder–Seiler](https://doi.org/10.1016/0003-4916(78)90039-8) establish transfer positivity and strong-coupling confinement/analyticity in their setting. [Guth, 1980](https://doi.org/10.1103/PhysRevD.21.2291) proves the 4D U(1) Villain weak-coupling Coulomb phase; Fröhlich–Spencer's 1982 massless QED phase theorem also supplies rigorous abelian phase context. We do not transfer the Villain statement to arbitrary Wilson action without proof. The nonabelian fixed-box asymptotic here is not a weak-coupling deconfinement theorem. For recent boundaries: [Rajasekaran–Yakir–Zhou, 2603.24555](https://arxiv.org/abs/2603.24555) addresses massive Gaussian limits of Yang–Mills–Higgs under complete symmetry breaking; [Chevyrev–Qu–Shen, 2608.27828](https://arxiv.org/abs/2608.27828) addresses dynamical U(1) 3D continuum scaling; [2026 free-energy leading order](https://doi.org/10.1007/s10955-026-03649-4) is related Gaussian analysis but not this iterated local commutator tail statement. Ambiguous search-result manuscripts were not used as load-bearing results. No recent unverified preprint is needed for the proof, and no certified priority or independent SSS+ nomination follows.
