# Two-object cancellation: strong covers, dense holonomy and determinant failure

This is the sharp negative boundary of the positive atlas in [holonomy-rank-atlas.md](holonomy-rank-atlas.md). All examples are in characteristic zero, use genuine unitary representations, and are based on closed hyperbolic surfaces (unless explicitly stated as group-level arguments). No issue of continuum Yang–Mills matching arises.

## 1. Nested-cover strong-convergence trap

**Theorem 1.** For a nonamenable Γ, a nested sequence of connected finite covers containing a fixed nontrivial intermediate finite cover cannot have scalar strong convergence of its entire base-new permutation representation to λ_Γ.

For a fixed intermediate cover of degree d>1, pullback of functions gives an invariant isometric copy of its nonzero base-new representation in every later base-new representation (use normalized counting measures). It is finite-dimensional. If scalar strong convergence held, this subrepresentation ρ would satisfy ||ρ(a)||≤||λ(a)|| for every a in CΓ, hence extend to C*_r(Γ). Amplify by its fixed contragredient as in the preceding manuscript. Then ρ⊗barρ is weakly contained in λ⊗barρ, the latter absorbed into a multiplicity of λ. But ρ⊗barρ contains the trivial representation (the identity intertwiner under H⊗bar H≅End H). The trivial representation weakly contained in λ is equivalent to amenability, a contradiction. For clarity, for a finite symmetric generating set the lazy averaging operator has regular norm strictly below one on a nonamenable group by the spectral criterion for amenability; the trivial constituent has norm one. This is not an assertion that nonnested random covers cannot converge strongly, or that removing ever more intermediate old representations cannot help.

The theorem is stronger than the familiar cyclic cover small-gap example. A Farber or Benjamini–Schramm hypothesis alone cannot imply base-new strong convergence on nested towers.

## 2. Exact counterexample: bounded rank, dense irreducible SU(2), no zero eigenvalues

Fix a closed hyperbolic surface of genus g≥2, with presentation ∏[a_j,b_j]=1. Use the standard single-vertex cellular complex with 2g edges and one face. Define, with Pauli matrices Z=diag(1,−1) and X=[[0,1],[1,0]],
$$ \sigma_t(a_1)=e^{itZ},\qquad \sigma_t(a_2)=e^{itX},\qquad \sigma_t(b_j)=I, $$
other a_j trivial. This obeys the surface relation. Choose t/π irrational. Powers of either matrix are dense in its one-parameter circle; the two Lie algebra generators iX,iZ and their bracket span su(2). The closed generated group is therefore SU(2). Its image restricted to every finite-index subgroup remains dense by connectedness as in the preceding atlas, so every coefficient system here is genuinely irreducible, with no invariant vectors, on both base and cover.

Let M_i be ANY sequence of finite connected covers of degrees d_i→∞, including nonnested ones with strongly convergent new representations. The degree-zero cellular Laplacian on the old constant-sheet summand is
$$ \sum_{s\in\{a_j,b_j\}}(\sigma_t(s)-I)^*(\sigma_t(s)-I)
=4(1-\cos t)I_2. $$
This is exact, because each of the two nontrivial generator terms equals 2(1−cos t)I₂. The full operator has bounded norm ≤8g (each of 2g terms has norm ≤4) and zero kernel since the restriction has no invariant vectors. Choose irrational t_i/π with 0<t_i<exp(−d_i²). Two positive eigenvalues are ≤2t_i² each. All other eigenvalues are bounded above by 8g. Hence
$$ \frac{1}{2d_i}\log\det\Delta_{0,i,\sigma_{t_i}}
\le \frac{1}{d_i}\log(2t_i^2)+\log(8g)\to-\infty. $$
The regular degree-zero operator is gapped by nonamenability and its normalized FK log determinant is finite. Thus full rank-uniform logdet approximation is false on actual negative surfaces even at fixed rank two, with *dense* holonomy and no exact invariants at all. The rank approximation and unweighted near-zero tail still hold; two eigenvalues of mass 1/d_i in the normalized spectral measure are enough.

This does not contradict uniform fixed-rank strong approximation on the new summand alone: the two eigenvalues are old. Removing them is necessary, not a technicality.

**Analytic counterpart.** For each fixed M_i the flat rank-two bundle obtained from σ_t near t=0 identifies smoothly with the trivial bundle, with connection coefficients tending smoothly to zero (local transition functions are smooth in t; a finite trivializing cover and partitions of unity construct such identifications near the identity). The corresponding self-adjoint elliptic degree-zero operator depends smoothly in t. Exactly two eigenvalues tend to zero, all others lie above a fixed-for-this-cover positive threshold near t=0. For irrational t/π there is no zero kernel. Smooth heat-kernel dependence plus removal of the two isolated small modes gives
$$ \det_\zeta\Delta_{0,i,\sigma_t}=\lambda_1(t)\lambda_2(t)D_i(t),\quad
D_i(t)\to\det'_\zeta\Delta_{0,i,1}>0, $$
where the primed determinant on the right is for the trivial rank-two bundle. This uses the standard heat regularization: subtract the smooth finite-dimensional spectral projection before taking the heat Mellin transform, with exponential large-time decay from the complement gap; small-time heat coefficients vary smoothly. For each fixed i choose irrational t_i even smaller so the normalized analytic log determinant is <−i. This diagonal construction needs no uniform high-spectrum heat estimates across covers and proves genuine analytic logdet collapse too.

## 3. Fixed irrational holonomy: cofinal Farber towers still fail without strong gaps

Choose a primitive homomorphism φ:Γ→Z with φ(a₁)=1 and all other generators zero. Fix a nested residual chain H_i of finite-index normal subgroups (surface groups are residually finite), D_i=[Γ:H_i]. Choose integers m_i|m_{i+1}, m_1≥4, increasing so rapidly that
$$ m_{i+1}>\exp((m_iD_i)^3),\quad m_{i+1}\ge 2m_i. $$
Set θ=∑1/m_i. The partial sums θ_i=k_i/m_i satisfy 0<θ−θ_i≤2/m_{i+1}; θ is irrational, because if θ=a/b then any distinct fraction k_i/m_i is at distance ≥1/(b m_i), incompatible with these positive tails for large i.

Use the nested normal residual chain K_i=H_i∩ker(φ mod m_i), with d_i=[Γ:K_i]≤D_i m_i and d_i≥m_i. It is Farber (for any fixed nonidentity element, eventually it is absent from K_i, hence fixes no cosets). The coset permutation representation contains the cyclic quotient Γ→Z/m_i regular representation pulled back: functions on the quotient lift along the equivariant map Γ/K_i→Z/m_i. In particular the rank-one character exp(−2πi θ_i φ) appears, nontrivially for large i (0<θ_i<1). Fix the single character χ(g)=exp(2πiθ φ(g)), independent of i. It is nontrivial on K_i because φ(K_i) has finite index in Z and θ irrational. There are no zero eigenvalues in degree zero. On that cyclic Fourier sector the twist χ cancels the character to θ−θ_i, giving
$$ \lambda_i=|e^{2\pi i(\theta-\theta_i)}-1|^2\le 16\pi^2/m_{i+1}^2. $$
All other eigenvalues have bound 8g, so the normalized log determinant (also on the base-new part) tends to −∞ by d_i≤D_i m_i and the choice of m_{i+1}. This is a fixed-holonomy, exact residual-tower counterexample within the actual surface setting. It refines the ordinary cyclic trap: the intersection construction is a genuine cofinal normal chain, not a non-Farber sequence of pure cyclic covers.

These towers also have collapsing *untwisted* gap: the lifted cyclic character of least frequency has degree-zero eigenvalue |e^{2πi/m_i}−1|²=Θ(m_i^{-2}); analytically, a circle-valued map representing φ has a lifted phase function on the cyclic cover with Rayleigh quotient O(m_i^{-2}), orthogonal to constants since a nontrivial deck transformation multiplies it by a root of unity. Its further pullback gives the same quotient. Thus the example does not contradict fixed-rank strong-new-sector convergence; the tower lacks the necessary gap.

For analytic zeta determinants with a fixed character, one can replace the explicit growth choice by an adaptive nested-interval choice. At each rational θ_i with denominator m_i and K_i as above, χ is trivial on K_i; exactly one eigenvalue is zero at θ_i. In a punctured neighborhood the unprimed determinant tends to zero, by the same isolated-mode argument as §2. Choose a small closed interval I_i avoiding θ_i and on which normalized logdet <−i. At the next stage choose a rational of very large denominator multiple of m_i in the interior of I_i, then a closed smaller interval around but excluding that rational and the first i rationals of a fixed enumeration. Ensure diameter→0. The unique limit θ is irrational, belongs to all I_i, and produces the desired fixed-character analytic divergence along the nested residual tower. No uniform regularized high-spectrum bound is assumed.

## 4. Growing-rank near-contragredient cancellation survives removal of all base constants

**Theorem 4.** Let π_i^0 be the base-new permutation representations of a sequence of genuine finite covers of the hyperbolic surface group, assume scalar strong convergence to λ, and assume Farber for trace claims. Then there exist globally irreducible unitary marks σ_i with ranks r_i→∞ for which the full and new twisted degree-zero kernels vanish, yet the twisted new operator has an arbitrarily small positive eigenvalue. Its normalized log determinant can be forced to −∞.

Choose any irreducible constituent ρ_i≤π_i^0. All these dimensions tend to infinity: otherwise pass to a bounded-rank subsequence, fix its rank r, choose bases, and compactness of Hom(Γ,U(r)) gives a subsequential pointwise limit ρ. The norm inequality ||ρ_i(a)||≤||π_i^0(a)|| passes to ||ρ(a)||≤||λ(a)||, placing a nonzero finite-dimensional representation weakly inside the regular one. The absorption/amenability contradiction of §1 rules this out. Thus the construction is necessarily genuinely growing rank.

Let σ_i=barρ_i⊗χ_{t_i} with χ_t(g)=exp(itφ(g)), t_i/(2π) irrational. It is irreducible on Γ (a one-dimensional twist does not change invariant subspaces). The representation π_i^0⊗barρ_i contains an exact invariant intertwiner vector; after multiplying by χ_{t_i}, the same vector spans a χ_{t_i} subrepresentation. In the standard cellular Δ₀ it has eigenvalue exactly |e^{it_i}−1|². Since π_i has finite image and ρ_i is its constituent, their tensor product is trivial on the finite-index kernel of π_i. On that kernel χ_{t_i} is nontrivial, so neither π_i⊗σ_i nor π_i^0⊗σ_i has an invariant vector. In particular there are **no exact zero modes to delete**. Choose 0<t_i<exp(−(d_i r_i)^2); the normalized new log determinant then tends to −∞ exactly as in §2, even though the regular Δ₀ remains gapped. The dimension bound r_i≤d_i−1 is not an obstruction to making t_i as small as needed.

The mark need not remain irreducible on K_i; we do not assert this. Persistent irreducibility at fixed rank was already proved in §2. The rank-growth example is therefore a genuinely joint failure mode independent of old constants and of exact invariant-vector exclusion. In the analytic picture decomposition into flat subbundles contains a nearly trivial one-dimensional factor on the base new bundle; small t_i similarly gives arbitrarily small analytic eigenvalues.

By the exact rank-uniform trace theorem in the preceding manuscript, when π_i is Farber all normalized mixed spectral moments converge to the regular ones even on this obstructed family. For surfaces the normalized twisted Betti numbers also converge for every rank by Euler and duality. Thus these two marginal success criteria do not imply the joint *logarithmic or norm* law. This is a concrete countermodel to uniform joint approximation, not a logical separation between every conceivable higher-rank conjecture.

## 5. The exact safe boundary

| Regime | Continuous spectral tests | Ranks/Betti | Gapped/new logdet |
|---|---|---|---|
| Farber, arbitrary unitary rank | uniform theorem | surface all ranks, general fixed rank theorem | false without gap/tail |
| Scalar strong new part, fixed unitary rank | uniform theorem if Farber | as above | uniform theorem with regular gap (all surface degrees on new part) |
| Full spectra, moving rank two dense SU2 | continuous and rank still controlled | exact surface Betti | false by old small modes |
| Strong new part, adversarial growing irreducible rank | traces still if Farber | exact surface Betti | false by near-contragredient new small modes |
| Nested cover, retain only base-new | Farber possible | rank as above | scalar strong convergence itself impossible |

The safe fixed-rank statement is already subsumed by scalar strong convergence and characteristic-zero rank approximation. The genuinely joint unrestricted extension is false. A future useful mixed conjecture would have to control correlations of large-rank marks and cover representations in a way not merely equivalent to assuming joint strong convergence or uniform logarithmic integrability. No such second independent Millennium/century pillar is established here.
