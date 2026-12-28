# Characteristic-zero aspherical spectral germs: exact Sol wall and degree-resolved Hodge atlas

Let M be a closed Riemannian manifold, universal cover X with deck group Γ, and Δ_p its nonnegative p-form Hodge Laplacian. Put F_p(λ)=tr_Γ 1_{[0,λ]}(Δ_p), the von Neumann trace obtained by integrating the diagonal over a fundamental domain. The atom F_p(0) is the L² Betti number. Zero is in a degree's spectrum iff F_p(λ)>0 for every λ>0 (faithfulness of trace on spectral projections). We use the actual Laplacian and integrated spectral germ, not pointwise curvature positivity or a positive-characteristic approximation.

## 1. Exact nondegenerate polynomial Hodge germ on surface × torus products

Let M=Σ_{g₁}×⋯×Σ_{g_r}×T^q, g_i≥2, curvature −1 on each surface and flat torus volume V, with r≥0 and q≥1. Write B=∏(2g_i−2) (empty product 1). For 0≤λ<1/4,
$$
\boxed{ F_p(λ)=B\binom q{p-r}\frac{V\omega_q}{(2π)^q}λ^{q/2} },
$$
binomial zero out of range, ω_q unit ball volume. If q=0 and r≥1, only degree p=r has the constant atom B in this range.

Proof. In H² take a Busemann function b with |∇b|=1 and div ∇b=1. Integrating div(u²∇b) for compactly supported u yields ∫u²=−2∫u⟨∇u,∇b⟩, so the scalar Dirichlet energy is at least (1/4)||u||²; by duality also p=2. In degree one the Hilbert-complex Hodge splitting into closures of exact and coexact forms and harmonic forms reduces the nonharmonic spectra to those of the scalar/2-form Laplacian by the polar decomposition of d. Thus below1/4 the only surface spectrum is the harmonic degree-one atom, of trace 2g−2 by the L² Euler characteristic identity and vanishing in degrees 0,2. For the product, decompose by form degree and use the spectral theorem for commuting Laplacian factors, whose nonnegative eigenparameters add. Below1/4 all surface factors must be harmonic. For Euclidean R^q the Fourier symbol is |ξ|² on binom(q,p−r) components; integrating over the radius-√λ ball and the torus fundamental domain gives the displayed formula. ∎

For fixed dimension n≥4 and r=0,…,floor((n−1)/2), q=n−2r, every such M has all L² Betti zero (λ→0), but the degrees with zero in the spectrum are precisely r≤p≤n−r and the nonzero spectral exponent is q/2=n/2−r. The manifold volumes may be made equal by choosing V. All groups are torsion-free locally indicable: any nontrivial finitely generated subgroup of a hyperbolic surface group is free or finite-index surface, hence maps onto Z; any nontrivial f.g. subgroup in a product has a nontrivial factor projection. The classical [Jaikin-Zapirain–López-Álvarez, Thm 1.1](https://arxiv.org/abs/1810.12135) (Math. Ann. 2020) gives complex-coefficient Strong Atiyah for locally indicable groups. These are actual models with identical vanishing Betti profiles, Singer, zero-spectrum and integrality all true in the class, yet different exact degree and exponent data.

## 2. Closed Sol manifolds: a precise nonalgebraic low-energy wall

Choose the torus bundle with monodromy A=[[2,1],[1,1]], hyperbolic eigenvalues e^{±a}, a>0. The universal cover is Sol with invariant metric (choosing eigen-coordinates and compatible ordering)
$$
ds²=e^{2z}dx²+e^{-2z}dy²+dz².
$$
The lattice quotient has vertical period a and the horizontal eigen-coordinate lattice; the volume density is one. Rescaling horizontal lattice coordinates if desired changes the covolume and volume V without affecting local metric. Its fundamental group Z²⋊_A Z is torsion-free solvable (amenable) and locally indicable (a finitely generated subgroup either projects nontrivially to Z or lies in Z²). All L² Betti numbers vanish by the classical infinite amenable group theorem, and Strong Atiyah holds as above.

### Exact trace reduction

The scalar Laplacian Fourier transformed in x,y is
$$
-\partial_z²+ξ²e^{-2z}+η²e^{2z}.
$$
For ξη≠0 set u=|ξη|>0, v=(1/2)log|ξ/η|. In each quadrant the Jacobian |dξ dη|=du dv. The potential is 2u cosh(2(z−v)); hence after translating z the operator is H_u=−∂²_z+2u cosh(2z) on L²(R), with discrete eigenvalues (confining potential). Write N(λ,u) for the number at most λ. Homogeneity makes the diagonal of the spectral projection constant over Sol. At z=0, integration in v of the translated diagonal of 1_[0,λ](H_u) is its ordinary trace N(λ,u). Plancherel and the four quadrants give exactly
$$
F_0(λ)=\frac V{π²}\int_0^\infty N(λ,u)\,du.
\tag{1}
$$
One can justify the nonnegative diagonal integral by finite spectral projections in each fiber and Tonelli, or first by the heat kernel then positive spectral measures. The null-frequency axes have Fourier measure zero.

### Ground threshold and the logarithmic constant

For positive fixed c and u=e^{-c/√λ}, change variable t=√λ z. The operator H_u/λ is unitarily equivalent to
$$
-\partial_t²+2λ^{-1}e^{-c/√λ}\cosh(2t/√λ).
$$
The potential uniformly tends to zero on compact subsets of (−c/2,c/2) and diverges uniformly outside any enlargement of this interval. If c>π choose a compactly supported test function in an interval of length between π and c with Dirichlet Rayleigh quotient <1; for small λ it gives an eigenvalue ≤λ in H_u. If c<π and there were normalized rescaled eigenfunctions of energy ≤1 along a sequence λ→0, their derivative energy is ≤1 and their mass outside |t|≤c/2+ε vanishes by the potential bound. Rellich compactness on a fixed interval and tightness yield a norm-one H¹ limit supported in that interval, with derivative energy ≤1 by lower semicontinuity. Taking c+2ε<π contradicts the interval Dirichlet Poincaré inequality. Thus the ground threshold is logarithmically at c=π.

For upper trace control, u≥λ/2 gives no eigenvalues below λ (equality cannot be an eigenvalue). At u<λ/2 bracket H_u by Neumann splitting at |z|=(1/2)log(2λ/u): outside the potential is ≥2λ, and inside we may discard the potential. Neumann interval eigenvalues give
$$
N(λ,u)\le 1+\frac{√λ}{π}\log(2λ/u).
\tag{2}
$$
Since N is nonincreasing in u, for any ε>0 the threshold proof bounds the integral from below by e^{−(π+ε)/√λ}, and above by the integral of (2) to e^{−(π−ε)/√λ}. The latter equals a_λ[1+(√λ/π)(log(2λ/a_λ)+1)] where a_λ is that upper cutoff. Equation (1) proves
$$
\lim_{λ\downarrow0}√λ\log F_0(λ)=−π.
\tag{3}
$$
This is an actual positive spectral germ that goes to zero faster than every power, not an artificial scalar model.

### Exact prefactor and first correction

Let E(u) be the full ground eigenvalue; it increases strictly (2cosh≥2) and is continuous by the Rayleigh inequalities for scaling u, with limit zero at zero and infinity at infinity. Thus the threshold inverse u₁(λ) exists, and (3)'s ground threshold argument gives √λ log(1/u₁)→π.

The ground state is even (one-dimensional positive unique ground state). On the halfline z≥0 with Neumann boundary, compare to the single wall H_u^+=−∂²_z+u e^{2z}. Its ground E^+(u) differs from E(u) by between 0 and u, by the bounded omitted potential u e^{-2z}. At u=u₁(λ), let k=√E^+(u). Then 1/k−1/√λ=O(u λ^{-3/2})→0, and k log(1/u)→π. The decaying solution at energy k² is the modified Bessel K_{ik}(√u e^z) (substitute x=√u e^z in the ODE), so the Neumann condition is xK'_{ik}(x)=0 at x=√u.

The classical [DLMF 10.27.4](https://dlmf.nist.gov/10.27.E4), [10.25.2](https://dlmf.nist.gov/10.25.E2), [10.40.2](https://dlmf.nist.gov/10.40.E2) connection, convergent series and decay formulas give
$$
K_{ik}(x)=\frac{\pi}{2i\sinh πk}(I_{-ik}(x)-I_{ik}(x)),\qquad
xI'_{±ik}(x)=\frac{(x/2)^{±ik}}{\Gamma(1±ik)}(±ik+O(x²)).
$$
The remainder is uniform for 0<k≤1 and x≤1 from the power series denominators Γ(j+1±ik). Putting A=k log(2/x)+argΓ(1+ik), the derivative difference has leading −2ik cos A/|Γ(1+ik)|. Its error O(x²) and the Neumann condition imply |cos A|≤C u/k. The ground logarithmic threshold implies A→π/2, hence A=π/2+O(u/k). Rearranging,
$$
\log u = -π/k+2\log2+2\arg\Gamma(1+ik)/k+O(u/k²).
$$
The convergent [log Gamma series, DLMF 5.7.3](https://dlmf.nist.gov/5.7.E3) gives argΓ(1+ik)/k=−γ+ζ(3)k²/3+O(k⁴). Replacing k² by λ incurs only exponentially small errors, so
$$
u_1(λ)=4e^{-2γ}e^{-π/√λ}\left(1+\tfrac{2ζ(3)}3 λ+O(λ²)\right).
$$
Finally at u=e^{−3π/(2√λ)} there can be at most one eigenvalue ≤λ for sufficiently small λ: two orthonormal rescaled eigenfunctions with energies≤1 would have tight H¹ limits inside an interval of length 3π/2+2ε<2π by the earlier compactness argument. Their dimension-two subspace has Rayleigh quotient ≤1 (lower semicontinuity applied to linear combinations), contradicting the second Dirichlet eigenvalue. By monotonicity the count is at most one for all larger u. The integral contribution below this cutoff in excess of the ground-state count is exponentially smaller than u₁, by (2). Equation (1) therefore yields the sharper unconditional expansion
$$
\boxed{F_0(λ)=\frac{4e^{-2γ}V}{π²}e^{-π/√λ}
\left(1+\frac{2ζ(3)}3 λ+O(λ²)\right).}
\tag{4}
$$
No numerical extrapolation is needed. Related Sol Fourier/modified Mathieu decomposition and ground small-parameter heuristic occur in [Bolsinov–Dullin–Veselov, math-ph/0503046 §§5,7](https://arxiv.org/abs/math-ph/0503046); the rough heat-decay exponent was classical. The explicit universal-cover spectral-trace prefactor and correction above are a direct derivation; independent novelty review is required.

### Heat and product laws

From the spectral measure integrate by parts:
tr_Γ e^{-tΔ₀}=t∫₀∞e^{-tλ}F₀(λ)dλ. Substitute λ=t^{-2/3}y and use (3). The minimum of y+π/√y is 3(π²/4)^{1/3} at y=(π/2)^{2/3}. Restrict to a compact interval around that minimizer for a lower bound; for the upper bound use the π−ε envelope from (3), exponential tail estimates at small and large y and t≥1 heat finiteness for λ≥λ₀. Let ε→0. Thus lim_{t→∞}t^{-1/3}log tr_Γ e^{-tΔ₀}=−3(π²/4)^{1/3}. This refines the rough known Sol heat exponent.

For k Sol factors and a flat q-torus the spectral measures convolve (product Laplacians add). For any fixed ε>0, allocate (1−ε)λ/k to each Sol factor and ελ to the flat factor (omit if q=0), obtaining lower log constant −π k^{3/2}/√(1−ε). For an upper bound partition each Sol energy into intervals ((j−1)λ/J,jλ/J], j≥1, where J≥1 is fixed. The sum of the j indices is ≤J+k. Each cell's contribution is bounded by the product of F_i(j_i λ/J); use (3) with π−ε and Jensen Σ j_i^{-1/2}≥k^{3/2}/√(J+k). There are at most J^k cells, and the flat factor contributes at most a polynomial Fflat(λ). Taking J→∞, ε→0 after λ→0 proves
$$
\lim_{λ\downarrow0}\sqrtλ\log F_0^{Sol^k×R^q}(λ)=−πk^{3/2}.
$$
For fixed dimension n≥3, varying k≤floor(n/3) and q=n−3k gives several different exact rates even with equal volume and the same zero L² Betti profile. With metric e^{2az}dx²+e^{-2az}dy²+dz², rescaling coordinates (or redoing the potential wall) gives constant aπ on a fixed mapping-torus group; changing vertical period and horizontal covolume permits prescribed volume. Thus topology alone cannot determine the quantitative scalar germ.

## 3. Exact absorption of ordinary unitary marks; arbitrary group-ring boundary

A finite-dimensional unitary representation ρ of Γ does not inject a new marked invariant into ordinary universal-cover L² rank or spectral trace. On ℓ²Γ⊗V,
$$
U(δ_g⊗v)=δ_g⊗ρ(g)^{-1}v
$$
conjugates diagonal λ(h)⊗ρ(h) to λ(h)⊗I. It fixes δ_e⊗V; therefore for every matrix A over CΓ and bounded Borel function f of positive A*A, the twisted von Neumann trace is exactly dim V times the untwisted trace. With normalization per rank it is identical. The pullback of a flat unitary bundle to a simply connected universal cover has parallel trivialization; the twisted Hodge Laplacian is the untwisted one tensored with I, and fundamental-domain trace repeats by rank. This includes zero spectrum, gaps, and full spectral distributions; ordinary twisting does not supply a new independently marked pillar (compare the finite-cover theorem in Round XLV, where holonomy remains visible).

For Γ=Z the polynomial A_m=(1−z)^m in the group ring has zero kernel and the explicit distribution for A_m*A_m:
$$
\operatorname{tr}_Γ 1_{[0,λ]}(A_m*A_m)=\frac2π\arcsin(λ^{1/(2m)}/2),\quad 0≤λ≤4^m.
$$
Fourier symbol is (4sin²(θ/2))^m, so the fraction of circle is exactly as stated. No support-independent positive power upper decay follows from integrality of kernel, even on Z. Moreover in the same Sol group as §2, [Kotowski–Virág 1602.06626, Theorem 1.4, §4.2](https://arxiv.org/abs/1602.06626) construct a group-ring selfadjoint operator with Dyson logarithmic low-energy spike. Their construction uses hyperbolic A as above and weights 5+2cos x+2cos y, with positive variance by a periodic orbit. This established result is not re-proved here; it shows the arbitrary algebraic spectral invariant differs drastically from the geometric Laplacian even on the same group. Older [Lott–Lück, L²-topological invariants of 3-manifolds](https://math.berkeley.edu/~lott/invv.pdf) already describes Sol Novikov–Shubin behavior; do not claim that rough distinction as new.

These are exact boundaries and positive geometric calculations, not refutations of Singer or Gromov's zero-spectrum conjecture. Singer concentration itself gives no support lower bound when all Betti numbers vanish. None of these results derives two independent open conjectures from a single law. The characteristic-zero unitary-twist proposal is exactly subsumed by unmarked theory.

The optional script sol-numerical.py computes the single-wall Bessel derivative root at several small k using 65-digit arithmetic; see sol-numerical.txt. It illustrates the coefficient 2ζ(3)/3 and is **not** counted as an exact check or as a proof of the full-wall formula. The full proof is analytic above; verify.py separately checks its finite algebraic supporting identities.
