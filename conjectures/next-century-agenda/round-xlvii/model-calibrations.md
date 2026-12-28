# Exact model calibrations and the scope of diagonal local laws

## 1. Ward identity and its actual spectral implications

For any Hermitian finite H, z=E+iη, η>0, the resolvent identity implies
$$ \eta\sum_y |G(z;x,y)|^2=\operatorname{Im}G(z;x,x). $$
Indeed (G−G*)/(2i)=ηGG*, and take the xx entry. The right side is a positive sum ∑_j η|u_j(x)|²/[(E_j−E)²+η²]. For any eigenpair in a fixed interval I and any height η, choosing E=E_j bounds
$$ |u_j(x)|^2\le\eta\operatorname{Im}G(E_j+i\eta;x,x). $$
Thus a fixed disorder local law bounding all diagonal imaginary parts on I at η_L=L^{-d+ε} implies sup-norm squared ≤C L^{-d+ε} for every normalized eigenvector with energy in I, including degenerate ones. This is the usual complete-delocalization exponent, with an arbitrarily small loss if the law holds for all ε>0. It is **not** QUE for arbitrary observables or microscopic GOE.

A fixed-disorder version with uniform all-energy diagonal bounds for η∈[η_L,1] also implies absolute continuity in the limit, by the following precise transfer. Couple all finite torus potentials to a bounded iid potential on Z^d by restricting to centered fundamental cubes. For fixed η>0 and E, the diagonal resolvent converges to the infinite-volume one: at |z| large this follows from the finite walk expansion with matching local paths; or directly extend finite box operators by cutting boundary bonds and matching outside, which yields strong operator convergence on finitely supported vectors and uniform boundedness. The resolvent identity then gives strong resolvent convergence off the real axis. The finite box periodic edges escaping every fixed compact do not affect this argument. If the probability of the diagonal bound tends to one, then the fixed infinite-volume inequality holds almost surely by convergence in probability. Apply on a countable dense set of E,η and translate x; continuity extends to all interior E and 0<η≤1. For every compactly supported nonnegative continuous f in I, the Poisson kernel identity gives
$$ \int f(E)d\mu_x(E)=\lim_{\eta\downarrow0}\pi^{-1}\int f(E)\operatorname{Im}G_\infty(E+i\eta;x,x)dE
\le (C/\pi)\int f(E)dE. $$
Hence each δ_x spectral measure is absolutely continuous on I, and these vectors span a dense set, so the spectral subspace on I is purely absolutely continuous. A uniform positive lower bound gives nonzero spectral weight. This argument requires fixed disorder, not a shrinking-disorder law. The IPR exponent, by itself, does not yield absolute continuity of the fixed-coupling infinite-volume model.

These are useful exact deductions, but known approaches already use them. The desired stronger current law would need the nontrivial spatial and flux dependence rather than just this Ward marginal.

## 2. A clean Bethe-lattice Green-function calibration

Let H be adjacency on the infinite (q+1)-regular tree, q≥2. It is bounded and self-adjoint. For z in the upper half plane, let h(z) be the diagonal cavity resolvent on a rooted tree obtained by deleting the edge to its parent, so the root has q independent subtrees. Schur complementation gives
$$ h=(-z-qh)^{-1},\qquad G_{oo}=(-z-(q+1)h)^{-1}. $$
The unique solution with h(z)∼−1/z near infinity is
$$ h(z)=\frac{-z+\sqrt{z^2-4q}}{2q}, $$
with the square root branch behaving like z at infinity; by analytic continuation it holds on the upper half plane. On |E|<2√q, h(E+i0)=(-E+i√(4q−E²))/(2q). Substituting gives
$$
\frac1\pi\operatorname{Im}G_{oo}(E+i0)=
\frac{(q+1)\sqrt{4q-E^2}}{2\pi((q+1)^2-E^2)}\mathbf1_{|E|<2\sqrt q}.
$$
The denominator is strictly positive on the interval for q≥2. Outside the interval the cavity branch is real; a root pole would require h=−z/(q+1), which combined with the quadratic gives z=±(q+1), where that value of h is the other branch. At the two band edges the denominator is nonzero. The diagonal Stieltjes transform thus has no poles or singular boundary parts: the boundary values extend continuously on the real line, and the Poisson inversion with compact support yields the displayed density. This is an explicit positive absolutely continuous model, credited as the classical Kesten–McKay density, not a new weak-disorder proof.

This tree lacks a noncontractible coordinate cycle. All edge phases are gauges, so every holonomy observable modeled by such a cycle vanishes identically. The tree's exponential ball growth also differs from Z³. Its exact spectral-type calibration cannot replace the finite-torus winding calculation.

## 3. Orbital and bandwidth distinction

An N-orbital model has matrix-valued onsite and possibly hopping randomness, with parameters orbital rank and spatial range. The exact GUE two-copy benchmark in [localized-flux](localized-flux.md) is a one-block illustration of parametric information; not a claim about a multiorbital diffusive limit. A further elementary comparison: with any bounded density of independently sampled scalar shifts, independent disconnected orbital blocks have the convolution of the block empirical eigenvalue law with that density as their averaged DOS, while their spatial transport is identically zero. No amount of intra-block matrix universality restores inter-block motion.

In one-dimensional block-tridiagonal band matrices, the 2025 [Drogin theorem](https://arxiv.org/html/2508.05802v1) covers a class including the real Wegner orbital model at bandwidth below the stated transition; above the transition [Yau–Yin](https://arxiv.org/html/2501.01718v2) prove bulk universality in their specified Gaussian band class. The higher-dimensional [Dubova–Yang–Yau–Yin theorem](https://arxiv.org/html/2507.20274v1) assumes bandwidth growing at least as a positive power of N; it cannot be applied with W=1 and fixed deterministic hopping. This is a genuine difference of ensembles, not a change of notation.

## 4. What a surviving coupled research problem would need

Define the two-energy current measures
$$ d\mathcal J_{ij}(E,E')=\tau(dP_E\,J_i\,dP_{E'}\,J_j) $$
in the usual weak spectral pairing sense (on rectangles the diagonal i=j is positive, and finite additivity extends through the commuting left/right spectral actions on L²(τ)). Their finite-volume analogues are sums of products of current matrix elements weighted by spectral projectors, with N⁻¹ trace. Their energy-filtered frequency pushforward for i=j is precisely μ_g of [current-tauberian](current-tauberian.md): right energy is weighted by g² and signed frequency is E−E'. The exact flux counterpart is Π from [winding-flux](winding-flux.md), with unitary transport mark Q.

A meaningful metallic current conjecture would fix a law of the onsite potentials, a fixed small positive λ, an energy interval known or specified to be metallic, a scale connecting θ/L and the diffusive length, and a positive regularized current limit 0<ℓ_g<∞ for filters g in that interval. It would also control the spatial resolvent characteristic functions at η↓0 and k≈√η; the heat bridge proves the conditional consequence of such control. To include level universality it would need microscopic **multitrace** information and a flux-crossover normalization. To include conductance fluctuations it would need second and higher moments of a specified regularized transport observable, not merely a signed curvature. 
These are precise missing tasks, not a separately assumed conjunction promoted as one new conjecture. No full central flagship axiom is locked because the five-gate audit fails.
