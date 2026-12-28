# Flux sensitivity at finite resolvent height and at large disorder

These estimates are on actual nearest-neighbor lattice Anderson operators, not random-band-matrix surrogates. They give nontrivial unconditional calibration of the joint current in the regimes where metallic diffusion must not be imposed.

## 1. A deterministic finite-height flux blindness estimate

Use the model of [winding-flux](winding-flux.md), now allowing arbitrary real diagonal potential (not necessarily bounded). For z=E+iη, η>0, write G_θ(z)=(H_θ−z)⁻¹. Graph distance is the shortest lattice distance on the torus.

Fix x. Choose the cuts carrying θ in every coordinate at distance at least r=⌊L/2⌋−1 from x; let S contain their two endpoints. Changing gauge does not change the diagonal entry. Thus H_θ−H₀ is supported S×S and has norm ≤4d. For any 1-Lipschitz real graph function f and a>0,
$$ ||e^{af}H_\theta e^{-af}-H_\theta||\le2d(e^a-1). $$
Indeed only the hopping changes, each row and column absolute sum of the differences is at most 2d(e^a−1), and Schur's norm test gives the inequality. Take a=log(1+η/(4d)). Since ||G_θ(z)||≤1/η, the transformed resolvent exists by the Neumann series and has norm ≤2/η. Take f(y)=dist(x,y) to get
$$ ||1_S G_\theta(z)\delta_x||\le(2/\eta)e^{-ar}. $$
The row bound is the same using z̄ and the adjoint. The resolvent identity then gives
$$
|G_\theta(z;x,x)-G_0(z;x,x)|
\le16d\,\eta^{-2}e^{-2ar}.\tag{1}
$$
This is uniform in V,θ and E. It also applies to the normalized trace. The substantial point is that the prefactor has no number of sites or seam area. At fixed η, all local diagonal flux responses are exponentially small for **any** phase, localized or not. For 0<η≤1 we have a≥c_d η. Thus at η≥C log L/L the estimate can make polynomially scaled differences small (choose C depending on the scaling), but it gives no such conclusion in the diffusive window η≈L⁻², let alone the spacing window L⁻ᵈ. It is erroneous to infer localized Thouless response just from coarse smoothed diagonals. The cuts are physical holonomies, not independent local fluxes.

## 2. Uniform all-height flux blindness in a concrete large-disorder region

Let V(x)=λ ω_x, λ>0, with iid real random variables of probability density bounded by M. Fix 0<s<1 and let
$$ b_s=\lambda^{-s}\left(1+\frac{2M}{1-s}\right),\qquad r_s=2d b_s. $$
If r_s<1, then for every finite depleted subgraph of the torus, every θ and E+iη (η≠0),
$$ \mathbb E |G_\theta(z;x,y)|^s\le
\frac{b_s}{1-r_s}r_s^{\operatorname{dist}(x,y)},\tag{2} $$
where distance in the original torus suffices. Proof: for any complex c, integrate |λω−c|^{-s}. After scaling, bound the interval |ω−Re(c/λ)|≤1 by 2M/(1−s), the exterior by one. Conditional on all variables except ω_x, Schur complementation gives G(x,x)=(λω_x−c)⁻¹ with c independent of ω_x, so its conditional s moment is ≤b_s. For x≠y,
$$ G(x,y)=-G(x,x)\sum_{u\sim x} H_{xu}G^{(x)}(u,y), $$
where the depleted graph G^{(x)} does not depend on ω_x. Apply |∑u z_u|^s≤∑u |z_u|^s and conditional integration. Iterating deletes the encountered vertices. Each resulting self-avoiding path terminates at y with one further diagonal moment ≤b_s, and is at least dist(x,y) long. There are ≤(2d)^n paths of length n. Sum the geometric series (including the trivial path if x=y). The same derivation treats any finite graph with maximum degree 2d, unit-bounded hopping, and the same iid potential, and is the elementary large-disorder fractional-moment argument of Aizenman–Molchanov. No claim of novelty for that classical mechanism.

Now choose cuts S as in §1, and expand the resolvent identity over their at most 2d L^{d-1} oriented seam bonds. Each changed hopping has absolute value ≤2. For the power s/2, subadditivity followed by Cauchy–Schwarz and (2) gives
$$
\mathbb E|G_\theta(z;x,x)-G_0(z;x,x)|^{s/2}
\le 2dL^{d-1}2^{s/2}\frac{b_s}{1-r_s}\,r_s^r.
\tag{3}
$$
Indeed each product of two Green entries has s/2 moment ≤ the square root of the two s moments; both endpoints are at least r from x. This estimate holds **uniformly all the way to η≠0 arbitrarily small**. It contrasts with (1), which loses control at the physical diffusive scale even for bounded disorder. Using subadditivity for the normalized trace multiplies (3) by at most N^{1-s/2}, so the trace remains exponentially insensitive to twists. Equation (3) is a direct finite-box winding sensitivity estimate in a genuine disordered local model, with explicit constants.

There is a distinct question about individual real eigenvalues. If a normalized eigenvector ψ for a simple eigenvalue at θ=0 has gap g>0 from the rest and ||1_S ψ||≤δ, the perturbation formula of [winding-flux](winding-flux.md) yields
$$ |E''_j(0)|\le (C_d+2C_d^2/g)\delta^2, $$
where H',H'' along one cut flux have norm ≤C_d (take C_d=2d) and support S×S. Exponentially small tails δ and polynomially small inverse gap imply exponentially small curvature. But (3) alone is not an eigenvalue gap bound or an eigenfunction tail bound. In the classical localized phase these require the separate localization and Minami machinery ([Aizenman–Molchanov 1993](https://doi.org/10.1007/BF02099760), [Minami 1996](https://doi.org/10.1007/BF02099544)); Poisson spacing is not inferred from (3) alone. We make no claim about the exact mobility edge or 1D/2D all-disorder proofs.

## 3. Hollow comparisons to clean and mean-field benchmarks

At λ=0 the dispersion is exactly 2∑cos k_i; the clean point-source variance 2dt² was proved in [current-tauberian](current-tauberian.md). Hence neither extended Bloch waves nor curvature of size L⁻² suffices for diffusive motion. In a localized regime, (3) offers the opposite all-height behavior. The fixed positive weak-disorder phase lies between them and requires an estimate at its own scale.

A matrix benchmark isolates a different obstruction, namely equal single-twist laws versus joint flux response. For independent N×N GUE matrices A,B normalized so E Tr A²/N=1, put H_a(θ)=A cos(aθ)+B sin(aθ), integer a≥0. For every single θ, H_a(θ) has exactly the same GUE law, hence the same eigenvalue/eigenvector single-twist laws, not merely limiting universality. Yet
$$
\mathbb E \operatorname{Tr}[H_a(θ)H_a(\phi)]/N=\cos(a(θ-\phi)).
$$
At θ=0 simple eigenvalues satisfy E'_j=a⟨u_j,Bu_j⟩, and E[E'_j²|A]=a²/N. This follows from the perturbation equation and orthogonal Gaussian invariance (or directly from the unitary-invariant covariance of B). Thus even every single-twist marginal, absent coupling, fails to specify the mixed parametric law. This is a matrix-model comparator; it is not a nearest-neighbor Anderson counterexample. Equations (1)–(3) and the directional sample theorem in the companion manuscript are on the actual local lattice.

To compare with a true mean-field multiorbital block one needs hopping covariance and the number of orbitals as parameters, rather than declaring an independent-entry GUE matrix to be an Anderson torus. A Bethe lattice has exponentially growing metric balls and a radically different return geometry. None of those members supplies a fixed single-orbital d=3 metallic proof.
