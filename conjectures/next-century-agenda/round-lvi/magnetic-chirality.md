# Magnetic chirality: a non-flat twisted heat carrier with exact all-time signs

This calibration uses a genuine line bundle, not a flat representation of the fundamental group. It is an exactly solvable non-flat Dirac operator, **not** the degree-preserving BSP Hodge Laplacian.

## The constant-flux theorem

Let M be the unit flat torus of dimension 2l=4k, with oriented coordinate pairs (x_j,y_j), j=1,...,l. Let b_j be nonzero integers and B_j=2πb_j. Take the line bundle with unitary connection ∇=d−iΣ B_j x_j dy_j on the universal cover, equivariant for translations x_j→x_j+1 by multiplication e^{iB_j y_j}, y_j→y_j+1 by identity. The integer flux makes these deck identifications commute. Its curvature is F=−iΣB_j dx_j∧dy_j and c_1=iF/(2π).

On complex forms tensored with this line use c_j=exterior multiplication minus contraction and D_A=Σ c_j∇_j. Let P_j=i c_{2j−1}c_{2j}. Then P_j are commuting Hermitian involutions and the signature grading is τ=∏P_j=i^l c_1...c_{2l}, which agrees with i^{p(p−1)+2k}* on p-forms by the elementary exterior sign rule. In particular τD_A=−D_Aτ. Direct expansion gives
$$D_A^2 = -\sum_a \nabla_a^2-\sum_j B_j P_j.$$
Indeed distinct-coordinate symmetric terms cancel by Clifford anticommutation, and the residual pair is c_{2j−1}c_{2j}[∇_{x_j},∇_{y_j}]=−B_jP_j.

For any t>0, with trace per unit lattice fundamental domain,
$$
\operatorname{Tr}_\Gamma(e^{-tD_A^2})=\prod_j\frac{|B_j|}{\pi}\coth(|B_j|t),\qquad
\operatorname{Tr}_\Gamma(\tau e^{-tD_A^2})=\prod_j\frac{B_j}{\pi}=2^l\prod_j b_j.
$$
Consequently the unsigned full magnetic heat spectral measure is identical under **any** sign changes b_j→±b_j. An odd number flips the signature trace for every t; both have nonzero |index|, even though the underlying ordinary flat torus has all L² Betti numbers zero and every scalar BSP coefficient except γ_0(t) zero.

Proof: Fourier transform the scalar covariant Laplacian in y_j. With frequency ξ it is the translated one-dimensional oscillator −∂_x²+(ξ−B_j x)². The oscillator eigenvalues are (2q+1)|B_j|, q≥0; integrating their normalized translated eigenfunction squares over ξ with measure dξ/(2π) gives |B_j|/(2π), by change of variables. The diagonal heat density is therefore
$$\frac{|B_j|}{2\pi}\sum_{q\ge0} e^{-(2q+1)|B_j|t}=\frac{|B_j|}{4\pi\sinh(|B_j|t)}.$$
The tensor product over pairs is valid by the explicit separability. In each exterior pair module of dimension four, P_j has two eigenvalues +1 and two −1 (involution with zero trace, since it changes both occupancy bits). Thus ordinary fiber trace of e^{tB_jP_j} is 4 cosh(tB_j); signed trace is 4 sinh(tB_j). Multiply by scalar heat densities. No asymptotic or interchange of informal limits is needed.

The kernel projection limit is equally explicit:
$$\dim_\Gamma\ker D_A^2=\prod_j |B_j|/\pi,$$
and lies entirely in chirality sign ∏sign(B_j), since the only zero sector has q_j=0 and P_j=sign(B_j). The index equals 2^l∫ch_l(L), consistent with the signature Clifford module multiplicity on the flat torus; do not omit this factor or apply the rank-one spin index normalization to all forms. For l=2, fluxes (1,1) vs (1,−1) give identical full heat measures and indices ±4.

## Non-flat is not a free replacement for BSP

In our model d_A²=F∧, so d_A is not a differential. D_A² includes terms changing form degree. For example, on the exterior vacuum, P_j maps to a nonzero 2-form. Thus the de Rham exact/coexact cancellation and harmonic cohomology interpretation do not carry over. The magnetic index is a separate stable topological pairing of the bundle, not a new implication toward Singer or Novikov. The flux sign witness is stronger than simply reversing the chosen orientation: keep the orientation and change the curvature sign in one independent pair.

## Finite covers and higher powers

Pull back to any oriented finite cover of degree d. The lifted operator and its local heat densities are the same; every trace per enlarged fundamental domain is multiplied by d, including the signed integer. Direct products multiply the two displayed formulas, even for unequal flux magnitudes. The sign imbalance does not become a finite-volume artifact.

All symbolic checks in verify_magnetic.py verify the Clifford action in exterior coordinates, the exact rank multiplicities and the Landau generating series at bounded energies with integer flux magnitudes. These are finite supporting checks of the analytic formulas, not numerical approximations to heat kernels. For the classical index normalization see the [Atiyah–Singer lecture notes, Chapter 11](https://www.math.tecnico.ulisboa.pt/~jnatar/GD-05/atiyah.pdf); the all-form factor is also derived here from the explicit oscillator.
