# Original — Uniform Radial-Variation Conjecture for area-minimizing integral currents

**26 December 2026. Origin: Original (new proposed uniform bound, subject to prior-art review). Screening: S* candidate; not SSS.** The underlying tangent-cone uniqueness problem and Dini methods are classical; only the particular uniform excess-power statement below is proposed here.

## Statement

Let 1 ≤ m < N, Λ ≥ 1. For a locally mass-minimizing integral m-current T in B_2 ⊂ R^N with no boundary in B_2 and 0 in its support, define

$$
\theta(r)=\frac{\|T\|(B_r)}{\omega_m r^m},\qquad E(r)=\theta(r)-\theta(0),\qquad d_j=\theta(2^{-j})-\theta(2^{-j-1}).
$$

At r=2 one may use the limit from below. Here ω_m is the volume of the unit m-ball, and θ(0) is the monotonicity limit. **Conjecture:** there exist C=C(m,N,Λ)<∞ and γ=γ(m,N,Λ) in (0,1/2] such that every such T with θ(2)≤Λ satisfies

$$
\boxed{\displaystyle\sum_{j\ge0}\sqrt{d_j}\le C E(1)^\gamma.}
$$

This is an all-cones, all-multiplicities statement with no integrability, regularity of the link, or isolation hypothesis. It is stronger than pointwise uniqueness. It predicts a uniform bound on accumulated radial movement purely from the mass excess, not a uniform convergence rate in the radius.

## Unconditional theorem: the conjecture implies arbitrary-dimensional interior tangent-cone uniqueness

Write r=e^{-t}, T_t=(x→e^t x)_#T, X(y)=y, and let η be a smooth compactly supported m-form on A=B_1\setminus\overline{B_{1/2}}. Cartan's formula and the absence of boundary give

$$
\tfrac{d}{dt}T_t(\eta)=T_t(\mathcal L_X\eta)=T_t(\iota_X d\eta).
$$

On the oriented approximate tangent m-plane only the normal component y^⊥ contributes to the contraction of the (m+1)-form. Hence, using the stationary monotonicity formula and Cauchy–Schwarz,

$$
\begin{aligned}
\big|\tfrac{d}{dt}T_t(\eta)\big|
&\le \|d\eta\|_\infty\left(\int_A \frac{|y^\perp|^2}{|y|^{m+2}}\,d\|T_t\|\right)^{1/2}
\left(\int_A |y|^{m+2}\,d\|T_t\|\right)^{1/2}\\
&\le \omega_m\sqrt\Lambda\,\|d\eta\|_\infty [\theta(r)-\theta(r/2)]^{1/2}.
\end{aligned}
$$

For j ln 2≤t≤(j+1) ln 2 the defect is at most d_j+d_{j+1}. Integrating in t and summing bounds the total variation on [J ln 2, ∞) by

$$
2\log(2)\,\omega_m\sqrt\Lambda\,\|d\eta\|_\infty\sum_{j\ge J}\sqrt{d_j}.
$$

If the proposed inequality holds, rescaling T by 2^J (still satisfying the mass bound at radius 2) yields the stronger tail estimate with the last sum bounded by C E(2^{-J})^γ. In particular all annular tests converge. Local mass/boundary bounds and compactness give subsequential tangent currents, which are homogeneous by minimality and monotonicity. Every such current agrees on A, hence on R^N minus the origin by homogeneity. There is no residual point-supported m-current for m≥1 (mass of a small ball is bounded by a constant times r^m). This proves uniqueness and the stated annular variation bound, conditional on the conjectured Dini inequality. No stronger uniform rate in radius has been obtained.

## Exact calibrated examples

For a finite superposition of equally oriented parallel affine m-planes, with positive integer multiplicities, each plane is calibrated by the same constant closed unit-comass m-form. Its density contribution at distance a from 0 is f_a(r)=(1−a²/r²)_+^{m/2}. A plane through 0 contributes no excess. Planes a≥1 contribute no defect on the scales of interest. For 1/2≤a<1 the sum of square roots is √f_a(1). For 0<a<1/2, at r≥4a the mean-value theorem bounds f_a(r)−f_a(r/2)≤C_m(a/r)^2. The square roots sum geometrically to O_m(1), plus at most two nonzero shells near a; f_a(1)≥(3/4)^{m/2}. Thus the sum is at most C'_m√f_a(1) in either case. Count multiplicities as repeated planes; the number K intersecting B_1 is at most Λ(4/3)^{m/2} by the mass bound at B_2. Applying √(∑x_i)≤∑√x_i and Cauchy–Schwarz to the plane contributions gives

$$
\sum_j\sqrt{d_j}\le C'_m\sqrt{K}\sqrt{E(1)}.
$$

The conjecture therefore holds for arbitrary such configurations, including sheets arbitrarily near collision, with γ=1/2.

**Sharp exponent ceiling.** For the calibrated holomorphic graphs w=εz² in C², restricted to B_2, θ(0)=1 and E(1)>0 tends to zero as ε→0. (They are not cones; mass convergence follows from smooth convergence to the plane.) In general ∑√d_j≥√(∑d_j)=√E(1). Consequently no uniform estimate with γ>1/2 can hold for this fixed m,N and sufficiently large fixed Λ. The restriction on γ is therefore necessary.

## Why ordinary monotonicity does not suffice

Unconditionally ∑d_j=E(1). A synthetic nonnegative sequence proportional to (j+1)^{-2} has finite sum but divergent sum of square roots; the monotonicity formula alone cannot give the target. No realization of this sequence by a minimizing current is asserted.

Logarithmic convergence is not automatically a counterexample. On the abstract model E(e^{-t})≈t^{-p}, p>1, a regularly varying defect d_j≈j^{-p-1} gives a tail of order E(2^{-J})^{(p-1)/(2p)}. The permissible exponent tends to zero as p↓1. Establishing a uniform positive exponent across all possible cone links is the central challenge.

More sharply, the analytic scalar gradient systems x'=-2k x^{2k-1} for energy F_k=x^{2k}, starting at x=1/2, converge to 0 as t→∞. Their length is 1/2 independently of k, yet the initial energy is 2^{-2k}→0. This is not a minimal-current counterexample; it proves that pointwise analytic gradient/Łojasiewicz arguments with uncontrolled order cannot by themselves yield an excess-power estimate uniform over a family. A sequence of actual bounded-density minimizing cones admitting near-stationary radial drift between separated configurations with E(1)→0 would refute the conjecture.

The plane-plus-parallel-plane example also shows why the conclusion cannot be strengthened to convergence uniform in radius alone across the whole mass-bounded class: a translated second plane can be at an arbitrarily small positive distance, while every tangent at 0 is the single origin plane.

## Prior art and grade

- [De Lellis survey](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Salvatore.pdf) for foundational geometric measure theory.
- [Logarithmic epiperimetric inequality](https://msp.org/gt/2019/23-1/gt-v23-n1-p11-p.pdf) and [nonintegrable cone methods](https://arxiv.org/abs/2012.02065).
- [2026 cylindrical Simons cone result](https://link.springer.com/article/10.1007/s00222-026-01445-1) and [almost-everywhere tangent uniqueness research](https://www.math.ias.edu/delellis/node/363). These are restricted conclusions, not the all-point all-current statement.
- [Kolář's nonunique stationary varifold tangents](https://arxiv.org/abs/1303.3677) do not address the stated class of minimizing integral currents. Replacing mass minimization by stationarity is unjustified.

No all-cone uniform statement or definitive direct resolution was located in the focused search, but uniqueness and Dini criteria themselves are not original. This is an S* research candidate because the full bound would settle a long-standing fundamental problem of geometric measure theory while adding structure; the unconditional parts here are elementary consequences and tests, not a solution of that conjecture. Its uniformity could fail even if every tangent is unique. This risk and narrower field reach preclude a credible SSS nomination at present.
