# Ergodicity enforces the planar Helmholtz fourth current

Round XLII, 27 December 2026 UTC / 28 December local. The statements below are exact probability/PDE theorems, not evidence that deterministic eigenfunction local limits are ergodic. Original proof package; no exhaustive priority claim.

## 1. Definitions and full atomic correction

Let X be a real stationary random C-infinity solution of (Delta+1)X=0 on R², with E|X(0)|⁴<∞, and assume translations act ergodically on its probability law. Stationarity and the PDE give E X=0. Write

$$
R(t)=E[X(0)X(t)]=\int_{S^1} e^{i\xi\cdot t}\,d\sigma(\xi).
$$

Bochner positivity gives a finite positive symmetric measure; its support lies on S¹ by the PDE in distributions. Write b_ξ=σ({ξ}). The covariance variance is σ(S¹). The fourth cumulant is the fourth joint moment minus the three products of pair correlations. All its variables are in R². Define

$$
A(x_1,x_2,x_3,x_4)=\sum_{\xi\in S^1:b_\xi>0} b_\xi^2
\sum_{j=2}^4 e^{i\xi\cdot (x_1+x_j-x_k-x_l)},
$$

where {k,l}={2,3,4}\{j}. The oriented atoms are counted individually, including both ξ and −ξ. The series converges absolutely and uniformly since Σ b_ξ²≤σ(S¹)².

**Theorem 1 (exact fourth current).** Under the stated hypotheses,

$$
E\prod_{i=1}^4 X(x_i)=\sum_{\{ij,kl\}} R(x_i-x_j)R(x_k-x_l)-A(x_1,x_2,x_3,x_4).
$$

In particular EX(0)⁴=3σ(S¹)²−3Σ b_ξ². If σ is atomless all fourth correlations are Wick, without assuming the field Gaussian or its fourth polyspectrum a measure.

### Proof: shell resonance

L⁴-continuity of x↦X(x) follows from sample continuity and stationarity: |X(x)−X(y)|⁴ is bounded by 8(|X(x)|⁴+|X(y)|⁴), a uniformly integrable family by equality of the one-point distributions. Convergence in probability implies L⁴ convergence. Thus the cumulant and A are bounded continuous.

The Fourier transform of the raw fourth moment, in the sense of tempered distributions on R⁸, is supported in

$$
\Sigma_4=\{(\xi_1,\ldots,\xi_4)\in(S^1)^4:\sum_i\xi_i=0\}.
$$

Indeed differentiation by (Delta_i+1) in each variable gives zero (test and use Fubini with the stationary L⁴ bound), and simultaneous translations give the zero-sum constraint. The Wick terms and A also satisfy these constraints. Every zero-sum quadruple in S¹ has an antipodal pairing. If ξ1+ξ2=0, this is immediate. Otherwise ξ1 and ξ2 are the two intersections of the unit circle with the line ξ·(ξ1+ξ2)=|ξ1+ξ2|²/2, counting a tangent twice. Since −ξ3 and −ξ4 have the same sum, they form the same unordered pair. Thus Σ4 is contained in H12∪H13∪H14, where H1j={ξ1+ξj=0}. The triple intersection is empty on Σ4.

### Proof: the pair-translation averages

Let C be the fourth cumulant. Translate x1,x2 by t and average over squares Q_T=[−T,T]². The product X(x1)X(x2) is in L²(P). The mean ergodic theorem for the translation representation on this space implies that its square average converges strongly to E[X(x1)X(x2)]. Pairing against X(x3)X(x4) gives the product of means. Thus the corresponding Wick term cancels the limiting raw fourth moment.

For each crossed Wick term, the covariance spectral integrals yield the limit supported on ξ+η=0. Explicitly, |Q_T|^{-1}∫_{Q_T} e^{it·(ξ+η)}dt tends to the indicator of ξ+η=0, is bounded by one, and by dominated convergence the limiting integral is

$$
\sum_{\xi} b_\xi^2 e^{i\xi\cdot(x_1-x_2-x_3+x_4)}
$$

for the 13|24 pairing; the other is the same expression with x3 and x4 exchanged. The nonatomic product measure assigns zero mass to this diagonal (Fubini), so only atoms survive. Exactly these two terms remain in the corresponding pair average of A: the j=2 term has frequency 2ξ in t and vanishes. Hence every pair-translation average of C+A tends to zero pointwise. This holds for 13 and 14 by permutation.

### Proof: distributional localization (no polyspectral measure assumption)

We spell out the analytical lemma. If F is a bounded continuous function on R^d whose Fourier distribution is supported in the linear subspace η=0 for some splitting coordinates (η,ζ), then F is invariant under translations in the dual η coordinates. To see it, pair in the other variables against arbitrarily chosen Schwartz functions. The resulting bounded function of the dual η coordinates has Fourier distribution supported at zero (test by tensor products, approximating any test away from zero by compactly supported such products). A distribution supported at a point is a finite linear combination of derivatives of the Dirac delta, as follows by Taylor expansion of a test function through the order of the distribution on a compact neighborhood; its inverse transform is a polynomial. Boundedness forces the polynomial to be constant. Varying the test in the other variables gives the claimed invariance. This applies in particular after convolution with a Schwartz function whose Fourier transform has compact support.

Put F=C+A. For a smooth compact frequency cutoff supported away from two of H12,H13,H14, the Fourier support of F times that cutoff lies on the remaining hyperplane. Its inverse transform F_χ=F*checkχ is bounded and invariant under the corresponding pair shift. Yet its pair Cesàro average tends to zero, because that of F does and |F| is uniformly bounded, allowing convolution to commute with the average and dominated convergence. Thus F_χ=0. This rules out every Fourier support point lying in exactly one hyperplane. The support is now contained in pair intersections; a cutoff away from the third hyperplane localizes to one remaining pair intersection and gives the same conclusion. Triple intersection is empty on Σ4, so the Fourier support is empty. Hence F=0. This proves Theorem 1.

## 2. Third correlations for atomless fields

**Theorem 2.** In the atomless case of Theorem 1, all third correlations vanish. No isotropy or strong mixing is required.

Take a smooth nonnegative angular partition of unity χ_j, j=1,...,m, on the circle, each supported in an arc of size O(1/m), with uniformly bounded overlap; extend to smooth compact cutoffs in R² equal to the angular functions on S¹. Filter the field by convolution with the inverse transforms; these are Schwartz kernels. The resulting complex X_j are stationary jointly with X, and remain solutions of Helmholtz, with spectral covariance E|X_j(0)|²=p_j=∫|χ_j|²dσ. They have L⁴-continuity and finite fourth moments by Minkowski. Since the sigma-field generated by these fields is a factor of the original ergodic action, it is ergodic. Convolution of the Wick identity applies directly to any combination of filtered variables and their conjugates (Fubini using fourth integrability and L¹ kernels). Therefore

$$
\|X_j(x)X_k(y)\|_2^2\le3p_jp_k.
$$

Indeed each of the three covariance products is bounded by p_jp_k by Cauchy–Schwarz. The mean of a triple vanishes unless the three angular supports contain a zero-sum triple (distribution Fourier support as in Theorem 1). Three unit vectors sum to zero only when their angles differ by 2π/3. Each i has only O(1) candidate partner pairs (j,k). Thus

$$
\left|E X(x_1)X(x_2)X(x_3)\right|
\le\sqrt3\sum_{(i,j,k)\text{ resonant}}\sqrt{p_i p_j p_k}
\le C\sqrt{\max_k p_k}\sum_i p_i\longrightarrow 0.
$$

The second inequality uses the bounded-degree pair relation and AM–GM. The last follows from atomlessness on a compact circle and bounded overlap. The original decomposition holds in L⁴ and as a distribution, since the total multiplier equals one on the shell (the spectral representation proves equality in L²; the filtered sum is also L⁴).

### Matrix-marked extension

Let X^a, a=1,...,r, be jointly stationary real Helmholtz fields on the plane, with a jointly ergodic law, all fourth moments finite and all diagonal spectral measures atomless. For any finite collection of translates, every real linear combination is another jointly ergodic factor with atomless spectral measure: off-diagonal spectral measures satisfy the usual Cauchy–Schwarz inequality on Borel sets by positivity of the covariance matrix measure (or use the spectral theorem for the translation representation). Apply Theorems 1–2 and polarize the homogeneous cubic and quartic polynomials in the coefficients. Then all mixed third correlations vanish and all mixed fourth moments satisfy Wick with the full pairwise covariance. This is not a reduction to a scalar covariance of each component separately.

## 3. Sharp positive models and boundary obstruction

* For a fixed unit ω and uniform phase Θ, X(x)=sqrt(2)cos(ω·x+Θ) is translation ergodic: the R² action contains the full rotation action on the phase circle. The atom masses are 1/2 each; variance one, exact fourth 3/2. This calibrates the nonzero sign and coefficient of the correction, not just its disappearance.
* For two unequal weights α,β>0 with α+β=1 and two linearly independent unit directions, X=sqrt(2α)cos(ω1·x+Θ1)+sqrt(2β)cos(ω2·x+Θ2), independent uniform phases. Translation maps onto the whole two-torus, so the field is ergodic; fourth=3−(3/2)(α²+β²), verified directly by expanding the polynomial. Here the covariance has two different directional marks and the quartic correction is strictly intermediate between 3/2 and 3.
* For an even atomless probability measure σ on S¹ (e.g. angular density (1+a cos 2θ)/(2π), |a|<1), the stationary centered Gaussian field with covariance given by σ always exists. If σ has a smooth density, R(t)→0 by elementary stationary phase or splitting into stationary neighborhoods and integration by parts; jointly Gaussian cylinder observables then mix, so translation is ergodic. In particular uniform σ gives J0 covariance and nondegenerate full random plane wave. Finite fourth moments of supnorm on compact sets follow from the local elliptic Sobolev estimate or differentiating the smooth covariance and using Sobolev embedding. This confirms the admissible model class below is nonempty.
* Dropping ergodicity while keeping smooth, isotropic, atomless covariance fails even for the simple random-direction plane wave: draw ω uniformly independently of Θ. R=J0 yet EX⁴=3/2. The unoriented direction is an invariant nonconstant random variable. In contrast an ergodic fixed-direction wave has atoms, so omitting either condition is not valid. A separate exact countermodel to a general Gaussianity theorem is not asserted: the result stops at order four.
* At fifth order a regular pentagon on the circle is a zero-sum configuration with no antipodal pair, and at sixth order two generically rotated equilateral triples give zero-sum six-tuples with no antipodal pairs. Higher cumulant support is not covered by the three pair hyperplanes. These are geometric counterexamples to extending the proof's resonance identity, not constructions of non-Gaussian atomless ergodic fields.

## 4. Interpretation

The identity is an exact ergodicity-to-cumulant bridge on the plane. It also exposes a genuine difference between a spectral distribution and a marked multi-point current. If a sequence of actual high-energy wave germs is compact in a fourth-moment topology, and all its limiting laws are isotropic ergodic Helmholtz solutions, it has third/fourth local Gaussian statistics. There is no assumption of Gaussianity in that hypothesis. This does not prove that the local laws of arbitrary eigenfunctions are ergodic, nor full Berry Gaussianity, nor a nodal-volume asymptotic. Those would require new results. For closely related older spectral fourth-order ergodicity literature see [Ergodicity and fourth-order spectral moments (IEEE TIT, 1997)](https://citeseerx.ist.psu.edu/document?doi=3e4f55bac9f391256be559c7eb8b12f9e650f0de&repid=rep1&type=pdf); the planar shell-support localization used here is the precise extra mechanism. No claim is made that every antecedent has been ruled out.
