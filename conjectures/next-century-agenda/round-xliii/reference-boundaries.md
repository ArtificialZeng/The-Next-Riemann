# Further reference-class stress tests: compact phase factors and primitive resonances

The full class E_iso from XLII consists of real, stationary, translation-ergodic, isotropic, unit-variance planar Helmholtz laws with finite fourth moments. The tests here are exact; none asserts a non-Gaussian member of that class. In particular a formal fifth/sixth resonance or an isotropic mixture is not a stationary *ergodic* non-Gaussian counterexample.

## 1. Gaussian times compact rotation still cannot generate a non-Gaussian isotropic shell law

We extend the Gaussian-factor result in [gaussian-factor-rigidity.md](gaussian-factor-rigidity.md).

**Theorem.** Let T be the product of an ergodic Gaussian R^d action and an independently sampled ergodic pure-point (compact rotation) action, d≥2. Every real square-integrable observable whose translation process has uniform-sphere spectral measure (up to normalization) is Gaussian.

Write H for the first Gaussian chaos and μ a finite nonatomic maximal spectral type on its complexification. The pure-point action has an orthonormal eigenfunction basis indexed by a countable subgroup D⊂R^d; normalize eigenfunctions e_η to have unit modulus, with e_{−η}=conj(e_η). Ergodicity gives one-dimensional eigenspaces and constant moduli. The L² decomposition is orthogonal by independent product, chaoses n≥0, and frequency η∈D. The total spectral measure of a summand in (n,η) is dominated by a translate by η of μ^{*n} (for n=0 use the single atom η). It is also dominated by the target uniform sphere measure, since all summands are orthogonal invariant subspaces and positive scalar spectral measures add.

The convolution lemma of the companion manuscript works for any translated target sphere (replace the variable x with x+η). Thus for n≥2 every summand vanishes; n=0 likewise vanishes because the target shell measure is nonatomic. The observable is an L² sum
$$
F=\sum_{\eta\in D} f_\eta e_\eta
$$
where f_η belongs to the complexified first Gaussian chaos and has spectral measure absolutely continuous relative to surface measure on S−η. Realness ensures f_{−η}=conj(f_η). For each nonzero η, the spectra of f_η and conj(f_η) lie on different translated spheres S−η and S+η, respectively. These intersect in a surface-null set in either sphere (subtract their squared equations to obtain a proper affine hyperplane). Therefore for arbitrary translates the Hermitian inner product of f_η and conj(f_η) is zero; equivalently all pseudo-covariances of the complex Gaussian process f_η vanish. It is a proper (circularly symmetric) complex Gaussian process. The eigenspace frequency η=0 contributes a real Gaussian process. For two different unordered pairs {η,−η}, {ζ,−ζ}, the unions of their translated spheres intersect only in finitely many surface-null intersections. All linear translates of the corresponding real Gaussian components are therefore jointly uncorrelated and independent. This remains true for the zero-frequency component versus any pair.

Condition on the compact rotation variable. The phase e_η is now a constant of modulus one; the process contribution of the pair is 2Re(e_η e^{i x·η} f_η(T_x·)), so its finite-dimensional conditional law does not depend on the phase, by circular symmetry. Distinct pairs remain independent; the zero-frequency real component is unchanged. Finite symmetric sums are therefore Gaussian even after unconditioning; their L² limits, including every finite linear combination of translations, are Gaussian. Cramér−Wold proves the full Gaussian statement.

This rules out a large class of Gaussian-amplitude/ergodic-phase modulations, beyond isotropic Gaussian input and beyond a pointwise transformation. It is not a classification of arbitrary ergodic actions.

## 2. No finite spectral-measure sample representation

**Theorem.** A nonzero law in E_iso cannot be represented almost surely as Fourier transforms of finite signed (or complex) measures on S¹.

Suppose F(x)=∫e^{ix·ξ}dμ_ω(ξ) almost surely. The law has the usual unique distributional Fourier transform, so the finite measure, when it exists, is unique and measurable (test a countable dense set of smooth functions). For a finite measure μ, dominated convergence on μ×conj μ proves the Wiener identity
$$
\lim_{T\to\infty}\fint_{[-T,T]^2}|F(x)|^2 dx
=\sum_{\xi}|\mu_\omega(\{\xi\})|^2.
$$
Indeed the averaged exponential tends to one on ξ=η and zero otherwise, and the diagonal carries precisely the atomic products. The random positive measure
$$
S_\omega=\sum_\xi |\mu_\omega(\{\xi\})|^2\delta_\xi
$$
is unchanged by every translation (which multiplies the Fourier measure by unit phases). Ergodicity makes it almost surely deterministic, by applying ergodicity to a countable separating set of bounded measure tests. Rotation invariance of the law then makes that deterministic measure rotation invariant, impossible for a nonzero finite atomic measure on S¹. Thus the Wiener identity gives zero energy, contradicting the mean ergodic theorem applied to |F(0)|²∈L² and unit variance (mean convergence to one, or take an almost-sure subsequence). QED.

In particular finite and absolutely summable random plane-wave series cannot produce a law in E_iso. This does not rule out bounded fields whose Fourier transforms are singular distributions rather than measures. A bounded solution need not be assumed to have a finite-measure spectral amplitude.

## 3. Genuine fifth and sixth connected resonances, but with atoms

There is more than merely a formal resonance configuration. We exhibit actual stationary ergodic finite-phase fields with nonzero higher correlations from primitive non-paired shell relations. The fields are deliberately *atomic*, so they are boundary examples, not solutions to the atomless isotropic problem.

Let ξ_1,...,ξ_n be distinct unit vectors with no antipodes, with only integer relations Σ a_i ξ_i=0 exactly the multiples of (1,...,1). Let Θ be Haar on the codimension-one torus T={ΣΘ_i=0 mod2π}. Translation by x adds (ξ_i·x)_i; its orbit is dense in T, since its annihilator in the integer character group is exactly Z(1,...,1). Thus the translation law is stationary and ergodic on T (orthogonality of torus characters), and F(x)=(2n)^{-1/2}Σ_i(e^{i(Θ_i+ξ_i·x)}+e^{-i(Θ_i+ξ_i·x)}) solves Helmholtz. It has unit variance and mass 1/(2n) on each of the 2n oriented atoms. Integrating phase monomials gives one if their exponent vector is a multiple of the all-ones vector, zero otherwise. For moments of order <n this is exactly the independent-phase moment calculation. At order n there are precisely two new monomials with n! orderings each. Hence the extra nth moment and nth connected cumulant over the independent-phase system are
$$
\frac{2n!}{(2n)^{n/2}}.
$$
Cumulants of lower order agree as all lower moments agree.

**Primitive pentagon.** n=5, ξ_i the fifth roots of unity. The integer relation property follows from the cyclotomic minimal polynomial 1+z+z²+z³+z⁴. Third moment zero, fourth=27/10 by the planar atomic formula, and fifth cumulant equals the fifth moment, 12/(5√10), since the independent-phase law is sign symmetric and the lower odd moments vanish.

**Primitive six-wave example with no antipodal pairs.** Take the two vectors −ζ_3,−ζ_3² and the four primitive fifth roots ζ_5,ζ_5²,ζ_5³,ζ_5⁴, where ζ_m is a primitive mth root of unity. Each sum of the first two is 1 with equal coefficients and the last four sum −1. Any rational linear relation equates an element of Q(ζ_3) with one of Q(ζ_5); their intersection is Q (their degrees are two/four and the two cyclotomic conductors are coprime). In the first group rationality forces the two integer coefficients equal by the imaginary part; in the second the four coefficients must coincide by the minimal fifth-root polynomial, and the signs force equality across groups. None of these six vectors are antipodal. The stationary ergodic six-mode field has fourth moment 11/4, sixth moment 445/36 and sixth cumulant 10/9. Indeed the independent-phase sixth moment is 15−45/(2n)+10/n² from elementary expansion; the extra term at n=6 is 5/6, and subtract 15 E F⁴ E F² and add 30(E F²)³ to obtain the sixth cumulant (third and fifth moments vanish here). Thus the unpaired sixth resonance can genuinely affect the connected current, not just a raw moment formed by two independent lower-order triples.

Randomly rotating either fixed finite field to enforce isotropy does not produce translation ergodicity: the direction set with spectral masses is recoverable from empirical covariance, unchanged under translations and varies with the rotation. Rotating more and more independent such blocks, with maximal coefficient tending to zero and total squared coefficient normalized, gives a Gaussian finite-dimensional limit by elementary Lindeberg (the bounded standardized block observables contribute O(max coefficient) to the third absolute error). Consequently the obvious independent-block continuum assembly does not escape the Gaussian reference class. The continuous-spectrum non-Gaussian construction would need genuinely collective correlations of infinitely many modes, not independent finite resonance polygons.

## 4. Precise role of the unresolved reference-class question

If E_iso is a singleton, repaired MEGA is *exactly* uniform fourth-Wasserstein convergence to the Gaussian random plane wave on its combined admissible sampler family (see MEGA-macro.md). If some non-Gaussian ν belongs to E_iso, it differs from the Gaussian on some compact region in the W4 metric: equality of laws on all balls would determine the entire law. It is also realizable as an empirical translation law on growing bulk balls by the pointwise ergodic theorem on a countable determining family of tests and the fourth supnorm moment (apply it to truncations and the full moment to obtain uniform integrability). For almost every straight direction the one-parameter subgroup is ergodic: take a finite maximal spectral type for the separable mean-zero L² representation, nonatomic at zero by full ergodicity. Distinct lines through zero have pairwise null intersection, so at most countably many such lines can have positive mass. A direction fails the one-dimensional mean ergodic criterion only when its perpendicular line has positive mass. For any good direction the same empirical law holds along growing fixed-direction intervals almost surely. Thus a non-Gaussian reference, if found, is a real local-field distinction, not a merely formal additional label. This is not proof of a compact negatively curved eigenfunction sequence with that limit.

The two broad Gaussianity/no-go results and the exact phase resonance calibrations materially sharpen the question, but neither prove all E_iso laws Gaussian nor produce a member outside the Gaussian class. The anti-wrapper gate therefore remains unearned at Phase 2.
