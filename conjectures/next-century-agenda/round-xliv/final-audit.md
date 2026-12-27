# Campaign VII final adjudication: honest SSS* admission, not SSS+

## 1. Exact quantifier-level comparison

The finalized law is [MEGA-macro](MEGA-macro.md), not the original false moving-arc version.

| Comparator | Geometry limit | Eigenvectors | Test quantifiers | Model/moment strength |
|---|---|---|---|---|
| Classical QE | fixed manifold, frequency→∞ | density-one basis | fixed quadratic phase-space test | Liouville |
| QUE | fixed manifold, frequency→∞ | all normalized exact eigenvectors, complex included | fixed quadratic phase-space test | Liouville |
| Local strong QE / mesoscopic quadratic equidistribution | at a specified scale, or varying geometry with a specified averaging scheme | theorem-dependent | quadratic local tests and cutoffs | no full germ-law conclusion |
| Classical QER (TZ) | fixed asymmetry-admitted H | density-one basis subsequence | fixed Dirichlet restriction quadratic symbols | projected Liouville, arcsine on surfaces |
| Local weak / BS Berry | fixed manifold, frequency→∞ | sequence specified by conjecture | typically unmarked macroscopic volume, weak germ-law topology | specified Gaussian RPW |
| Strengthened uniform-marked W4 Berry | exactly the same sampler and eigenvector ranges as MEGA-macro | all real unit exact eigenvectors | moving bulk r≥h^{1−δ}, fixed arc lower length r₁, all fixed R and charts | Gaussian RPW in fourth Wasserstein supnorm |
| MEGA-macro | fixed closed oriented negative surface | all real unit exact eigenvectors | same moving bulk and asymmetry-admitted fixed-positive-arc ranges, one fit for all probes | infimum once over E_iso, not stipulated Gaussianity; fourth Wick consequence |

Strengthened uniform-marked W4 Berry *implies* MEGA-macro, simply choosing RPW in the infimum. If E_iso is a singleton the two assertions are identical, with exactly the same defect, not just comparable implications. If the class contains a nonGaussian member, its restriction differs from RPW on some compact (equality on every compact determines the infinite-dimensional law). The one-sampler model problem then distinguishes the two tests: use that member as the sampling law, yielding zero MEGA distance and positive Gaussian distance. However this alone would not prove a strict logical implication for compact negatively curved eigenfunctions; one must also establish a realization or other separation in the stated domain. Infima over noncompact classes cannot be replaced by attained minimizers or presumed ergodic limits.

MEGA-macro implies full QUE and more at the quadratic mesoscopic level by the arguments in its statement and the new derivative atlas; it also implies uniform subpower point growth and all-sequence marked Dirichlet/Neumann and fourth currents. None of those implications is an independent proof of the conjecture.

**An exact tail countermodel to quadratic-data sufficiency.** Let G_n be the random-phase wave with n equally spaced unit directions globally rotated by an independent uniform angle, coefficient √(2/n) times each cosine with independent uniform phase. It is a stationary, rotationally invariant exact solution, bounded by √(2n) on the whole plane. Its covariance is exactly J0 (average over the angle), fourth point moment 3−3/(2n) by independent phase calculation, and its finite-dimensional distributions converge to RPW by bounded triangular-array Lindeberg: covariance conditional on the angle converges by uniform Riemann sums, and maximal individual summands vanish. Weak germ-law convergence on any compact also follows from uniform second moments of all derivatives, interior elliptic estimates and compact embedding, followed by finite-dimensional uniqueness.

Let A_n independent take value n with probability n⁻⁴ and value a_n otherwise, where a_n²=(1−n⁻²)/(1−n⁻⁴)=n²/(n²+1) for n≥2. Then E A_n²=1, E A_n⁴=1+(1−n⁻⁴)a_n⁴→2. The exact law of F_n=A_nG_n has **every quadratic spatial current identical** to RPW, tends weakly to RPW, and is globally bounded by n√(2n). Taking n=⌈log(1/h)⌉ gives a subpower deterministic supnorm envelope. Yet E F_n(0)⁴→6, forcing W4 from every E_iso reference ≥6^{1/4}−3^{1/4}+o(1). Thus quadratic data, weak Berry and subpower bounds do not algebraically force fourth uniform integrability, even for actual bounded exact planar Helmholtz sample functions. These laws are not asserted ergodic (random orientation and amplitude are invariant), nor are they compact negative-surface eigenfunction sequences. This is a strict model/test-category boundary, **not** an actual logical independence theorem on compact negative surfaces. XLIII's spiked sphere and Bessel-mode constructions supply separate geometric/model tail obstructions.

## 2. What was actually resolved

- The nonnormal lifted macroscopic seam attack fails the admission test, not the W4 lower bound: its fixed curve really has identically zero oldform trace, yet is microlocally symmetric. The exact criterion and stronger nodal-geodesic theorem are unconditional for hyperbolic surfaces. No alteration of genuinely admitted fixed macroscopic geodesic marks is necessary. Curvature alone is not promoted to a general variable-curvature test.
- Exact-eigenspace degeneracy and cover pullbacks introduce no proven counterexample. The unconditional spectral-window obstruction shows why even very tight quasimodes cannot silently replace exact eigenfunctions. Full all-vector fixed-surface QE, near-Planck tails, and fixed asymmetry-admitted arc laws are still open.
- The reference class now satisfies the explicit amplitude floor, all-order dynamical mixing, proper-subspace AC spectral type, and geometric quadratic-module plus higher-current constraints. A bounded law, if it exists, requires a genuine distributional angular spectrum, not a finite sample measure. Gaussian/compact and Poisson factors, infinite divisibility, fast cumulant clustering, Bernoulli spectral type, and mere sign flips cannot construct a non-Gaussian member. The positive-semidefinite continuous five/six-resonance truncated moment construction explains why finite-order algebra plus mixing is insufficient; it does not solve the infinite realization problem.
- The conditional C^k germ law and separate D/N tangential measures explicitly address glancing, with no hidden singular-weight or shrinking-curve claim.

## 3. Primary-source literature firewall

Sources rechecked in Phase 3 (Dec 27 UTC / Dec 28 local), with earlier XLII–XLIII audits retained:

* [Toth–Zelditch, 1104.4531v2](https://arxiv.org/pdf/1104.4531v2), Definition 1 and (0.11), Proposition 36/Lemma 37. The exact flow-time equality allows different return indices, decisive for the cover theorem. Their density-one quadratic result is not all-vector uniform fourth convergence.
* [Ingremeau, 1712.03431v3](https://arxiv.org/abs/1712.03431); [Abért–Bergeron–Le Masson, 1810.05601v2](https://arxiv.org/abs/1810.05601); [García-Ruiz 2305.14906v2](https://arxiv.org/abs/2305.14906v2) (October 2026). Local weak and BS Berry formulations and their equivalence do not on their stated quantifiers yield this uniform W4 marked atlas. Nazarov–Sodin theories of Gaussian nodal counts require distribution/regularity and nodal-integrability inputs beyond the current four-point law.
* [Anantharaman–Saha 2605.07696v1, §1.3 and Theorem 1.4](https://arxiv.org/html/2605.07696v1): varying large hyperbolic surfaces converging in BS sense, uniform injectivity/spectral-gap assumptions, fixed spectral window and averaged variance for local/pseudolocal tests. Not fixed-surface, high-frequency every-eigenvector uniform fourth Wasserstein.
* [Dyatlov–Jin 1705.05019](https://arxiv.org/abs/1705.05019) and [Dyatlov–Jin–Nonnenmacher 1906.08923](https://arxiv.org/abs/1906.08923): full-support/control of semiclassical measures (including variable Anosov curvature), not identification of all measures as Liouville.
* [Wu–Xiao 2610.23836v1, §§1.1 and 7](https://arxiv.org/html/2610.23836v1): nongeodesic persistent common nodal circle by integrable Liouville-torus/Floquet construction, outside negative curvature. Its existence cautions against replacing dynamical admission by pointwise curvature in arbitrary metrics.
* [Xie–Zhang 2610.37423v2](https://arxiv.org/html/2610.37423v2), lattice-circle threefold additive-energy and toral weak-L6 claims, with discrete-circle arithmetic hypotheses. Those do not assert arbitrary continuum ergodic Helmholtz-law uniqueness or a full Gaussian sixth current.
* [Zenz 2610.31857v1, §§1 and 3](https://arxiv.org/html/2610.31857v1): fixed modular vertical segments, even Hecke–Maass forms, negative two-point correlation and T^{1/6−ε} sign-change bound. This is not the universal wavelength-order fixed-arc result. [Sun–Zhang 2611.10676](https://arxiv.org/abs/2611.10676) assumes generalized Lindelöf for restricted QUE on the modular imaginary axis.
* [Galkowski 1604.01699](https://arxiv.org/abs/1604.01699): endpoint/glancing and weighted Cauchy-data estimates, different from separate all-sequence unweighted restrictions.
* The small-conjugation joining technique has precedent in homogeneous dynamics (e.g. [real Rel foliation, Prop. 3.6](https://doi.org/10.1017/fmp.2024.6), with Mozes-style arguments). The compact-rotation proof in this round is fully spelled out; no priority claim is made. Classical Foiaş–Strătilă Gaussianity for Kronecker-supported spectra does not automatically cover the uniform sphere, whose Fourier transform decays. Rotation-invariant Rajchman spectrum and ordinary multiple mixing are not Gaussianity theorems.

No unchecked 2025–26 preprint is used as an implication. This firewall is a scoped comparison, not an exhaustive guarantee of priority or referee certification.

## 4. C1–C5 final decision

| Criterion | Verdict |
|---|---|
| C1 canonical unconditionally defined architecture | Yes as proposed germ atlas on established exact eigenfunctions and nonempty reference laws; all geometric/frame data are typed and fixed |
| C2 multiple conditional pillars | Yes: QUE, surface supnorm/local mass/degenerate eigenspace, mixed curve statistics (plus derivative and nodal lower consequences) |
| C3 irreducible beyond existing strongest comparator | **Not established.** If E_iso singleton, exact strengthened-Berry equivalence. If not, actual compact-surface separation still needed. Quadratic-data barriers are only model-category ones |
| C4 red-team survival | Original law refuted; macro repair survives these tests. Exact TZ seam criterion resolves proposed second counterexample; no all-domain proof or guarantee against future counterexample |
| C5 century fertility | Concrete five programs in [century-blueprint.md](century-blueprint.md); potential not certified impact |

**Campaign VII closes. Admit the repaired MEGA-macro at Master Open Flagship #11, SSS* research track, provisional Open *. Do not confer SSS+ architectural status.** The full reference-law problem remains unresolved even though the new unconditional mathematics is substantial. AMCA remains the sole SSS+ architectural target; all ten preceding Master rows and priorities are preserved byte for byte. This is an internal research rating, not a Clay, Fields, Annals, or other external designation. Original shrinking-arc MEGA is withdrawn, not admitted as an alternative.

The three most dangerous remaining independent research risks are (i) an actual compact negatively curved exact eigenfunction sequence concentrating fourth mass at near-Planck bulk scales, (ii) coherent fixed-admitted-curve failures that do not arise from exact symmetric nodal seams, especially variable curvature, and (iii) reference-class equality with RPW or another known general random-wave program. These remain explicit future tests, not reasons to pretend the campaign discovered the requested second SSS+.
