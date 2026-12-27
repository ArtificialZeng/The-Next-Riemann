# Round XXXVIII — PPCC Campaign V, Phase 2

**Verdict: conditional GO, Open *, SSS* research-track, SSS+ exploratory target not earned. No tenth Master seat.** Original four-dimensional stationary Wilson PPCC remains open; two tempting wider forms are now rigorously excluded. The nine-seat portfolio is unchanged.

[中文摘要](README.zh.md) · [Final Phase-2 audit](phase-two-audit.md)

| Manuscript | Main mathematical results |
|---|---|
| [Actual gauge sources](source-zeros.md) | Finite periodic 2D SU(N) Wilson torus has an actual source zero at <=12/N on a weak-coupling diagonal sequence; distinct vacuum limit. Exact Haar commutator moments and SU2 hypergeometric source; two rational Rouché disks. Uniform SU(N) holomorphic-trace disk and U(N) real-trace disk. Fixed-N 2D Wilson/heat-kernel bridge. |
| [UV and continuum](uv-renormalization.md) | Exact Gaussian perimeter divergence and divergent multiplicatively renormalized variance; higher-order weighted locality cost; reflection-positive time-locality obstruction for full Euclidean heat smearing; genuine nontrivial 2D continuum planar gauge calibration with scaled variance 1-(1+t)e^-t; Gaussian matrix 4D surrogate. |
| [Typed mark extension](typed-extension.md) | Exact preservation of gauge-invariant spectral density by equivariant invertible time-slice smearing, finite-block support construction, conditional planar gap and nontriviality tests. |
| [Short-distance and finite volume](short-distance.md) | Leading Gaussian lattice plaquette/loop connected cumulants at every order, exact rank-sensitive rare-phase threshold, bulk convention and center-sector boundary. |
| [Anti-collapse](anti-collapse.md) | Actual SU(N) Haar plaquette with constant refresh gap and diverging mixed fourth planar cumulant; smooth rare-phase central law with actual pinching complex zeros; center-rounding nonconvergent genus coefficient even under all-order analogues. Conditional normal-family limit and four-program literature firewall. |
| [Phase-2 verdict and Phase-3 targets](phase-two-audit.md) | Formal no-inflation decision and remaining gates. |

## Principal exact negative result

On a finite P-face two-dimensional periodic Wilson torus, the winding holonomy marginal has density proportional to sum_lambda a_lambda^P |chi_lambda(A)|². At fixed rank and P, its weak-coupling limit is maximal-torus Haar, with variance of the normalized real fundamental trace 1/(2N) for N>=3. Choose beta_N sufficiently large. Then N² Var(W)>=N/3, and Carathéodory's derivative estimate forces an actual zero of E exp(N² z W) in |z|<=12/N. This kills the naive arbitrary-periodic weak-coupling extension. The stationary infinite-time vacuum has group Haar winding marginal, and the 4D core is not refuted by this sequence.

## Principal positive result and unresolved boundary

In planar 2D heat-kernel YM (the actual fixed-rank Wilson continuum with its own area scaling), the simple-loop mean tends to e^-t/2 and the scaled variance to 1-(1+t)e^-t>0. This is a true UV-independent gauge-model calibration. In 4D, no nonperturbative nontrivial interacting planar limit or full all-order flowed PPCC has been derived. Slice-local invertible gauge smearing preserves transfer spectral density, but full Euclidean heat flow has infinite tails and can fail OS locality. Core upper bounds alone do not force nonzero limiting fluctuations, uniqueness or a convergent genus expansion. The fourth-pillar ambition is not earned.

## Reproducibility

Run `python verify.py` for standard-library exact finite arithmetic, including actual character moment/cumulant calculations and rational Rouché inequalities. `explore-source-zeros.py` separately uses NumPy/SciPy for exploratory Bessel determinant roots (not proofs, not an exhaustive nearest-zero search). See [exact verification](verification.txt), [floating exploration](numerical-source-zeros.txt), [all rounds](verification-all-rounds.txt) and SHA256SUMS. Finite checks are supporting identities, not a proof of PPCC or a certificate of journal-level acceptance.
