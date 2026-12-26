# Round VIII — canonical optimization curvature and a complexity separation

> **Withdrawn (Round IX, 27 December 2026).** [The independent audit and constructive universal fan theorem](../round-ix/audit.md) defeat NFCR under the audited KKT construction. The historical text and earlier CSSC results are preserved below; NFCR is no longer an active SSS* nomination.

**27 December 2026 (UTC+08).** We nominate **one** precise original research target, not a padded list. This round combines an intrinsic positive geometric invariant with a rigorous conditional implication to a major open problem. Speculative SSS* impact nomination only; no SSS+ certification, no proved complexity separation, and the recent conversion theorem used in the reduction is an explicit external dependency.

[中文导读](README.zh.md) · [CSSC non-tropical and nonamenable stress tests; adversarial audit](audit.md) · [Targeted calibrations](verify.py) · [Results](verification.txt) · [SHA-256](SHA256SUMS)

| Priority | Origin | Potential | Core conjecture | Rigorous conditional consequence |
|---:|---|---|---|---|
| 1 | **Original** (precise geometric law) | **SSS***, speculative | [Normal-Fan Curvature Rigidity (NFCR)](normal-fan-curvature-rigidity.md): the least extension complexity of any positive Hessian-curvature dominator of the correlation polytope grows superpolynomially. Equivalently, no polynomial-size lifted polytope can refine its normal fan. | **NP is not contained in P/poly, hence P≠NP**, with the December 2026 Boolean-to-VEF theorem as an explicit input. Propagation via geometric minors to cut, stable-set and TSP families. |

## Central new invariant and unconditional results

Let the distributional Hessian of a polytope's support function be its positive matrix-valued wall curvature. The minimum extension complexity of a positive dominator equals the minimum extension complexity of a normal-fan refinement, and is also the minimum extension complexity of a Minkowski host (up to positive scale, without paying for the cancellation partner). These are exact equivalences and define a calculus natural under affine transformations, faces, projections and Minkowski addition.

* Ordinary and signed permutahedral response fans have exact asymptotic curvature complexity Theta(n log n), despite factorially many chambers. Generic rational planar fans can require Omega(sqrt N) for N rays; regular N-gon fans need only logarithmic cost. These are distinct geometric calibrations.
* Matroid base polytopes always admit an inexpensive common braid-fan refinement, despite known exponential ordinary and virtual extension complexities. Cheap curvature therefore **does not imply** cheap cancellation or an efficient optimizer. This strict information loss is why the proposed hard lower bound is a new, stronger geometric obstruction rather than ordinary extension complexity relabeled.
* Explicit conditional proof: NP-contained-in-P/poly gives a bounded-bit support-optimization circuit for COR(n). Kolman–Koreček–Tiwary's Dec 13, 2026 Theorem 5.1 converts it to an exact real max-plus-minus circuit; a direct finite flow formulation produces a cheap positive curvature host, contradicting NFCR. The conversion preprint is cited, not independently certified.

The most dangerous counterexample is a polynomial-cost host refining the full signed subset-sum arrangement; such a host would defeat the entire approach for 0/1 polytopes. Merely counting walls cannot prove the lower bound. After proof, the curvature complexity class, toric/fan and hyperplane-arrangement geometry, and optimization/circuit reductions remain as independent long-term programs.

## CSSC two surgical stress tests

1. **Non-tropical amenable:** for the Heisenberg four-independent-coefficient support $\{e,a,a^{-1},b\}$, CSSC is proved for **every** residual normal chain. Limiting potential is the max of the logarithmic Mahler measure of $c+\alpha w+\gamma w^{-1}$ and $\log|\beta|$; it is not the previous max-of-coefficients model. Ronkin radial curvature is strictly positive at an explicit point.
2. **Nonamenable:** exact absolutely continuous Brown spectrum of $a+b$ on $F_2$. Compare nonexpanding p-group residual chains and expanding SL2 congruence-product chains. A new local theorem using small-rank Schur complements eliminates integrated log-tail defects on an open full-complex-coefficient neighborhood of the positive Laplacian for both. General nonnormal/interior-spectrum coefficient regions remain open; we do not claim full CSSC for free groups.

Two other directions (adelic capacity/degree and QFT reconstruction) are explicitly rejected in the audit. CSSC and QLPE retain their respective historical roles. We do not claim a second new independent conjecture or take finite-test counts as proof of importance.
