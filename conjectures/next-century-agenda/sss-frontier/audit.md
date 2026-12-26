# Round II adversarial admission and priority audit

[Overview](README.md) · [中文](README.zh.md) · [Checks](verification.txt)

## Admission verdict

Three separately developed original statements were selected for an SSS-impact research track. None is admitted as certified SSS. FRSL and REUC are screened S* candidates; the fixed-topology Yamabe question remains speculative S*. The existing numbered portfolio and rankings in the repository are not changed. These are not inherited nominations (unlike Langlands, Quantum PCP and Farrell–Jones in the [earlier agenda](../README.md)).

| Gate | REUC | FRSL | YSU |
|---|---|---|---|
| Conditional avalanche | Constant-error entropy support and convex geometry, finite binary rank arrangements, quasi-uniform exponent gaps, algorithmic information; a recent network bridge still awaiting audit | Effective computation and explicit finite-length bounds for classical Shannon, cap-set, monomial tensor subrank | Fixed-topology PL recognition, curvature optimization, Pachner complexity |
| Canonical object | Normalized finite entropy cone and binary linear subcone | Finite coordinatewise relation, no model-specific geometry | Combinatorial triangulation of the single topology S⁴, smooth Yamabe invariant |
| Algebra/dictionary | Statistical ↔ rank ↔ projection cardinality ↔ complexity (known dictionary, novel robust gap) | Communication ↔ arithmetic-combinatorial ↔ tensor support (known bridge, novel quantitative law) | Computability ↔ smooth classification ↔ scale-invariant curvature energy |
| Independent reductions | Exact normalized promise transfer under sandwich; finite type-class and linear witnesses | Exact per-block three-way reductions and effective approximation; second-order strength not equivalent to mere computability | Halting reduction implications and classical curvature variational identity; no gadget yet |
| Barrier evidence | Proved fixed-gap no-go with fixed variable count or bounded support; exact 2026 results have no normalized gap | Exact Sperner and W lower bounds on deficit, 2026 graph prefix/nonattainment barriers, elementary Fekete counterexample sequence | General topology reductions violate fixed-homeomorphism-type promise; known elementary exotic constructions do not encode machines |
| Current outcome | S* screening, SSS-scale **target** | S* screening, SSS-scale **target** | speculative S* screening, SSS-scale **target** |

We do not award scores based on compute, proof length, or a list of equivalent names for the same problem. The first two have meaningful transfer maps to multiple established mathematical areas. Their historical reach depends on developing an actual robust-gap reduction or a new structural finite-block theorem; both remain open. The third is structurally compelling but its mechanism is not yet demonstrated.

## Red-team checks that changed the proposals

- FRSL: directed and nonsymmetric relations require the entire ordered r-tuple convention (not just distinct vertices). Arbitrary linear tensor subrank is excluded; induced matches recover *monomial* subrank only. Prior ITCS 2022 degeneration theorems already explain polynomial loss under hypotheses. The W support upper bound proves an unavoidable half-log deficit, while classic AP-free hashing lower bounds do not prove the opposite upper bound. A 2026 nonattainment result, even with undecidability of exact attainment, does not refute approximation. Thus only the no-degeneration uniform law is new proposed content.
- REUC: normalizing c is indispensable. The exact finite-template undecidability theorem of Ruiyang Chen cannot yield a constant normalized gap while retaining a bounded number of entropy variable membership roles. Our finite-net/role grouping obstruction is explicit. Chen's constrained noncomputable maxima and exact cone image universality do not settle fixed-error unrestricted support estimation. Hammer et al. and Chan's dictionaries are prior results; neither was invented here. The recent Mergen rate-computability claim is identified as an external bridge awaiting full audit, not a premise represented as established by us.
- YSU: a general 4-manifold unrecognisability result was reported December 14. The topological sphere must therefore be promised on both branches. Known negative Yamabe examples merely supply possible geometric endpoint behavior, not a machine coding construction. Never infer undecidability from an infinite set of exotic spheres alone.

## Rejected or deferred corridors

1. Naive “pure symplectic volume determines asymptotic ball embeddings” is false: Gutt–Hutchings capacities of the equal-capacity dN-dimensional polydisc (complex dimension dN) have c_{dN}=dNa; ball with capacity R has c_{dN}=R, hence an embedding requires R≥dNa. Volume alone would allow R≥a((dN)!)^{1/(dN)}~dNa/e. The factor e obstruction survives many copies. [Gutt–Hutchings](https://arxiv.org/abs/1707.06514). This excludes that volume-only law as an SSS proposal.
2. Universally recovering pseudo-Anosov entropy exactly as a supremum of the induced homology growth over finite unbranched covers can fail in the presence of odd-prong singularities; the strict gap is discussed in [Liu's paper](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/11985-S0894-0347-2020-00949-3.pdf), with McMullen precedent. No relabeling as new conjecture.
3. A monotone contact-volume spectral envelope was explored (convex span of normalized continuous homogeneous action-spectrum selectors). It would imply Weinstein and strong closing under the specified spectral sparsity hypothesis, but higher-dimensional Weyl laws and the contact closing problem are already central in [Hutchings ICM 2026](https://epubs.siam.org/doi/full/10.1137/25M1807277) and [Irie ICM 2026](https://epubs.siam.org/doi/full/10.1137/25M1805400). This reformulation was not sufficiently independent to promote to an SSS candidate here.
4. Several broad arithmetic and dynamical ideas already overlap 2026 proof announcements (effective periods, heights, standard map and other classical rigidity questions). Exact scope must be compared with actual source statements before proposing any as open. No replacement of field-specific problems with a vague cross-disciplinary narrative.

## Exact finite controls

Run `python verify.py` in this directory. It uses Python standard library. [Output](verification.txt) records 35,143 exact checks: antichain and cap-set small exhaustive examples, all 3-partite binary supports and selected powers (relational versus matching equivalence), a synthetic supermultiplicative sequence with superlogarithmic loss, binary role grouping/projection/equality of fibers, singleton-bit membership patterns, and joint type-class projection counts. They guard definitions and simple boundaries, not general truth. The manifold candidate has no computational construction to test; analytic reductions are written separately.

Next steps are mathematical rather than volume of simulation: obtain one new nontrivial uniform estimate or a rigorous falsifier for either top candidate, and independently review the exact statements before SSS admission.
