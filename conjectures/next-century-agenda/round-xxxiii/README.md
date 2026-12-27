# Round XXXIII / Campaign III Phase 2 — ORSA withdrawn; an exact free-group repair

**27 December 2026. Verdict: NO-GO for unrestricted ORSA, refuted in fixed positive characteristic. No ninth Master seat, no SSS+ nomination.** The eight existing seats are unchanged. This supersedes the exploratory status in Round XXXII without altering its historical manuscripts or valid amenable calibrations.

A decisive external result was found during the requested literature firewall: [Anthropic note 000195, Lück approximation fails in positive characteristic](https://github.com/anthropics/crypto-notes/tree/main/notes/000195-lueck-approximation-fails), released December 22. Its fixed matrix on a finite-rank free group has residual p-power chains with normalized nullity limits at least one and zero, and additional fractional limits. We independently audited its full mathematical proof, not its claimed formal verification. We do not claim authorship or discovery priority for that counterexample.

| Mission | Result | Status |
|---|---|---|
| 1 — actual F₂, F₂×F₂, fixed and moving field | [Checked counterexample and induced actions](free-counterexample.md): a fixed group-ring matrix at a fixed field point fails even on F₂ and F₂×F₂ in the original Hamming category. [Exact finite stress tests](stress.md) cover congruence p-groups, PSL₂, random and product models; their limits are not inferred from experiments. | Original ORSA false |
| 1 — intrinsic rank geometry | [Free atlas](free-atlas.md): all-characteristic constructible Cohn rank, full uniform characteristic-zero free-group theorem via balanced operator scaling, selected cofinal p-chain uniformity and finite-menu mixed-characteristic upper-envelope theorem. | Unconditional given classical cited inputs |
| 2 — Jaikin anti-collapse | [Observer equivalence](observer-equivalence.md): integer limits across moving-field ultraproducts are equivalent to the permutation axiom; integer rank and division closure are equivalent. Fixed integral matrices have unconditional O(1/log p) moving-prime protection. Arbitrary positive-char pointwise Jaikin program itself fails. | Exact boundary, not non-equivalence claim |
| 3 — topology and RIT | [Topology and RIT](topology-and-rit.md): Moore space and AOS aspherical examples refute proposed all-prime torsion-rank vanishing; corrected conditional ℓ¹ profile, finite exceptional-prime bound, chain-dependent actual torsion rank from the source witness; finite determinantal atlas is a limit algorithm, not automatically a certified terminating RIT algorithm. Higher-signature blindness via CP² connected sums ×T². | No independent Singer/Novikov pillar |
| 4 — elevation / verdict | [Observer spectrum](observer-spectrum.md): nonempty compact convex joint Sylvester rank body, nontrivial intervals in positive characteristic and singleton in characteristic-zero free groups. [Literature audit](literature-audit.md) corrects the Blanchi identifier and distinguishes direct-finiteness and Hughes-free universality. | Restricted repair and mathematical archive only |

## Strongest new positive repair

For a fixed matrix family A(t) over the integral group algebra of a free group, its intrinsic Cohn rank ρ(x) is the same for any field representing the scheme point. Given any prescribed local accuracy and δ>0, a finite menu of actual normal finite quotient observers σ_j can be chosen such that simultaneously over **all** characteristics and all coefficient parameters

    ρ(x)−δ < max_j rank(A_x(σ_j))/|Ω_j| ≤ ρ(x).

This finite-menu maximum is not the refuted single-model/all-observer law. It follows from selected cofinal pro-p approximation, all-field rank constructibility and Noetherian quasi-compactness; the characteristic-zero calibration is uniform even under moving exact tracial models. At δ<1/2 the menu determines a finite integral reduced determinantal scheme for every rank stratum. No effective bound on menu size from this argument, and no claim for general non-FIR groups.

## Proof versus calculations

The counterexample follows from the actual source construction and the proofs in the indicated manuscript, not testing. The verifier independently checks all 64 monomial extensions at the F64 congruence m=3 quotient using finite-field exact formal truncation; modular equations, UCT and Smith bounds; 15 small exact permutation models; and extension-field parameter sweeps in F4 and F9. These are **27,673 supporting checks**, including 2,363 prime-field rank computations and 440 extension-field rank computations (52 range checks and 388 Schur rank checks). Run `python -B verify.py`. All 33 verification suites are recorded separately. No proof assistant certification or external acceptance claimed.

**Phase 3 recommendation:** close the failed SSS+ nomination; if research continues vertically, study joint rank-spectrum extremals, characteristic-zero non-FIR exact tracial uniformity and enriched oriented duality/torsion observables (three concrete gates in observer-spectrum.md). No automatic promotion of a narrower statement. Do not repair a falsified axiom by relabeling it.
