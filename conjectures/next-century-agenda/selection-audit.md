# Selection and adversarial review record (26 December 2026)

[Agenda](README.md) · [Effective finite-witness proposal](tensor-finite-witness.md) · [Activated Entropy proposal](activated-entropy.md)

## Calibration: potential, not attained stature

The owner requests a stricter extended scale: **SSS** is Millennium Prize-scale historical reach; **S** is at least Fields-scale conceptual reach if the question is resolved. A star marks a **provisional internal nomination**, not an externally established classification. An actual prize depends on a proof, its significance, time and the awarding community's criteria; a question is never awarded a Fields Medal by itself.

The repository's prior grades C through A+ and its existing S* entry 10 remain unchanged; no old S* is silently relabelled SSS*. This agenda ranks inherited questions separately from original candidates, avoiding attribution confusion.

We apply the existing [backward-reduction scorecard](../riemann-08-review/strategy-and-rubric.md) and [S-tier protocol](../riemann-08-review/S-TIER-PROTOCOL.md):

1. Conditional avalanche: multiple rigorous, nontrivial consequences across independent areas.
2. Primordial/invariant object, no bespoke model machinery.
3. Alien-world dictionary (two different mathematical languages).
4. Distinct equivalent formulations or a genuinely universal reduction.
5. Explicit structural barrier and meaningful potential falsifiers.

An S candidate should satisfy the substance of at least four gates, especially (1)–(3); a provisional research track may be explored while a gate remains unverified. SSS candidates must have disciplinary organizing reach comparable to an original Millennium question, a precise or clearly frozen central scope, and established independent evidence of a decades-long bottleneck. No score is mechanically manufactured by tallying corollaries of one tautology.

## Assessment of the nominations

| Candidate | Avalanche | Object/dictionary | Equivalences / named barrier | Verdict |
|---|---|---|---|---|
| Weak global Langlands functoriality | Strong established landscape of functorial transfers and automorphic arithmetic L-functions | Canonical number fields, reductive groups, L-groups, automorphic representations | Local/global Satake compatibility; general endoscopy/beyond-endoscopy transfer | SSS* inherited |
| Hamiltonian quantum PCP | General locality-preserving robust verification and quantum optimization; game implication only in appropriate versions | Canonical local Hamiltonian promise problems / quantum proof verification | PCP equivalent formulations; locality-versus-gap amplification | SSS* inherited |
| L-theory Farrell–Jones after inverting 2 | Assembly computation and Novikov, surgery / group structures | Group action geometry and algebraic L-theory | Meta-isomorphism framework; exotic group / assembly obstacles | S* inherited |
| EFW | Proof of conditional rank/subrank approximation, positive-resource tensor conversion, characteristic transfer; consequences mathematically distinct but partly within the tensor universe | Canonical algebraic tensors and linear restriction; logic vs asymptotic resource geometry | Uniform finite powers ⇔ ultraproduct law ⇔ gap definability; finite-power transfer has only one automatic direction | S* **screened research candidate**, no numbered admission; novelty and independent reach still require review |
| Activated Entropy | Conditional low-energy counting, thermal concentration, activated entropy and approximate area law; mostly quantum-many-body related | Local Hamiltonian, thermodynamics and quantum information | Explicit unlocked-entropy counterexample; comparison theorem, but not three independent field-level equivalents | A+ / S-track, do not promote before stronger reduction |

## Adversarial pass, proof obligations

The EFW statement was examined by a separately tasked literature and mathematical reviewer. It identified two substantial antecedents: the fixed-field polynomial characterization of asymptotic rank and a December 2026 computability question. The proposed separate target was narrowed to **varying source, uniformly all algebraically closed characteristics, with a computable witness modulus**. The fixed-source fixed-characteristic non-effective case is included as a theorem/application rather than advertised as unsolved. Restrictions on exact-real computation, deciding equality, and unassisted conversion at subrank one were incorporated. No direct counterexample or earlier identical formulation was found in the focused search; this is not a priority certificate.

The Activated Entropy author separately attacked the original no-stability version and produced an explicit nearest-neighbor, unique-ground-state, unit-gap counterexample with exponential degeneracy at energy one. The stability hypothesis excludes that obstruction by a local perturbation of norm 1/N. The independent comparison lemma yields actual partial theorems. The open robust case requires deliberate search for locally indistinguishable quantum sectors, not further ordinary-gap examples. The 2007 density-of-states hypothesis and 2024–26 related literature were explicitly distinguished.

The mathematical arguments are proof drafts and supporting checks, not an externally reviewed theorem. The next rigorous review must search for late-power torsion phenomena over changing characteristics in EFW and stable excited-sector counterexamples in AEC. A fixed-format sequence producing a strict ultraproduct jump refutes the non-effective law; an effective failure can be separate. A stable family with log Z vastly larger than CN exp(−cβ) for every candidate universal C,c refutes AEC. Neither conjecture depends on a positive result in the other.

## Reproduce the limited supporting checks

Run `python verify.py` from this directory (Python standard library only). [Recorded output](verification.txt). Tests verify matrix/diagonal integer witness bounds and submultiplicativity, ordinary-gap counterexample and its perturbation, and small diagonal stability witnesses. These are exact finite arithmetic checks of the stated examples; they are not tests of general algebraic-field computability or noncommutative stable Hamiltonians.

## Rejection log

- “Finite witness already for one tensor copy” fails for diagonal matrices: fractional ratios require rounding.
- “All characteristics have identical costs” fails for diag(1,2) modulo two. The valid open transfer target concerns p→∞, not equality at small p.
- “The matrix multiplication exponent settles all asymptotic tensor transformations” is false as an inference; the rank/cost of each tensor is not automatically known from the single square multiplication tensor.
- “Any gapped local Hamiltonian obeys activated entropy” is explicitly false by the flag-chain counterexample.
- “Near-area law equals area law”, “fast thermal concentration equals efficient quantum/classical preparation”, and “the QPCP promise gap equals a many-body spectral gap” are invalid shortcuts.
- Do not treat recent headline proof claims as formal Clay adjudications; check the exact formal theorem and its scope.
- Do not fill remaining seats with a conjunction of unrelated conjectures or rename a famous existing one as original.
