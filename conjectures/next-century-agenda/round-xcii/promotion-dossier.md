Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Specification #6 · CutLocalizedFiveFlow

**Original, Open\*, 3-Phase Crucible Verified.** Referee-authorized benchmark registration only. The universal assertion is **unproved**. No claim of logical independence, absolute priority or unilateral SSS+ admission. Specification #4 stays Open\*; #5 stays REFUTED.

[70-line specification](../../../lean4_challenge/NextRiemannChallenge/CutLocalizedFiveFlow.lean) · [Audited proofs](../../../lean4_challenge/NextRiemannChallenge/CutLocalizedFiveFlowSanity.lean) · [Priority boundary](firewall.md) · [Transcript](verification.txt)

## The exact question

For every pair of finite vertex and edge types, with independent universes and decidable vertex equality, give each edge index a source and destination. Distinct indices may have identical endpoints. If no cut contains exactly one edge, is there **one** integer circulation with

- magnitude 1 through 4 on every edge belonging to some cut of size at most three;
- magnitude 1 or 2 everywhere else?

A loop cancels in divergence and crosses no cut. Its allowed magnitude is 1 or 2. Empty cuts impose no connectivity condition. The input directions are references: reversing an occurrence negates that current. The target is a definition, not a proof. Its six direct imports are targeted Mathlib modules; there are no project imports. As for #4, the duplicate-namespace style option is scoped to the target declaration alone.

## Identity and implications

The two graph structures have inverse fieldwise conversions by reflexivity. On a converted graph the cuts, divergence, caps and witnesses agree definitionally. The universal equivalences transport the graph quantifier in both directions, including the two universe levels. See `standalone_cutLocalizedFiveFlow_iff_frozen` and the integer and modular endpoint bridges.

Forgetting the extra restriction yields Tutte 5-flow. On a graph whose nonempty cuts have at least four edges there are no small-cut edges, so the same assignment gives Tutte 3-flow. For every nonzero modulus the ordinary integer and modular targets are equivalent (`spec_tutte_iff_modular`). This does not turn an arbitrary pair of endpoint solutions into the required common assignment.

## New reduction, on the standalone carrier

`spec_connected_reduction` proves an **if and only if**: it suffices to test connected loopless graphs with every nonempty cut of size at least three and at least four odd-degree vertices. Equivalently, if the law fails, a counterexample exists in that domain (`spec_minimal_counterexample_iff`); no smallest order is asserted.

1. Apply the frozen two-cut reduction through the literal equivalence. In particular a prescribed solution need not descend through a contraction, but a solution of the contraction lifts.
2. A closed shore has no edge crossing it. The component of x consists of all vertices sharing x’s membership in every closed shore. Its trimmed graph retains precisely the nonloop occurrences in it. A shore in that graph has exactly the mapped ambient cut. Restricting an ambient cut can only decrease its size. Hence the retained small-cut classification is exact.
3. `spec_drop_loops` and `spec_component_factorization` conserve divergence and reconstruct the global assignment. Choose one ambient current per component **set**, not one independently per vertex. Adjacent endpoints use the identical set. Restore loops with value one. This includes isolates and the empty graph.
4. The degree sum is twice the number of occurrences. Below four odd vertices there are zero or two: use the Eulerian or two-odd-vertex theorem, respectively. `spec_reduced_mixed_witness` checks an infinite mixed family inside the reduced domain, including the protected chord and compulsory high values in every triangular cell.

## What was actually tested

| Campaign stage | Kernel results | Finite replay, not universal evidence |
|---|---|---|
| [I · LXXXIX](../round-lxxxix/README.md) | Signed interval criterion, modular lift, sharp quotient and JLPT prescribed-demand obstructions | 49,513 admissible bounded census cases, 29,336 mixed; 1,024 triangle patterns with a protected chord |
| [II · XC](../round-xc/README.md) | Each coordinate of (3,4,2) is necessary; contraction, blocks, parity and fixed-residue obstructions | 13,392 admissible wirings passed; all 288 empty intersections had a bridge |
| [III · XCI](../round-xci/README.md) | Orientation transport, exact three-cut gluing, triangle completions, bundles and two unbounded mixed families | Full cyclic joins, 216 seam rewires, three branched networks, 2,608 qualifying perturbation/census cases, 244 planar constructions and 1,074 pins |

The standalone proofs include `triangle_universal`, `hub_lift_gap`, `mixed_lift_iff_n_le_four`, `petals_separation`, the three sharpness obstructions and their positive controls. Failed boundary lifts are not counterexamples. Finite survival is not a proof. The historical replays remain at their original paths and are not inputs to this kernel check.

## Integrity

The local and fresh remote checks use Lean and Mathlib v4.37.1. The 47 inherited Lean modules remain unchanged. A current 57-entry manifest must reflect the new bytes of the three edited tracked inputs (Audit.lean, audit_spec.py, package README). The other 52 old entries are unchanged. The audit retains those three superseded digests and reconstructs the entire prior 55-entry manifest, checking its SHA-256 against the Phase 3 baseline. This preserves the full old record without making the new checksums stale.
