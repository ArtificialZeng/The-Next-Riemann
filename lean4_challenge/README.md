# Next Riemann Century Challenge — post-gln specification

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

**A compact, auditable specification benchmark, not a claimed solution, prize, or proof of novelty.** The supplied targets are definitions of propositions in Lean, not theorems asserting those propositions. The six-gate firewall in [Round LIX](../conjectures/next-century-agenda/round-lix/firewall.md) supersedes the old status labels. In particular, the odd-zeta independence statement is retained as a **quarantined comparator**: the December 11 OpenAI manuscript claims a stronger version. A successful kernel build verifies the stated check theorems, not the classical meaning of every definition or the truth of the open targets. Human review and external source review remain essential.

## Reproduce

With Elan, Lean v4.37.1 and Python 3.11+:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^public import \(Mathlib[^ ]*\)$/\1/p' NextRiemannChallenge/Challenge.lean NextRiemannChallenge/SanityCheck.lean | sort -u)
lake build
python3 audit_spec.py --kernel
```

The Lake library uses targeted Mathlib imports, with both implicit-inference options disabled. Mathlib is pinned to its v4.37.1 release. The manifest locks the entire dependency graph. No separate proof automation oracle is introduced. The static audit checks the actual line count including comments and blank lines, the absence of forbidden declaration/placeholder tokens in every Lean file, the explicit toolchain, every named sanity lemma's axiom-audit coverage, and the SHA-256 manifest. The optional kernel audit re-runs Lean and checks the printed axiom sets against an explicit three-axiom whitelist. Cache downloads are an optimization, not a substitute for checking the package.

## Semantic register

| Bucket | Proposition(s) | Meaning and scope |
|---|---|---|
| 1A | SchinzelH, PolyUFZTF | Nonempty positive-leading irreducible integer-polynomial systems without a fixed prime divisor. The original M2 fixed-family diagonal tube averages the exact distinct-prime-factor exponents over `[X,2X)`, with eventual positive values. No moving-height generalization or full complex GRH asserted. |
| 1B | StrongGoldbach, MultiPointChowla | Two primes for every even integer at least 4; unweighted Cesàro Liouville correlations at distinct nonnegative shifts, exactly k≥3 (not only two-point or logarithmically averaged). |
| 2 | OddZetaAlgebraicIndependence | Algebraic independence over the rationals of pi and all odd zeta values starting at 3; historical/calibration comparator, not unclaimed. |
| 3A | QLPE | Universal half-prime-divisor density bound for any nonzero division-free integer straight-line-program output, in every real dyadic interval above the fixed epsilon-dependent quadratic-log threshold. The exact gate count is equivalent to the original at-most-s convention by padding with multiplication by the reusable 1. |
| 3B | CliqueLowerBound | Nonuniform bounded-fan-in Boolean DAG circuits with arbitrary reuse, on full adjacency-matrix encoding of simple graphs, all thresholds k. Superpolynomial worst-case gate size over (n,k), equivalent to the nonuniform CLIQUE lower-bound formulation (polynomially many thresholds can be multiplexed). This implies NP is not in P/poly, not merely uniform P ≠ NP. |
| 4 | ExtendedFregeLowerBound | Standard classical implicational/Falsum Hilbert axioms, MP, and fresh abbreviation extensions, no circular definitions. Size is the sum of formula-symbol occurrences. Proof conclusion is a formula in the original variables. A valid proof is finite; not a tree expansion of definitions. |
| 5 | RotaBasisConjecture | For n input bases in an n-dimensional vector space over an arbitrary field, one row permutation per input basis and n column transversals, each linearly independent. Every input element is used exactly once, with no multiple-copy relaxation. |

Only the minimal wire and propositional syntax missing from the standard library is defined here. A gate points to earlier registers by `Fin` indices, and an extension rule introduces the next fresh variable; neither is a bespoke proxy for a different mathematical problem. EF uses the standard symbol-count measure: renumbering distinct identifiers consecutively uses logarithmically many bits per occurrence, so binary name coding changes the measure by at most polynomial overhead. An extension line by itself is not universally true; soundness is established by extending each assignment on the original variables to satisfy all lines, then restricting the conclusion.

## Adversarial interpretation

The sanity layer checks selected classical consequences under the relevant proposition as a hypothesis, exact finite witnesses, DAG fan-out, the Hilbert extension soundness invariant, and the one- and two-dimensional basis cases. These are nontrivial specification checks, not proofs of the conjectures. The positive witnesses are accompanied by an inadmissibility test to catch malformed local conditions. The finite checks are illustrative, not an exhaustive audit of semantics. A maliciously weakened statement can still typecheck. For this reason a pinned short source, quantifier audit, classical reductions, countermodels, and an independent referee are necessary even with a clean build.

The requested seven buckets contain nine explicit target propositions (two paired buckets); this is not a count of nine independent open problems. Independence and priority are not asserted.

## Verified build (30 December 2026)

- Platform: x86_64 Linux; Lean 4.37.1, release commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`; 3,923 dependency cache artifacts fetched and decompressed (a conservative initial prefetch).
- `Challenge.lean`: **183 physical lines** including imports, comments and blank lines (37,779 / 183 = approximately 206.44 times shorter than the referenced gln specification; different scope, not a proof complexity comparison).
- `lake build`: **Build completed successfully (6707 jobs).** Final build emitted no warning or error.
- SanityCheck: **33/33 named theorems**, including machine-checked QLPE exclusion of every eventually polylogarithmic gate bound on nonzero factorial multiples, arbitrary-field Rota for dimensions one and two, and full EF model-extension soundness.
- `Audit.lean` and `audit_spec.py --kernel`: all 33 printed axiom sets are subsets of `{propext, Classical.choice, Quot.sound}`; no extra proof assumptions. Static token scan passes, 9/9 package SHA-256 entries match.

See the [replay output](../conjectures/next-century-agenda/round-lix/verification.txt). This certifies the source as checked, not the truth of the nine target propositions, the completeness of our semantic audit, or the originality of the individual classical challenges. The benchmark remains subject to independent referee review.
