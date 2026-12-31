# Next Riemann Century Challenge v2.0 — post-gln semantic hardening

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

**A compact, auditable specification benchmark, not a claimed solution, prize, or proof of novelty.** The supplied targets are definitions of propositions in Lean, not theorems asserting those propositions. The six-gate firewall in [Round LIX](../conjectures/next-century-agenda/round-lix/firewall.md) supersedes the old status labels. The [Round LX priority firewall](../conjectures/next-century-agenda/round-lx/firewall.md) applies a further conservative update. Both odd-zeta independence (December 11 OpenAI claim over the algebraic numbers) and all-order integer-shift Chowla (December 14 Vojdanovski claim and a direct Formal Conjectures comparator) are **quarantined calibration statements**, marked directly in the specification. Neither is counted as a fresh challenge. The priority screen rejected the proposed shifted-prime Liouville, Catalan and Euler–Mascheroni additions under the no-external-claim gate, and deferred Quantum PCP for lack of a compact, faithfully audited native Hamiltonian-to-complexity encoding. No replacement was invented to meet a numeric quota. A successful kernel build verifies the stated check theorems, not the classical meaning of every definition or the truth of the open targets. Human review and external source review remain essential.

## Reproduce

With Elan, Lean v4.37.1 and Python 3.11+:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^public import \(Mathlib[^ ]*\)$/\1/p' NextRiemannChallenge/*.lean | sort -u)
lake build
python3 audit_spec.py --kernel
sha256sum -c SHA256SUMS
```

The Lake library uses targeted Mathlib imports, with both implicit-inference options disabled. Mathlib is pinned to its v4.37.1 release. The manifest locks the entire dependency graph. No separate proof automation oracle is introduced. The static audit checks the actual line count including comments and blank lines, the absence of forbidden declaration/placeholder tokens in every Lean file, the explicit toolchain, every named sanity lemma's axiom-audit coverage, and the SHA-256 manifest. The optional kernel audit re-runs Lean and checks the printed axiom sets against an explicit three-axiom whitelist. Cache downloads are an optimization, not a substitute for checking the package.

## Semantic register

### Minimal specification modules (Post-gln)

| Specification | Standalone Lean source | Physical lines | Status |
|---|---|---:|---|
| #1 | [Challenge.lean](NextRiemannChallenge/Challenge.lean) | 185 | Frozen core, open targets and inline quarantined calibrations |
| #2 | [QuantumPCP.lean](NextRiemannChallenge/QuantumPCP.lean) | 116 | Hamiltonian Quantum PCP, scoped deterministic classical reduction; Open* |
| #3 | [OptimalProofSystem.lean](NextRiemannChallenge/OptimalProofSystem.lean) | 67 | Native Cook–Reckhow / Krajíček–Pudlák specifications; Open* |
| #4 | [TwoDefectNormalForm.lean](NextRiemannChallenge/TwoDefectNormalForm.lean) | 75 | **Original, Open*, 3-Phase Crucible Verified**; referee-approved benchmark promotion, not a unilateral SSS+ seat |
| #5 | [ThreeComplementCurrent.lean](NextRiemannChallenge/ThreeComplementCurrent.lean) | 79 | **REFUTED (Round LXXXVI: 22-vertex kernel counterexample to k=3; 30-vertex Truncated Petersen refutes ALL budgets k over ZMod 5; frozen spec preserved byte-identical)** |
| #6 | [CutLocalizedFiveFlow.lean](NextRiemannChallenge/CutLocalizedFiveFlow.lean) | 70 | **Original, Open*, 3-Phase Crucible Verified**; referee-approved benchmark, not an SSS+ seat |
| #7 | [AlternatingSeamCover.lean](NextRiemannChallenge/AlternatingSeamCover.lean) | 72 | **Original, Open*, 3-Phase Crucible Verified**; referee-authorized benchmark, not an SSS+ seat |

Specification #4 uses actual Mathlib bases and labelled occurrences, with all
blocks valid throughout and a common rainbow endpoint at cap D(P)+2. Its
separate audited sanity layer proves literal equivalence with the frozen
Campaign XXVII proposition. The generic represented law remains open.

| Bucket | Proposition(s) | Meaning and scope |
|---|---|---|
| 1A | SchinzelH, PolyUFZTF | Nonempty positive-leading irreducible integer-polynomial systems without a fixed prime divisor. The original M2 fixed-family diagonal tube averages the exact distinct-prime-factor exponents over `[X,2X)`, with eventual positive values. No moving-height generalization or full complex GRH asserted. |
| 1B | StrongGoldbach, MultiPointChowla | Two primes for every even integer at least 4; unweighted Cesàro Liouville correlations at distinct nonnegative shifts, exactly k≥3. The latter is a quarantined all-orders comparator; the exact cutoff translation is proved in the sanity layer. |
| 2 | OddZetaAlgebraicIndependence | Algebraic independence over the rationals of pi and all odd zeta values starting at 3; historical/calibration comparator, not unclaimed. |
| 3A | QLPE | Universal half-prime-divisor density bound for any nonzero division-free integer straight-line-program output, in every real dyadic interval above the fixed epsilon-dependent quadratic-log threshold. The exact gate count is equivalent to the original at-most-s convention by padding with multiplication by the reusable 1. |
| 3B | CliqueLowerBound | Nonuniform bounded-fan-in Boolean DAG circuits with arbitrary reuse, on full adjacency-matrix encoding of simple graphs, all thresholds k. Superpolynomial worst-case gate size over (n,k), equivalent to the nonuniform CLIQUE lower-bound formulation (polynomially many thresholds can be multiplexed). This implies NP is not in P/poly, not merely uniform P ≠ NP. |
| 4 | ExtendedFregeLowerBound | Standard classical implicational/Falsum Hilbert axioms, MP, and fresh abbreviation extensions, no circular definitions. Size is the sum of formula-symbol occurrences. Proof conclusion is a formula in the original variables. A valid proof is finite; not a tree expansion of definitions. |
| 5 | RotaBasisConjecture | For n input bases in an n-dimensional vector space over an arbitrary field, one row permutation per input basis and n column transversals, each linearly independent. Every input element is used exactly once, with no multiple-copy relaxation. |

Only the minimal wire and propositional syntax missing from the standard library is defined here. A gate points to earlier registers by `Fin` indices, and an extension rule introduces the next fresh variable; neither is a bespoke proxy for a different mathematical problem. EF uses the standard symbol-count measure: renumbering distinct identifiers consecutively uses logarithmically many bits per occurrence, so binary name coding changes the measure by at most polynomial overhead. An extension line by itself is not universally true; soundness is established by extending each assignment on the original variables to satisfy all lines, then restricting the conclusion.

## Adversarial interpretation

The sanity layer checks selected classical consequences under the relevant proposition as a hypothesis, exact finite witnesses, DAG fan-out, the Hilbert extension soundness invariant, and the one- and two-dimensional basis cases. These are nontrivial specification checks, not proofs of the conjectures. The positive witnesses are accompanied by an inadmissibility test to catch malformed local conditions. The finite checks are illustrative, not an exhaustive audit of semantics. A maliciously weakened statement can still typecheck. For this reason a pinned short source, quantifier audit, classical reductions, countermodels, and an independent referee are necessary even with a clean build.

The seven original buckets still contain nine explicit proposition definitions, two of which are quarantined comparators. The other seven have no direct matching resolution claim identified in the scoped LX screen; this is not a certification of global novelty, independence, or open status.

## Round LX semantic additions

- The nonzero constant coefficient of the actual complex partition polynomial forces simultaneous **prime powers**, not necessarily primes. The positivity premise follows eventually from the positive degree and leading coefficient of every polynomial in the finite list, so the consequence is nonvacuous. The native `IsPrimePow` witnesses specialize to arbitrarily large twins of prime powers and (n^2+1) prime powers.
- Explicit negative families (2X) and (X^2-1) cannot pass the `Irreducible` criterion.
- A one-gate true circuit handles every zero-clique and every one-clique on a nonempty graph; the superpolynomial lower-bound witness therefore has (k≥2).
- Hilbert traces explicitly prove explosion and double-negation elimination for arbitrary formulas. The extension exercise genuinely introduces a fresh variable, uses its equivalence as a premise and ends with an original-variable formula, in addition to the pre-existing soundness proof.
- The all-order external correlation comparator is translated from the closed natural interval `Icc 1 N` to the original range-indexed statement without changing its exact numerator or normalization. No external proof assumptions are imported.
- All 33 previously checked theorem declarations are retained. Static checking now requires all of their names, the requested new names, the exact proposition register, both inline quarantine labels, and blocks native-decision oracle tokens in addition to the previous forbidden tokens.

## Verified build (30 December 2026)

- Platform: x86_64 Linux; Lean 4.37.1 release commit `6be762c4573d467cf3159beda61a8e74cc269a36`; Mathlib v4.37.1 commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
- `Challenge.lean`: **185 physical lines**, including all imports, comments and blank lines (37,779 / 185 ≈ 204.21 times shorter than gln's Challenge.lean; different scope, not a proof-complexity comparison).
- `lake build`: **Build completed successfully (6709 jobs)**, zero warning/error diagnostics.
- SanityCheck: **52/52 named theorems** (all 33 old declarations plus 19 new ones); the actual source has 1,256 lines. The specification-only line cap does not include the separate proofs.
- `audit_spec.py --kernel`: 52 audited theorem dependencies, each restricted to the permitted standard set; no extra assumptions. All 9 manifest entries verified.

See the [Round LX replay output](../conjectures/next-century-agenda/round-lx/verification.txt) and [Round LIX historical verification](../conjectures/next-century-agenda/round-lix/verification.txt). This certifies the checked proof package and selected semantic consequences, not the truth of the target propositions or global priority.


## Round LXI — Hamiltonian Quantum PCP companion

The 185-line core and its 52 sanity declarations are frozen, including their SHA-256 digests. The additional [QuantumPCP.lean](NextRiemannChallenge/QuantumPCP.lean) is a 116-line **deterministic classical gap-amplification** open proposition, using real rational two-local qubit source instances, fixed rational output thresholds, sparse ordered local matrices, canonical finite bit serialization, and Mathlib's native `TM2ComputableInPolyTime`. This avoids both a QMA oracle and a dense exponential input representation. Real-vs-complex unit-state equivalence is proved for real symmetric Hamiltonians. The classical source QMA-completeness and realification bridges are documented by primary sources, not postulated in Lean. No equivalence to all quantum-reduction or games formulations is asserted.

The companion contains 89 named kernel-checked sanity theorems: exact tensor embedding and contraction, true complex Hermitian expectations and YES/NO equivalences, rational projector energy/collision countermodel, zero/identity valid YES/NO instances, canonical binary encoding injectivity and polynomial length bounds, and actual native TM2 identity computation. Total **141 named theorem checks** (52 + 89), no extra axioms, no forbidden tokens. Full `lake build`: **6743 jobs, zero warnings/errors**. Manifest: 11 entries. See [Round LXI report and replay](../conjectures/next-century-agenda/round-lxi/README.md), [scope firewall](../conjectures/next-century-agenda/round-lxi/firewall.md), and [verification output](../conjectures/next-century-agenda/round-lxi/verification.txt). The companion does not alter the frozen core targets or claim their proof.

## Round LXII — conditional prime implications from the frozen diagonal M2

The original four specification/sanity modules are now all byte-locked: 185-line core, 52 core theorems, 116-line QuantumPCP specification, and 89 QuantumPCP theorems. The new [PolyUFZTFImplications.lean](NextRiemannChallenge/PolyUFZTFImplications.lean) formalizes the complex root product estimate for an origin disk, distinct-factor sublogarithmic degree and the exact coefficient count. Under the *unchanged* PolyUFZTF hypothesis, every admissible fixed pairwise-nonassociate prime-polynomial family has at least `X^(1-η)` simultaneous prime-power tuples for every positive η and every sufficiently large integer X. The proof uses no part of the zero-free tube beyond its origin disk.

The module then deletes proper prime powers using exact finite counting and proves genuine `Nat.Prime` conclusions for Dickson's affine family conjecture (including repeated entries via proved deduplication), Twin Primes, and Landau's n²+1. The [Round LXII report](../conjectures/next-century-agenda/round-lxii/README.md) supplies a stronger classical disk/Harnack argument and an elementary all-fixed-degree determinant deletion proof, explicitly distinguished from the kernel-verified results. Exact CRT holes and close negative roots show why family-dependent thresholds cannot be ignored. The finite tests do not establish PolyUFZTF; the classical implications remain conditional on it. A new [priority firewall](../conjectures/next-century-agenda/round-lxii/firewall.md) records overlapping unverified claims for Twin and Landau and an exact countermodel to a false counting lemma in the latter claim, not a counterexample to Landau itself.

The all-block prime-count theorems `affine_family_primeCount_toNat_lower` and `polyUFZTF_landau_primeCount_lower` preserve the same exponent 1−η after exact proper-power deletion, with no restriction to a dyadic subsequence. The new module contains 50 checked declarations (191 total across all three proof modules). See the Round LXII replay log for the exact build and digest output.


## Round LXIII — all-degree PolyUFZTF-to-Schinzel H bridge

All five previous Lean specification/proof modules are frozen by exact SHA-256. The new [PolyUFZTFToSchinzelH.lean](NextRiemannChallenge/PolyUFZTFToSchinzelH.lean) proves unconditional fixed-polynomial proper-power deletion using the exact iterated derivative polynomial recurrence, native Taylor remainder, rational Lagrange interpolation with integer common denominator, Gauss's lemma over the rationals, finite root counts, and high-exponent injective base-pair counts. It handles every fixed positive-leading irreducible integer polynomial, including nonmonic and small negative-value cases. The saving and threshold depend on the fixed polynomial, with no varying-height uniformity claim.

The headline theorem is the literal conditional `polyUFZTF_implies_schinzelH (h : PolyUFZTF) : SchinzelH`. The stronger checked `polyUFZTF_schinzel_primeCount_lower` gives at least X^(1−η) simultaneous actual prime tuples for every η>0 in every sufficiently large integer block [X,2X) for every admissible finite family, with arbitrary degree and repeated entries. No extra hypotheses beyond the frozen conjecture and frozen family predicates are imported. The conjecture itself remains open.

See the [Round LXIII report](../conjectures/next-century-agenda/round-lxiii/README.md), [antecedents firewall](../conjectures/next-century-agenda/round-lxiii/firewall.md), and [verification](../conjectures/next-century-agenda/round-lxiii/verification.txt). The formalization uses classical determinant-method antecedents rather than claiming a novel classical prime-power estimate.

Verified on x86_64 Linux: 6,879 build jobs, zero warnings/errors, 247/247 audited theorem declarations (56 new), 13/13 SHA256 entries. The new proof module has 1,342 physical lines; the frozen specification remains 185 lines and the QuantumPCP specification remains 116 lines.


## Round LXIV — QLPE exponent and complexity implications

The six previous proof/specification modules are now all locked by exact SHA-256. The new [QLPEImplications.lean](NextRiemannChallenge/QLPEImplications.lean) proves the exact strict-majority inverse threshold from frozen QLPE, a common stretched-exponential-in-log lower bound for nonzero multiples of factorial, primorial and native LCM, and a genuine two-input polynomial DAG reduction from consecutive roots to a nonzero factorial multiple of linear gate overhead. Both resulting superpolylog lower bounds quantify over arbitrary fixed real constants and exponents. The small-prime witness and native ZMod register semantics prove a conditional quasipolynomial modular identity-test criterion; the algorithmic time bound is accounted for classically, not a separate formalized Turing machine theorem.

Unconditional synthesis and magnitude bounds include binary signed constant construction, every register's bound 2^(2^s), an actual reused-wire factorial trace, and Fermat factor products. The source [firewall](../conjectures/next-century-agenda/round-lxiv/firewall.md) distinguishes Zhang's unconditional threshold-exponent obstruction below 3/2 from his fixed-zero-free-strip obstruction below 2. Even if RH holds, neither upper construction refutes exponent 2+ε. No direct counterexample was located, and QLPE remains open. See the [report](../conjectures/next-century-agenda/round-lxiv/README.md) and [verification](../conjectures/next-century-agenda/round-lxiv/verification.txt).

Verified on x86_64 Linux: 6,901 build jobs, zero warnings/errors, 319/319 audited theorem declarations (72 new), 14/14 SHA256 entries. QLPEImplications.lean has 1,054 physical lines, while the two frozen specification files remain 185 and 116 lines.


## Round LXV — complete Extended Frege and exact wire extension semantics

All seven previously accepted proof/specification modules are byte-locked. The new [ExtendedFregeCompleteness.lean](NextRiemannChallenge/ExtendedFregeCompleteness.lean) proves Hilbert deduction for exactly the frozen schemata, including contextual replay into an existing frozen EF budget, ordinary extension-free trace completeness, finite signed truth-table elimination, literal `efrege_complete` and `efrege_sound_and_complete`. The hard-tautology lower-bound witness now provably has at least one actual proof; the explicitly non-vacuous formulation is equivalent to the frozen one. EF lower bounds also imply ordinary Frege lower bounds with the same length measure, without proving either conjecture.

The actual frozen Boolean DAG compiles to one fresh legal extension line per wire, at most 23 symbols per line. All extensions are satisfiable and enforce the exact Boolean gate semantics; their active finite valuation is unique, while inactive variables are unrestricted unless fixed false. Repeated reuse of one wire in a conjunction chain gives exact linear extension-context size 11+23k versus unrolled tree size 6·2^k−5. This is a naive-tree expansion witness, not a lower bound on shortest equivalent formula size or shortest proofs.

See the [Round LXV report](../conjectures/next-century-agenda/round-lxv/README.md), [priority firewall](../conjectures/next-century-agenda/round-lxv/firewall.md), and [verification](../conjectures/next-century-agenda/round-lxv/verification.txt). The strict claims firewall documents an October 2026 unverified NP≠coNP claim with an EF consequence if valid, and distinguishes that claim from accepted resolution. The lower-bound targets remain unproved here.

Verified on x86_64 Linux: 6,903 build jobs, zero warnings/errors, 386/386 audited theorem declarations (67 new), 15/15 SHA256 entries. ExtendedFregeCompleteness.lean has 874 physical lines. The frozen specifications remain 185 and 116 lines.


## Round LXVI — native Cook–Reckhow foundations (Outcome B)

Eight previous proof/specification modules are SHA-256 locked. [ProofSystemFoundations.lean](NextRiemannChallenge/ProofSystemFoundations.lean) adds 114 checked foundational theorems (500 total), not a new open proof-system specification. Canonical binary formula/proof serialization is injective and has exact bit-width-sensitive length bounds; the raw, total executable PlainFrege candidate is verified sound and complete for frozen Formula/FregeRule and rejects malformed input. Native TM2 resource theorems show a finite reachable symbol catalogue and exact polynomial output length from actual machine syntax and step iteration. Real native constant and infinite-image input-dependent transducers expose the independence of soundness, completeness and polynomial clock. Conditional length-simulation hierarchy theorems are verified.

The decisive missing step remains a native `TM2ComputableInPolyTime` witness for the entire sound-and-complete raw Frege candidate. The pinned library explicitly leaves generic composition in `Wanted/`; executable Lean alone does not constitute a uniform TM2 clock. Accordingly **no OptimalProofSystem.lean or new universal open proof-system proposition is admitted**. This is a checked engineering frontier, not a mathematical impossibility result or a proof of NP vs coNP. See [Round LXVI report](../conjectures/next-century-agenda/round-lxvi/README.md), [firewall](../conjectures/next-century-agenda/round-lxvi/firewall.md) and [verification](../conjectures/next-century-agenda/round-lxvi/verification.txt).


## Round LXVII — exact native TM2 composition and parser machines (Outcome B)

Nine previous modules are locked by SHA-256. [NativeTM2Composition.lean](NextRiemannChallenge/NativeTM2Composition.lean) proves the exact unweakened pinned Wanted `Turing.TM2ComputableInPolyTime.comp`. The proof is an attributed Apache-2.0 port of Brian Bernard Taylor's Mathlib PR #47216 (independently replayed and adapted to LXVI's output-length and monotonicity theorems); see the [third-party license](THIRD_PARTY_LICENSE_APACHE_2_0.txt) and [source firewall](../conjectures/next-century-agenda/round-lxvii/firewall.md). It works with heterogeneous and even empty intermediate alphabets, with actual clean stack transfer in two passes. [NativeTM2Primitives.lean](NextRiemannChallenge/NativeTM2Primitives.lean) proves real native reversal, map, duplication, all-raw framed word equality, canonical natural-number validation, and complete native formula-syntax recognition on every raw bit word. Explicit linear clocks include malformed-input cleanup. The total is 645 named theorems, 145 new.

The remaining obligation is a complete native polynomial-time propositional proof-record/inference verifier, not the already checked syntax parser or abstract Frege soundness/completeness. **No OptimalProofSystem.lean or new universal conjecture is admitted.** See [Round LXVII report](../conjectures/next-century-agenda/round-lxvii/README.md) and [verification](../conjectures/next-century-agenda/round-lxvii/verification.txt).


## Round LXVIII — native Tree-Hilbert stages and bounded subroutine compiler (Outcome B)

All eleven previously accepted modules and the Apache third-party license remain byte-locked. The new [TreeHilbertSemantics.lean](NextRiemannChallenge/TreeHilbertSemantics.lean) proves complete all-raw postfix Hilbert soundness and surjectivity onto every frozen tautology, exact serialized-step agreement and the linear all-input orbit bound. [NativeTM2Inference.lean](NextRiemannChallenge/NativeTM2Inference.lean) contains native canonical prefix extraction preserving the suffix, all three typed Hilbert schema emitters, MP prefix matching with scoped canonical-operand correctness, a syntax guard, and raw final packet extraction. [NativeTM2BoundedLoop.lean](NextRiemannChallenge/NativeTM2BoundedLoop.lean) supplies genuine native unary-bounded iteration with exact polynomial workspace-dependent clock; unrestricted iterated duplication is proved non-polytime. [NativeTM2TreePipeline.lean](NextRiemannChallenge/NativeTM2TreePipeline.lean) verifies actual native initializer and exact native finalizer and reduces the full inhabitant to one remaining native raw step witness.

234 new named theorems, total 879. The complete semantic proof function is **not yet** a native polynomial-time proof system: `treeHilbertSerializedStep` still needs a native dispatcher. Consequently `OptimalProofSystem.lean` and the proposed open propositions remain withheld. See [Round LXVIII report](../conjectures/next-century-agenda/round-lxviii/README.md), [scope firewall](../conjectures/next-century-agenda/round-lxviii/firewall.md) and [verification](../conjectures/next-century-agenda/round-lxviii/verification.txt).

## Round LXIX — complete native Cook–Reckhow inhabitant (Outcome A)

The previously missing serialized dispatcher is now an actual total native FinTM2 polynomial-time computation on **all** raw bitstrings. [NativeTM2StateParser.lean](NextRiemannChallenge/NativeTM2StateParser.lean) validates the entire frozen framed state and splits off the arbitrary unread suffix; [NativeTM2Register.lean](NextRiemannChallenge/NativeTM2Register.lean) supplies native fixed-field update, preserved-head suffix call, and tagged branch composition. [NativeTM2Headers.lean](NextRiemannChallenge/NativeTM2Headers.lean), [NativeTM2Packet.lean](NextRiemannChallenge/NativeTM2Packet.lean), and [NativeTM2MPBranch.lean](NextRiemannChallenge/NativeTM2MPBranch.lean) provide exact opcode classification, total framed template emission, and MP matching with a distinct rejection status. [NativeTM2Dispatch.lean](NextRiemannChallenge/NativeTM2Dispatch.lean) proves the new physical dispatcher equals the frozen serialized step on every raw word, including malformed states, idle states, all four opcodes and every failure path. The literal `treeHilbertSerializedStep_native` and `treeHilbertCandidate_native` follow from actual native composition and the frozen loop pipeline, not an abstract computability assumption.

Only after that closure, the new 67-line [OptimalProofSystem.lean](NextRiemannChallenge/OptimalProofSystem.lean) admits the native Cook–Reckhow and Krajíček–Pudlák propositions, with identity external bit encodings and the exact frozen tautology image. [OptimalProofSystemSanity.lean](NextRiemannChallenge/OptimalProofSystemSanity.lean) proves the unconditional inhabitant `proofSystem_exists`, exact image equality, length- and native-time-simulation preorders, the simulation output-length implication, both nonexistence implications, concrete native non-sound/non-complete countermodels, and end-to-end successful and rejected certificates. All fifteen inherited Lean modules and the third-party license are byte-locked.

There are 245 new named theorems, 1,124 total. The new open propositions are not proved; the classical complexity equivalence is explained by Cook–Reckhow, not claimed as a newly formalized NP/coNP theory in this package. See the [Round LXIX report](../conjectures/next-century-agenda/round-lxix/README.md), [scope firewall](../conjectures/next-century-agenda/round-lxix/firewall.md), and [verification](../conjectures/next-century-agenda/round-lxix/verification.txt).

## Round LXX — Campaign XIX Phase 1 (NO-GO / REFUTED)

[CampaignXIXPhaseOne.lean](NextRiemannChallenge/CampaignXIXPhaseOne.lean) is a one-candidate counterexample-first crucible, not an addition to the frozen conjecture register. The joint mixed prime-escape tube uses the exact original M2 prime-factor exponent, an explicit strict-prime indicator, and the divisor indicator of a frozen IntSLP output. Independent projections recover frozen PolyUFZTF and QLPE, but the added binary marker necessarily creates a zero arbitrarily near the origin by the elementary Chebyshev bound even at the singleton [X] and SLP one. The exact singleton conditional-prime slice is equivalent to QLPE. Two genuine SLPs computing 23 and 29 have identical full separate mark marginals on the twin family at [20,40), but different joint escaping-prime cells.

No SSS+ seat is nominated, and neither frozen target is refuted. 60 new named theorems, 1,184 total. All 23 previous Lean files and historical round materials remain byte-locked. Read the [Round LXX report](../conjectures/next-century-agenda/round-lxx/README.md), [primary-source firewall](../conjectures/next-century-agenda/round-lxx/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxx/six-gate-audit.md), and [verification](../conjectures/next-century-agenda/round-lxx/verification.txt).

## Round LXXI — Campaign XX Phase 1 (NO-GO: Gate 4–5 ceiling)

[CampaignXXPhaseOne.lean](NextRiemannChallenge/CampaignXXPhaseOne.lean) is a one-candidate repair crucible. The selected conditional strict-prime half-escape law is binary-marker-free; its singleton is exactly frozen QLPE and fixed-output/unrestricted-scale escape is exactly Schinzel. The half-law is not refuted, but genuine Fermat-product IntSLPs capture arbitrarily large eligible primes, refuting all escape. An eight-gate Landau-family product captures every strict-prime row in a finite window even while ambient half-counts hold. The polynomial fiber bound gives at most D·2^s captured tuples, providing M2-conditional majority protection if 2D·2^s<N^(1−η), not the desired quadratic-log scale. Conditional simultaneous modular and prime-image root witnesses are checked, but no second firewall-safe independent pillar earns Gate 4–5 credit.

86 new named theorems, 1,270 total. All 24 inherited Lean modules and third-party license remain byte-locked; no original seat is changed or nominated. See [Round LXXI report](../conjectures/next-century-agenda/round-lxxi/README.md), [primary-source firewall](../conjectures/next-century-agenda/round-lxxi/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxi/six-gate-audit.md), [verification](../conjectures/next-century-agenda/round-lxxi/verification.txt).

## Round LXXII — Campaign XXI Phase 1 (NO-GO: explicit tableau refuted)

[CampaignXXIPhaseOne.lean](NextRiemannChallenge/CampaignXXIPhaseOne.lean) uses typed noncommutative rational matrix DAGs and exact guarded inversion. Positive-dimensional nonidentity is distinct from vacuous zero on undefined inputs; the Hall identity and d=3 countermodel rule out fixed-small-dimension tests. Actual repeated squaring refutes the polynomial explicit rational-tableau certificate law even with freely chosen witness dimension: the literal gate tape is polynomial in k, whereas a single exact reduced numerator requires exponentially many bits. True reciprocal matrices give the same denominator obstruction even when the final entries have absolute value ≤1. The frozen native TM2 output bound precludes a polynomial-time materializer, not a decision algorithm. The scalar IntSLP embedding transfers QLPE only to its literal modular subcarrier; rational domain validity can fail modulo a prime. A central-bit matrix rendering of CLIQUE and an independent native proof sidecar collapse to existing frozen propositions, and individually idempotent noncommuting inputs do not suffice for Boolean arithmetization.

115 new named theorems, 1,385 total. All 25 inherited Lean modules and the third-party license are byte-locked. No new seat is nominated, and neither general rational-DAG RIT nor a compressed certificate law is refuted. See the [Round LXXII report](../conjectures/next-century-agenda/round-lxxii/README.md), [primary-source firewall](../conjectures/next-century-agenda/round-lxxii/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxii/six-gate-audit.md), and [verification](../conjectures/next-century-agenda/round-lxxii/verification.txt).

## Round LXXIII — Campaign XXII Phase 1 (NO-GO: exact QLPE subsumption)

[CampaignXXIIPhaseOne.lean](NextRiemannChallenge/CampaignXXIIPhaseOne.lean) uses genuine typed GroupSLP wires, Mathlib free/presented groups, permutation actions and determinant-one integer/finite-field matrices. No uncompressed transcript or Cayley-table law is selected. Common-prime half-density for all selected nonidentity registers of a shared DAG at QLPE scale is **exactly equivalent to QLPE**. A three-fixed-generator SL3 embedding uses 5+9s gates and preserves each integer wire and its modular zero predicate. Conversely, an inverse-aware scalar bank compiles a batch into one nonzero IntSLP of size ≤k+(2d²(2d+1)+2)s+1, retaining the same 2+ε exponent. Finite complementary half-fractions expose the marginal-intersection trap; factorial-multiple outputs are invisible under every ambient SL3 permutation action of degree at most n, warning against a polynomial-degree law independently of the congruence metric. The frozen binary-prime tape and finite target are kernel-checked; no full raw-bit group verifier is claimed.

94 new named theorems, 1,479 total. All 26 inherited Lean modules and Apache license remain byte-locked; no new seat admitted. See [report](../conjectures/next-century-agenda/round-lxxiii/README.md), [primary-source firewall](../conjectures/next-century-agenda/round-lxxiii/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxiii/six-gate-audit.md), and [verification](../conjectures/next-century-agenda/round-lxxiii/verification.txt).

## Round LXXIV — Campaign XXIII Phase 1 (NO-GO: local-global obstruction and exact QLPE equivalence)

[CampaignXXIIIPhaseOne.lean](NextRiemannChallenge/CampaignXXIIIPhaseOne.lean) proves an explicit trace/determinant-equal GL2 local/genus countermodel and its actual SL3 block extension: not globally conjugate, yet conjugate in every positive congruence modulus. A surjective S4 quotient certifies a genuinely simultaneous free-group obstruction despite componentwise conjugacy and abelian-image equality. The selected non-strawman `RationalOrbitEscape` law tests two injective tuples, all corresponding components individually rationally GL-conjugate, but no common rational conjugator. A universal-ring fraction-free kernel certificate with exact gate budget and integer lifting proves rational nonconjugacy persists at every prime avoiding a single nonzero scalar SLP. The strict two-distinct-unipotent reverse construction uses 32+9s group gates and proves `rationalOrbitEscape_iff_qlpe` at the same 2+ε exponent and half density. No independent second pillar, no new seat; integral conjugacy and group-specific finite quotients remain distinct.

87 new named theorems, 1,566 total. All 27 inherited Lean modules and Apache license byte-locked. See [report](../conjectures/next-century-agenda/round-lxxiv/README.md), [primary-source firewall](../conjectures/next-century-agenda/round-lxxiv/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxiv/six-gate-audit.md), and [verification](../conjectures/next-century-agenda/round-lxxiv/verification.txt).

## Round LXXV — Campaign XXIV Phase 1 (NO-GO: exact objective/marginal equivalence)

[CampaignXXIVPhaseOne.lean](NextRiemannChallenge/CampaignXXIVPhaseOne.lean) uses actual real PSD trace-one matrices, spectral Gram decomposition, exact partial traces on frozen LocalTerm supports, local/global matrix trace energy, and complex pure-state expectation equivalence. A genuine noncommuting three-qubit singlet triangle has valid overlap-consistent zero-energy pair densities but exact global minimum 1/2, even among mixed states. A separate Bell contraction has entangled minimum zero and sharp real/complex product minimum 1/2. A complete-level marginal family is nonempty at every level and exact at full level. The proposed quantifier-swap principle is precisely equivalent to all-objective ground-energy rounding, including the exact sup-entry/dual-l1 tolerance, even when objective witnesses must be pure and the common density may be mixed. This is convex duality, not a new independent open pillar or a native complexity theorem; no quantum PCP proof, no finite-level convergence rate, and no SSS+ nomination.

122 new named theorems, 1,688 total. All 28 inherited Lean modules and Apache license byte-locked. See [report](../conjectures/next-century-agenda/round-lxxv/README.md), [firewall](../conjectures/next-century-agenda/round-lxxv/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxv/six-gate-audit.md), [verification](../conjectures/next-century-agenda/round-lxxv/verification.txt).

## Round LXXVI — Campaign XXV Phase 1 (NO-GO: constructive coherent compilation ceiling)

[CampaignXXVPhaseOne.lean](NextRiemannChallenge/CampaignXXVPhaseOne.lean) defines actual real orthogonal gates, bounded-arity pairwise-disjoint layers, product input and unconditional trace-out on larger registers. Exact Bell depth-one/zero separation, outside partial-trace cancellation, sq^depth backward lightcones, nonconvex product density matrices, GHZ/signed-orbit sampling and GHZ Pauli-context obstruction provide adversarial calibrations. The selected common-channel rounding law has an explicit physical upper bound, not just convex duality: at most D+1 shallow branches by Carathéodory, D=m(2^k)^2, and a verified coherent selector using disjoint CNOT fanout and Fredkin gates. With b=clog₂(D+1), r=clog₂ n, the full tree uses exactly 3^b n physical sites, depth ≤d+b(r+2)+b(b−1), q≥3, and arbitrary positive slack in sup-entry marginal error. No shared randomness, postselection or uncharged global gate. No finite-bit synthesis, ancilla-free, geometry-restricted or general NLSS/superlog NLTS conclusion. Gate 4–5 failure, no new seat.

231 new named theorems, 1,919 total. All 29 inherited Lean modules and Apache license byte-locked. See [report](../conjectures/next-century-agenda/round-lxxvi/README.md), [firewall](../conjectures/next-century-agenda/round-lxxvi/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxvi/six-gate-audit.md), and [verification](../conjectures/next-century-agenda/round-lxxvi/verification.txt).

## Round LXXVII — Campaign XXVI Phase 1 (NO-GO: exact native certificate decoupling)

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

[CampaignXXVIPhaseOne.lean](NextRiemannChallenge/CampaignXXVIPhaseOne.lean) builds computable lexicographic full-table circuit impossibility formulas (polynomial symbol and frozen binary-index size, no expansion of entire circuit catalogues), exact at-most-gate semantics, injective table tapes, EF/native proof witnesses, a three-gate AND calibration and an explicit half-density count at factor-two gap thresholds. Native tagged joins and finite hardcoding preserve exact all-raw soundness and completeness; actual FinTM2 equality checks and claim relays give a two-way restricted certificate/complete-system correspondence with explicit polynomial overhead. The selected factor-two `CircuitGapProofBarrier` would imply frozen Cook–Reckhow, but is exactly the absence of native sound claim certificates on that slice. Global optimality and p-optimality factor separately, and the converse Cook–Reckhow bridge requires a genuinely reflecting native promise reduction, not a constant hard-table wrapper. Frozen CLIQUE supplies true gap claims but their full table lengths are exponential in the vertex count. No resolution of the gap barrier or external MCSP hardness claim, no verified native uniform table-to-formula compiler, and no new seat.

187 new named theorems, 2,106 total. All 30 inherited Lean modules and Apache license byte-locked. See [report](../conjectures/next-century-agenda/round-lxxvii/README.md), [firewall](../conjectures/next-century-agenda/round-lxxvii/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxvii/six-gate-audit.md), and [verification](../conjectures/next-century-agenda/round-lxxvii/verification.txt).

## Round LXXVIII — Campaign XXVII Phase 1 (provisional GO-TO-PHASE-2)

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

[CampaignXXVIIPhaseOne.lean](NextRiemannChallenge/CampaignXXVIIPhaseOne.lean) uses actual Mathlib basis partitions of labelled occurrences and arbitrary two-block repartitions. TwoDefectNormalForm asks for one rainbow root accessible from every valid partition with maximum color defect ≤starting defect+2. Actual field-uniform greedy dead-end, full Fano characteristic profile and representation obstruction, no zero/one-defect Latin path, explicit two-defect path and a complete 216-state kernel certificate of rank-three identical-basis normal form calibrate the law. Conditional projections give frozen one-copy Rota and quadratic White label-multiset paths for represented bases in degrees k≥rank through exact rank padding and occurrence matching. Unrestricted n² allowance is precisely Rota plus square quadratic connectivity; +2 remains open and survives reported finite searches. This is a Phase-2 falsification target, not a new SSS+ seat, full White resolution or established logical independence. Symmetric White is excluded.

143 new named theorems, 2,249 total. All 31 inherited Lean modules and Apache license byte-locked. See [report and finite replay](../conjectures/next-century-agenda/round-lxxviii/README.md), [firewall](../conjectures/next-century-agenda/round-lxxviii/firewall.md), [six-gate decision](../conjectures/next-century-agenda/round-lxxviii/six-gate-audit.md), [verification](../conjectures/next-century-agenda/round-lxxviii/verification.txt).

## Round LXXIX — Campaign XXVII Phase 2 (provisional pass)

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

[Phase 2 crucible and reproducibility appendix](../conjectures/next-century-agenda/round-lxxix/README.md).
No core statement or inherited module changed. CampaignXXVIIPhaseTwo.lean
adds 132 named theorems: exact basin/level-two equivalence, symmetric basis
swap and field-uniform plateau, all-rank identical-basis monotone repair,
local improper-square repair, unconditional rank-four zero-excess common
root, nonmatroidal exact defect-three saddle, and a genuine low-degree
buffer projection obstruction. The global all-rank signed Latin-square
connectivity ingredient is published external mathematics (not a new
kernel theorem). No proof or refutation of the frozen universal +2 law,
no collapse from the unbounded represented conjunction, no SSS+ admission.

## Round LXXX — Campaign XXVII Phase 3 (promotion-review dossier)

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

[Phase 3 direct paired-defect transport and adversarial crucible](../conjectures/next-century-agenda/round-lxxx/README.md).
CampaignXXVIIPhaseThree.lean adds 90 new audited theorems. The literal
all-rank Latin normal form now holds unconditionally in the kernel,
with common-root cap max(D,2), explicit counted paths and no assumed
signed-cube connectivity theorem. The common-flag family includes actual
non-identical input bases. The field-uniform five-rank shortest-path
peak witness rules out length-preserving local compression, not the
normal-form law. Outcome C is a recommendation for independent
benchmark-promotion review, not a unilateral new seat, a proof of the
unrestricted conjecture, or a claim of logical independence.

## Round LXXXI — approved standalone specification #4

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

[Promotion dossier](../conjectures/next-century-agenda/round-lxxxi/promotion-dossier.md).
The 75-line [standalone specification](NextRiemannChallenge/TwoDefectNormalForm.lean)
imports only three targeted Mathlib modules, contains no proof declarations,
and has exact definitional equivalence with the frozen constant-two
Campaign XXVII law. The separate sanity module adds 106 named theorems:
native symmetry/path invariances, same-labelled-matroid independence
transport even across fields, the intrinsic common complete flag theorem
and field-uniform strictness witnesses, together with direct re-exports
of the three-phase flagship results. The stronger all-rank common-root
cap is max(D,2) for intrinsic complete flags. The unrestricted
representable statement remains Open*: this is approved benchmark
promotion, not unilateral SSS+ admission or a universal proof.

## Round LXXXII — Campaign XXVIII: post-Petersen three-complement current crucible

The new [CampaignXXVIIIPhaseOne](NextRiemannChallenge/CampaignXXVIIIPhaseOne.lean) module proposes the **Three Complement Current Law** on actual finite bridgeless cubic multigraphs: a six-perfect-matching double cover supports a nowhere-zero sum of at most three complement-supported modular-5 circulations. It projects to both TutteFiveFlow and BergeFulkerson, has exact threshold two iff Class 1, and has kernel-checked Petersen, Flower J5 and primary 52-vertex witnesses. Exact fixed-cover/fixed-triple obstructions and disjoint edge-occurrence semantics prevent a vacuous wrapper. This is a provisional Phase-1 research candidate, not a proof of either universal conjecture, a new minimal specification, Master Seat or SSS+ tier. See the [Round LXXXII dossier](../conjectures/next-century-agenda/round-lxxxii/README.md) and source firewall for precise antecedents (notably Ulyanov's oriented-cover programme), reproducible finite search, and open reverse implication.

## Round LXXXIII — Campaign XXVIII Phase 2: cuts, hyperplanes and all odd Flowers

The [Phase Two module](NextRiemannChallenge/CampaignXXVIIIPhaseTwo.lean) keeps the frozen threshold-three candidate exactly unchanged. It proves actual cubic three-cut cap reduction under joint current compatibility, automatic matching-only port alignment, index/scale/isomorphism invariance, and a genuine Petersen multi-cut marginal-vs-joint obstruction. **Every odd Isaacs Flower J_(2m+1), m ≥ 2, is simple, connected, bridgeless, non-Class-1 and has exact active threshold three**, with a uniform native six-cover/current construction. An actual J7 fixed cover has exact threshold four, and the linear hyperplane characterization has a sharp five-versus-six field-size boundary. The all-cover and hard-snark gauntlet supports provisional Phase 3 advancement, not a universal theorem or a new benchmark/seat. See the [Round LXXXIII dossier](../conjectures/next-century-agenda/round-lxxxiii/README.md).

## Round LXXXIV — Campaign XXVIII Phase 3: exact two-cut closure, all crossed W-chains and oriented-cover separation

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

The [Phase Three module](NextRiemannChallenge/CampaignXXVIIIPhaseThree.lean) adds 170 audited named theorems, preserving the frozen three-current law. It gives actual cubic bridgeless two-cut caps, exact restriction and compatible gluing, and unconditional same-budget reductions at 2- and 3-cuts with an explicit bipartite Tait-colored opposite cap. The normalized marked-edge alphabet has ten possible local codes. Every source crossed W-chain of order 52+8k has exact active minimum three, is bridgeless and is not Petersen-colorable, proved uniformly in the kernel with native incidence and boundary relations. Fixed-cover integer o6c4c and active-three feasibility separate in both directions; the distinct-six-matching reverse example has exact minimum three. The [Phase Three dossier](../conjectures/next-century-agenda/round-lxxxiv/README.md) records 101 exact graph instances and orientation/profile replay. Outcome C is a recommendation for independent benchmark-promotion review only: no universal proof, new standalone specification, seat, or unilateral promotion is made.

## Round LXXXV: ThreeComplementCurrent

The [standalone law](NextRiemannChallenge/ThreeComplementCurrent.lean) asks for a single six-matching double cover with at most three nonzero complementary circulations whose sum is nowhere zero modulo five. [Sanity proofs](NextRiemannChallenge/ThreeComplementCurrentSanity.lean) identify it exactly with Campaign XXVIII, transport witnesses through unoriented isomorphisms, and prove componentwise factorization for every budget. The [promotion dossier](../conjectures/next-century-agenda/round-lxxxv/promotion-dossier.md) distinguishes verified calibrations from the open universal statement.

## Round LXXXVI: correction to Specification #5

The [refutation](NextRiemannChallenge/ThreeComplementCurrentRefutation.lean) proves that expanding six Petersen vertices into triangles can force exactly four rows. Expanding all ten eliminates every compatible sum over ℤ/5 even with all six rows. Both classical conclusions still hold on that graph. The prior projected implications and family theorems stand; the universal law does not. [Post-mortem](../conjectures/next-century-agenda/round-lxxxvi/refutation-dossier.md) · [Exact finite replay](../conjectures/next-century-agenda/round-lxxxvi/six-gate-audit.md).

## Round LXXXVII · Boolean Fourier analysis and XOR communication

**Outcome A: spectral flat routing is refuted.** [CampaignXXIXPhaseOne](NextRiemannChallenge/CampaignXXIXPhaseOne.lean) derives FEI and the monochromatic affine formulation of XOR log-rank from one exponential moment. Odd majority defeats even the unpenalized first moment, and also rules out linear influence bounds for either exact positive conical fibre cost. Neither classical conjecture is refuted. [Proof guide and scope](../conjectures/next-century-agenda/round-lxxxvii/README.md).

## Round LXXXVIII · Finite posets and linear extensions

**Outcome A: fair gap transport is refuted.** [CampaignXXXPhaseOne](NextRiemannChallenge/CampaignXXXPhaseOne.lean) projects a comparison tilt to both exact balance and positive-gap CPC. A five-element width-two order satisfies both but rejects every fair two-level endpoint. Adding a chain above it preserves failure. Neither classical statement is refuted. [Dossier](../conjectures/next-century-agenda/round-lxxxviii/README.md) · [December balance priority correction](../conjectures/next-century-agenda/round-lxxxviii/firewall.md).

## Round LXXXIX — Cut-localized integer flows

[Campaign XXXI, Phase 1](../conjectures/next-century-agenda/round-lxxxix/README.md)
tests one signed flow with cap 4 on edges in small cuts and cap 2 elsewhere.
Both Tutte projections are conditional. The integral cut criterion, modular lift,
sharp parallel-core obstruction and JLPT prescribed-boundary separation are
unconditional. The universal mixed-cap assertion remains unresolved. No promotion.

## Round XC — Sharpness and reductions for cut-localized flows

[Campaign XXXI, Phase 2](../conjectures/next-century-agenda/round-xc/README.md)
keeps the Phase 1 law unchanged. Each coordinate of (3,4,2) is necessary.
A two-cut contraction can tighten the surviving mate, but any localized
solution downstairs lifts, so it suffices to test graphs without one- or
two-edge cuts. Block factorization, subdivision and loop reductions, the
even and two-odd cases, and exact interface tests are kernel theorems.
The finite searches are separate evidence. The universal law remains open.

## Round XCI — Three-cut gluing and mixed flow families

[Campaign XXXI, Phase 3](../conjectures/next-century-agenda/round-xci/README.md)
proves orientation-independent transport, exact shore gluing on three-cuts,
parallel-bundle capacities, and two unbounded mixed families. In the
triangular family every solution needs a magnitude at least three in every
cell. Cyclic and planar computations are separate finite tests.
The frozen universal law remains open; registration is a separate decision.

## Round XCII — CutLocalizedFiveFlow, Specification #6

One signed integer circulation must be nonzero everywhere, bounded by four
on edges in cuts of size at most three, and by two elsewhere. The
[standalone sanity layer](NextRiemannChallenge/CutLocalizedFiveFlowSanity.lean)
identifies this target with Campaign XXXI and reduces it to connected,
loopless inputs with every nonempty cut of size at least three and at least
four odd-degree vertices. The two Tutte implications are conditional.
[Promotion dossier](../conjectures/next-century-agenda/round-xcii/promotion-dossier.md).
Neither universal truth nor logical independence is claimed.

### Round XCIII · Campaign XXXII, Phase 1

[Alternating seam covers](NextRiemannChallenge/CampaignXXXIIPhaseOne.lean)
couple a six-matching double cover to a five-row cycle double cover.
The diagonal avoidance strengthening is **equivalent to Petersen coloring**.
The unstrengthened condition holds on the non-Petersen-colorable 52-vertex
chain base. Neither arbitrary five-row covers nor arbitrary unordered six-row
covers always extend. These are witness-level separations, not independence
of the universal statements. [Phase 1 dossier](../conjectures/next-century-agenda/round-xciii/README.md).
No new standalone specification.

In fact, the other three matchings always give the residual Klein flow.
For a fixed ordered BF cover the exact remaining test is one binary circulation
forced to 1 on D₀ and 0 on D₂ (`extension_iff_parity_fill`).

### Round XCIV · Campaign XXXII, Phase 2

[The parity test](NextRiemannChallenge/CampaignXXXIIPhaseTwo.lean) now holds
in the kernel for closed shores and individual components. Even shore size
alone is automatic and insufficient. The universal seam law reduces to
connected simple non-Tait cubic graphs with minimum cut at least three.
Triangle expansion is reversible; arbitrary three-cut gluing requires
compatible witnesses. A connected Celmins–Swart cover fails all twenty
designations, but another cover on that graph works. A four-cover does
not justify appending two rows. The graph-level index-four implication
and the universal law remain open. [Evidence and limits](../conjectures/next-century-agenda/round-xciv/README.md).

## Round XCV — AlternatingSeamCover, Phase 3

[CampaignXXXIIPhaseThree](NextRiemannChallenge/CampaignXXXIIPhaseThree.lean)
proves a seven-bit gluing calculus, the crossed W-chain separation for every
length, and closure under arbitrary binary sums and reversed fusion of the
Petersen fragment. The latter gives simple connected non-Tait examples of
order 12n + 22. Cubic five-row covers project to arbitrary bridgeless
multigraphs, including loops, so the frozen seam conjecture implies the
general five-row conjecture. These are family results and conditional
implications, not a universal existence proof. [Evidence and scope](../conjectures/next-century-agenda/round-xcv/README.md).

## Round XCVI — Specification #7: AlternatingSeamCover

Six perfect matchings double-cover the edges. The first three determine
which edges three even subgraphs must avoid, hit once, or hit once or twice.
The [sanity module](NextRiemannChallenge/AlternatingSeamCoverSanity.lean)
proves equivalence with the frozen Campaign XXXII law, the reduced-domain
criterion, and conditional implications to Berge–Fulkerson, Fan–Raspaud
and five-row cycle double covers, including arbitrary bridgeless multigraphs.
The law remains unproved. [Promotion dossier](../conjectures/next-century-agenda/round-xcvi/promotion-dossier.md).

## Round XCVII · Campaign XXXIII Phase 1: Outcome A

[The 53-vertex obstruction](../conjectures/next-century-agenda/round-xcvii/README.md)
refutes PrefixTriBalancedCSS. Any order balanced at every step incurs at least
114 backward arcs against 227 missing pairs, even without intermediate budget
checks. Both classical conclusions hold on this graph. The single-vertex and
two weaker ordering tests pass here, not necessarily universally. The module
adds 28 audited proofs; there is no new standalone registration.

## Round XCVIII · Campaign XXXIV Phase 1

[PrefixCHCCSS](../conjectures/next-century-agenda/round-xcviii/README.md)
uses the exact frozen ordering predicate, not the refuted split inequalities.
The 71 audited results include both projections, initial restrictions, strong
connectivity reduction, homogeneous lexicographic substitution, sharp recursive
four-cycle powers with optimality, and failures of individual ordering methods.
Universal terminal-only CSS under every-step CHC is equivalent to the full law.
Finite tests are not proofs of the universal law. No standalone registration.

### Round XCIX · Campaign XXXIV Phase 2

[Obstructions and cost gaps](../conjectures/next-century-agenda/round-xcix/README.md):
a smallest failure is strong, dense and strictly exceeds every eligible deletion budget.
Unequal four-cycle substitutions preserve the frozen prefix law. The step constraint
can increase the optimum from four to five without violating CSS. The universal law remains open.

### Round C · Campaign XXXIV Phase 3

[PrefixCHCCSS final tests](../conjectures/next-century-agenda/round-c/README.md):
saturated reduction, unequal directed-cycle substitutions, prime circulant powers,
and the exact quadratic price of imposing all steps. No counterexample found.
The universal law remains open; no standalone registration in this round.
