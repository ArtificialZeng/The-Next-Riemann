# Round LXVIII — proof-system inhabitance and native machine scope firewall

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

## Primary definitions and antecedents

The project continues the classical polynomial-time surjection onto TAUT model of [Cook and Reckhow (1979)](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf) and the optimal/p-optimal distinction of [Krajíček and Pudlák (1989)](https://users.math.cas.cz/~pudlak/propositional.pdf). There is no novelty claim for the existence of classical propositional proof systems, Hilbert tree proofs, or the fact that tree certificates need not be short. Here the engineering target is the literal native `TM2ComputableInPolyTime id id` interface and frozen canonical output words. In particular, no implication from an optimal machine to a length-optimal machine is claimed equivalent to the nonexistence of p-optimal systems or to NP vs coNP.

The exact pinned [Mathlib native interface](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/TuringMachine/Computable.lean) is used as before; its `haltList` requirement specifies cleanup and initial state, not merely existence of an output. The already frozen LXVII port of [Mathlib PR #47216](https://github.com/leanprover-community/mathlib4/pull/47216), Brian Bernard Taylor's Apache-2.0 source, supplies the exact generic composition theorem. Its source attribution and `THIRD_PARTY_LICENSE_APACHE_2_0.txt` are preserved byte-for-byte. The bounded-loop, prefix extraction, specific inference subroutines and RPN semantics in this round are independently developed from the frozen native primitives and exact Hilbert calculus, with no further external code imported.

A targeted primary-source search on 30 December 2026 again located [DominicBreuker/cook-levin-lean](https://github.com/DominicBreuker/cook-levin-lean), documenting a small register-language compiler and verified polynomial-time machine model bridges for Cook–Levin. Related compositional-polytime and lean-np-hardness repositories, version compatibility and licensing caveats are recorded in the immutable LXVII firewall. These are relevant antecedents; we have not independently replayed or imported their code, and do not claim a world-first native proof checker. The prior LXVI claims firewall remains applicable to unaccepted conflicting complexity-separation claims. The inspected sources do not establish a resolution of the exact three proposed open proof-system propositions; neither a claimed complexity separation nor a successful partial native compiler implies such a resolution.

## Hard scope register

- Genuine native polynomial-time machines: initialization, fixed-template typed formula emission, raw MP word matching with typed correctness, exact canonical prefix packet extraction, canonical syntax guard, header stripping and final packet extraction; exact native composition gives final serialized-state output. The two unguarded typed inference interfaces have explicit adversarial raw-word countermodels, preventing an all-raw soundness overclaim.
- Genuine native generic bounded looping: one actual native subroutine witness is an explicit hypothesis, and a uniform polynomial bound on all iterates is required. Unrestricted repeated duplication is rigorously not native polynomial-time, so the bound cannot be silently discarded.
- Genuine semantic verifier: raw Tree-Hilbert candidate including malformed fallback, complete certificates for every frozen tautology, the exact serialized step and all-raw linear orbit bound. Native lowering of that step is not a consequence of semantic executability.
- Remaining obligation: construct the actual native `TM2ComputableInPolyTime id id treeHilbertSerializedStep` witness. If achieved, the native pipeline theorem supplies the full inhabitant. No `OptimalProofSystem.lean`, `IsProofSystem`, `NoOptimalProofSystem`, `NoPOptimalProofSystem` or `NoPolyBoundedProofSystem` is newly admitted here. We do not assert a general impossibility of completing the remaining native machinery.

The correct verdict is therefore honest Outcome B, not Full Closure. The final unresolved issue is not Hilbert logical completeness, input/output encoding, workspace growth, individual schema emission, MP's canonical comparison, or generic repeated-call clock accounting; it is the all-raw native serialized inference dispatcher that connects them.
