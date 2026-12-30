# Round LXXVII — Campaign XXVI Phase 1: proof-certificate rigidity at a circuit-size gap

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: NO-GO / EXACT NATIVE CERTIFICATE DECOUPLING (Gates 4–5).** The one selected candidate, `CircuitGapProofBarrier`, concerns a factor-two gap in the minimum size of a Boolean circuit for an explicit full truth table, with proof length measured in its actual finite-bit instance size and with every proof system a total native Mathlib FinTM2 Cook–Reckhow system. It survives the finite counterexample screen, has a genuine nontrivial strong promise, and would imply frozen `NoPolyBoundedProofSystem`. But an exact, all-input native verifier/production correspondence eliminates the ambient proof-system completeness constraint; optimality and p-optimality factor separately. No two independent open pillars have been established. The gap barrier itself is **not refuted or proved**, nor is a reverse reduction from general tautologies to full-table gap instances asserted. No SSS+ seat is nominated.

## 1. The single candidate and its resource units

For $n$ Boolean inputs, let $R=2^n$, $f:\{0,1\}^n\to\{0,1\}$, and $s>0$. Let $L(f,s)$ be an actual frozen `Formula` saying that no frozen `BoolCircuit (Fin n) s` with any selected wire computes $f$. Appending unused false-constant gates makes the exact-size and at-most-size versions equivalent, including arbitrary output wires; input gates and constants count. The strong promise is that no circuit of size $2s$ computes $f$. A valid weak claim may also occur in the intermediate region; no promise reversal is used.

The candidate states that there do not exist a native `IsProofSystem P` and $B\in\mathbb N[X]$ such that, for every strong-promise instance, there is a raw proof word $w$ satisfying
```text
P w = encodeFormula (L(f,s)),    |w| ≤ B(2^n+n+s+1).
```
It is one joint proof-length/circuit-threshold statement, not the conjunction of two conjectures. One system and polynomial must work for **all** such tables, across all positive thresholds. The factor-two gap avoids just reprinting the exact MCSP certificate equivalence. The selected scale is the full table length, NOT $n$, the size of a succinct input circuit, or a padded formula length. The exact tape `gapTape` is two terminated unary fields followed by lexicographic table bits; `gapTape_injective` and `gapTape_length` give length $2n+2s+2+R$, between $D=R+n+s+1$ and $2D$.

## 2. Counterexample-first native calibrations

**Formula semantics.** `rowEncoding` and `fixedCircuitEncoding` check a fixed DAG using genuine Tseitin equations. An explicit finite circuit catalogue checks exact semantics on small cases; its all-circuit disjunction is explicitly exponential and is NOT used by the candidate. The separate computable `uniFullLowerBound` uses just $sR$ variables indexed by wire and truth-table row. For gate $j$, it ORs the $n+2+j+2j^2$ actual allowed gates, each choice conjoining its wire equations over **all** rows. Thus a choice cannot depend on the row. It also ORs one common output index with the required output on all rows. `uniBuild_from_blocks` extracts a well-typed circuit from a satisfying valuation; `uniCircuitVal_wire` realizes any genuine circuit as a valuation. `uniFullRows_bijective` establishes canonical complete nonduplicated row enumeration. The exact formula theorem is `uniFullLowerBound_atMost`; `uniFullLowerBound_exact` is the exact-size version.

The candidate uses this compact construction, with explicit symbol bound
```text
K = ((28R+6)(n+2+s+2s²)+6)s + (28R+6)s + 11.
|encodeFormula(L(f,s))| ≤ K(2·Nat.size(sR)+3).
```
`gapClaim_bits` packages the bound in the explicit polynomial
```text
C(D) = (((28D+6)(D+2+D+2D²)+6)D+(28D+6)D+11)(2D²+3).
```
This is degree six, conservative; it charges frozen binary variable indices and avoids an exponential expansion of the catalogue of full circuits. The direct ordinary writer takes polynomially many elementary bit operations in $D$. **No uniform native FinTM2 compiler for this entire writer is asserted**; the exact native theorem below uses the actual canonical formula as the claim input.

**Non-vacuity.** One-wire identity is realizable; one-wire negation is not, and its genuine compact claim has an EFProof. The actual two-input AND table has minimum exactly three gates (both input gates plus conjunction), with impossibility at two verified by an exhaustive finite catalogue on the four rows. Thus `andGap` has weak threshold one, strong threshold two, and both an EFProof and a raw proof in the frozen Tree-Hilbert native system. This is more than a zero-budget example. Counting yields
```text
|easyTables(n,t)| ≤ t(n+2+t+2t²)^t,
|hardTables(n,t)|+|easyTables(n,t)| = 2^(2^n).
```
For every $n\ge4$ and $64ns\le 2^n$, $s>0$, at least $2^{2^n-1}$ full tables have circuit size greater than $2s$ (`half_tables_factor_two_gap`). In particular there is an exponentially large family of genuine strong-promise instances at a fixed constant fraction of the $2^n/n$ scale, subject to the exact inequality. This is counting, not an efficient algorithm to find a hard table.

**Actual native anti-hardcoding.** `joinProofMap` dispatches on one leading bit using the frozen tagged FinTM2 stack machines and only a *syntax* guard for the empty input. Both branches retain exact outputs; the empty input returns `bot → bot`. It combines arbitrary total native sound maps with a complete fallback, p-simulates both sound branches by one-bit prefix translation, and is a genuine complete native system when one branch is complete. `finite_gap_claims_short` hardcodes any finite list of true gap claims with proof length at most its length, while retaining the Tree-Hilbert fallback. In particular `andGap_one_bit_native` gives a one-bit proof in a genuine system. Native finite hardcoding cannot force uniform polynomial optimality: the four-reflexive-formula counting witness proves that no system matches every other system's proof lengths exactly, which is not a resolution of polynomial or p-optimality.

## 3. Decisive native theorem: completeness is not the mixed resource

For an arbitrary first-frame claim $b$ and proof suffix $w$, write `claimPacket b w = encodeBitDigits b ++ w`. A native verifier $V$ is a genuine FinTM2 machine returning one Boolean bit and is sound on **every raw word**: on acceptance its extracted first-frame claim is an exact encoded tautology. In particular malformed/empty frames cannot be accepted as valid conclusions. A verifier covers the slice if each strong instance has a certificate suffix of polynomial length which accepts its canonical weak formula. Off this slice it may accept other tautologies, but never a non-tautology or malformed conclusion.

* Forward: `claimCheck P` computes $P(w)$ on the suffix while retaining $b$, frames and reverses the result, and invokes the frozen native pair-equality machine. `claimCheck_packet` proves acceptance iff $b=P(w)$. `claimCheck_sound` covers all raw words, not just canonical inputs. No tautology decision procedure is being assumed.
* Reverse: `claimRelay` frames and duplicates the raw input, invokes $V$ only on one copy, and selects the extracted first-frame conclusion on acceptance or the fixed valid fallback on rejection. `claimRelay_native` is actual FinTM2 composition; `claimRelay_sound` proves total semantic soundness. Joining with the frozen complete Tree-Hilbert machine makes the output a true Cook–Reckhow system. For a certificate of length $B(D)$ the complete-system proof length is at most $2C(D)+B(D)+2$, accounting for the frame terminator and prefix bit.

The kernel theorem `sliceCoverage_exists_iff_verifier`, specialized as `circuitGapProofBarrier_iff_no_native_certificate`, gives the exact two-way correspondence. There is no requirement that the verifier enumerate every tautology. Pointwise finite sets of covered hard tables are exactly preserved (`hard_certificate_mass_exact` / cardinal equality), not just estimated in expectation. Thus the apparently joint barrier is a single restricted certificate question in this actual native model.

## 4. Why there is no second seat

* `circuitGapProofBarrier_implies_cookReckhow` follows by substituting the explicit polynomial formula bound into a polynomially bounded proof system. This is a conditional consequence, not a proof of the barrier or of NP≠coNP.
* `gapOptimal_factorization` and `gapPOptimal_factorization`: existence of a globally optimal (respectively p-optimal) native system with gap coverage holds **iff** such an optimal system exists and the slice verifier exists. Ordinary polynomial simulation composes the lengths and already transfers all these certificates. The two pieces do not create an additional mixed principle. Neither optimality existence nor its negation is inferred from coverage alone.
* `circuitGapProofBarrier_iff_cookReckhow_of_reflecting_map` identifies an exact **sufficient missing step**: a uniform native reflecting reduction on raw encoded formulas to the canonical gap claims, with polynomial instance-size bound and strong-promise output for true tautologies. The all-input soundness condition reflects tautologicity rather than decorates a fixed true formula. `claimVerifier_pullback` and `sliceVerifier_full_coverage` then construct the actual global polynomial system. A constant hard-table wrapper is refuted by the encoded bottom (`constant_gap_claim_not_reflecting`). The reduction is **not constructed**, and its necessity is not claimed. In the conventional full-table model, a deterministic promise reduction from TAUT to the corresponding coGapMCSP problem is the substantial missing hardness issue; exact MCSP hardness is already a famous independent comparator, not a free semantic encoding.
* `cliqueLowerBound_gap_claims` gives a genuine frozen CLIQUE bridge at the semantic level: complete arbitrary adjacency bits by deleting loops and requiring both orientations, relabel inputs bijectively and keep the gate/output budget exactly. Frozen CliqueLowerBound supplies strong gap instances at every specified polynomial vertex-scale gate budget. Their full truth tables have $2^{n^2}$ rows. This produces true circuit lower-bound claims, not short- or long-proof estimates at table scale. It does not prove a converse or a new nonuniform lower bound.
* Frozen EF completeness supplies valid proofs of every true gap claim, not polynomial EF bounds. Native Tree-Hilbert completeness is not an efficient EF verifier compiler; the frozen EF symbol-size lower bound and exact encoded bit complexity are not silently equated.

The classical exact-threshold comparison is explicitly known (Hirahara–Ilango 2025), and the promise variant lives in the same certificate landscape. Our exact native theorem does not identify all conventional polynomial-time models with FinTM2 or claim an all-input native full-table writer. It does show that merely requiring a complete or globally optimal native proof system cannot provide independent mixed rigidity. See the [firewall](firewall.md) for the original comparators and the [six-gate decision](six-gate-audit.md).

## 5. Disposition

Do not add an SSS+ seat. Retire this bare full-truth-table certificate/optimality crossing as a nomination track; the gap certificate barrier and uniform MCSP hardness questions remain genuine research problems. A genuinely new proof-theoretic reduction with controlled length could reopen it, but neither a semantic sidecar nor extra quantifiers creates one. Recommended Campaign XXVII: **matroidal simultaneous independent transversals and basis-exchange rigidity**, using the exact frozen one-copy RotaBasisConjecture and primary-source screening of exchange/packing, multilinear and characteristic-dependent extensions before selecting a law. Do not simply restate Rota or a known matroid packing theorem.

Verification: [verbatim local pinned kernel and integrity replay](verification.txt).
