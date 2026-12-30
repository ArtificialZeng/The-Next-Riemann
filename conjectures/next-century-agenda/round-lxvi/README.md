# Round LXVI — Native Cook–Reckhow non-vacuity and the exact TM2 compiler frontier

**Outcome B — foundational theorems verified; native proof-system inhabitant still open in this package.** In pinned Lean 4.37.1 / Mathlib v4.37.1, a total executable canonical-binary PlainFrege proof-to-formula function is proved sound and complete for the *exact* frozen Formula and FregeRule, including malformed input rejection. Independent actual FinTM2 proofs establish uniform output-length bounds, finite reachable symbol support, and native constant-output countermodels to both missing soundness and missing completeness. The missing step is a verified polynomial-time FinTM2 realization of the general raw proof checker, not logical completeness, serialization, or length simulation. Therefore no `OptimalProofSystem.lean` and no new universal open propositions have been admitted. This is a library/engineering obstruction at the end of this round, not an impossibility theorem for native proof checking, and not a resolution of any classical complexity conjecture. All eight accepted modules and Rounds I–LXV are preserved byte-for-byte, baselined at main `5880c2373cb8eb46f391bb99badf2f600211d1ec`.

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

## 1. Counterexample-first: three distinct non-vacuity failures

1. **Encoding collapse.** The argument types of `TM2ComputableInPolyTime` are arbitrary encoding functions, not injective encodings by construction. The genuine `Turing.idComputer Bool` halts in one step; with both encoding maps constant empty it witnesses `TM2ComputableInPolyTime` for *every* function between arbitrary domain and codomain types. `empty_encoding_accepts_every_function`, `empty_bit_encoding_not_injective` prove this exact bad-encoding countermodel. This is a misuse test, not the definition adopted for the candidate. All actual candidate bits have identity input encoding and the fixed injective `encodeFormula` output. Compare [Mathlib issue #47123](https://github.com/leanprover-community/mathlib4/issues/47123).
2. **Soundness and completeness are independent obligations from runtime.** `constWordTM w` is a real finite-state native machine; it pops one input bit per step, then emits its fixed finite output in the final compound statement, returning the required clean halt state. `constWordOutputs_steps` certifies exactly |input|+1 native steps on every binary input. With canonical output encoding, `Pconst_native` computes the constant tautology bottom→bottom in time X+1, `Pconst_sound` proves soundness, and `Pconst_incomplete` proves it cannot output even var 0→var 0. `Pbad_native` computes bottom with the same native time bound, while `Pbad_unsound` refutes soundness. Neither satisfies the proposed three-conjunct predicate. A stronger nonconstant native calibration is `Pchain_native`: a two-stack machine reads each input bit and prepends an implication with antecedent bottom or var 0 to a fixed tautology. The runtime polynomial is X+2, output symbol size is exactly 3+2|input|, and `Pchain_replicate_injective` and `Pchain_bit_distinct` establish infinitely many outputs and genuine bit dependence; `Pchain_sound` and `Pchain_incomplete` establish soundness and failure of completeness. No spurious complete inhabitant is inferred from any of these real machines.
3. **Symbol count is not raw bit length.** `encodeFormula_unbounded_variable_index` proves that for every bit budget B one frozen one-node formula has canonical binary length greater than B, by the variable index 2^B. Hence the frozen node-count EF lower bound cannot automatically be replaced with raw binary length. The correct classical transfer needs compact renaming (or a bit-width-sensitive bound), and an actual native verifier. We prove the latter structural size bound in Section 3 but do not claim the bonus EF lower-bound implication.

## 2. Native finite stack machines: exact resource theorems

`FinTM2` has finite stack-index, label and internal-state types and a finite input alphabet. Other alphabet types need not be finite. This is not an infinite-data oracle: every push evaluates a fixed function on a finite internal-state set; the syntactic statement tree is finite, there are finitely many labels, and all other stacks start empty. `stmtAlphabet` and `machineAlphabet` form the explicit finite dependent-symbol catalogue. `stepAux_stacksIn` covers all seven native constructors, `machine_reaches_stacksIn` the actual reachability closure, and `finite_reachable_symbols` proves one finite catalogue for *every* input and reachable configuration. Thus the transition maps restricted to these finite sets can be given by finite tables. This does not claim a uniform effective extraction algorithm for arbitrary Lean functions, nor a separate standard-TM simulation theorem.

A native step may execute several pushes, not just one. Let push-cost of a compound statement be 0 for halt/goto, unchanged through load/pop/peek, +1 through push, and the maximum through branch. Induction on the true `TM2.stepAux` proves the length of any stack rises by at most that cost. With C the supremum of the finite label family of costs, each native `FinTM2.step` raises every stack length by at most C. Exact partial-option iteration and the native `EvalsToInTime` witness give:

```
tm2_output_length_bound (tm : FinTM2) :
  ∃ C : ℕ, ∀ (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ),
    TM2OutputsInTime tm l (some l') m → l'.length ≤ l.length + C*m
```

Importantly the initial output stack may coincide with the input stack, and the argument accounts for this via the input-length term. A timeout or absent configuration is not treated as an output. Therefore a native polynomial time witness with time polynomial P has exact encoded output majorant X+C·P(X), with no external alphabet-size, bounded-output or per-instruction-time assumption. The fixed-power theorem follows because a polynomial over naturals satisfies P(n) ≤ P(1)(n+1)^deg P. These are checked for all fixed encodings, in particular identity binary input/output and formula encoding.

## 3. Canonical binary grammar and true bit-length bounds

The actual frozen bot / var / imp grammar is encoded by tags 00 / 01 / 10; a variable tag is followed by each least-significant-first binary digit as `1,b`, then a terminating `0`. Implication is followed by the two recursively encoded children. The unused tag 11 is rejected; binary digits must be canonical (no redundant most-significant zero). `encodeFormula_prefix` proves cancellation even with arbitrary suffixes, and `encodeFormula_injective` is its exact specialization. The code length is 2·p.size plus the sum of 2·i.size+1 over variable occurrences (where Nat.size is the actual binary bit length). For p.Bounded n it is at most p.size·(2·n.size+3); for n≤p.size, at most 2·p.size²+3·p.size. Proof lists are independently framed with 1 per line and terminal 0; explicit EF records include binary n,k. All concatenation boundaries are certified.

For any actual `ExtendedFrege n k Γ` let S be the frozen symbol sum. Its current variable budget k≤n+Γ.length≤n+S, hence k.size≤n.size+S+1. The complete encoded EF record (including context indices) has the checked bit-length bound

    |encodeEFRecord n k Γ| ≤ 2 S (n.size + S) + 4 n.size + 8 S + 5.

This is genuinely polynomial in S and the initial context bit width, not in the numeric label. It is not yet a compact-renaming theorem tying all proof variables to the conclusion size. The parser `decodeFormula` is total: structural prefix reading with input-length fuel, canonical variable decoding and rejection of trailing bits. Its checked semantic theorem is `decodeFormula input = some p ↔ input = encodeFormula p`. This includes invalid inputs, not just well-formed ones.

## 4. The exact executable, sound-and-complete raw proof checker

Constructive structural `DecidableEq Formula` is derived from the frozen syntax. `checkAx1`, `checkAx2` and `checkAx3` pattern-match each exact Hilbert schema and compare the repeated syntactic subformulas. `checkMP` searches earlier lines for q and q→p. `checkFregeRule_iff` proves equivalence to frozen `FregeRule Γ p`. Induction over the newest-first trace proves `checkPlainFrege_iff : checkPlainFrege Γ = true ↔ PlainFrege Γ`, not a weakened semantic rule checker. No arbitrary tautology decision, evaluator clock or inaccessible mathematical witness is used inside the executable checker.

The raw certificate is `encodeFormula p ++ encodeFormulaList Γ`, with no ambiguous delimiters. `decodePlainCertificate_iff` proves successful raw parsing iff the word is exactly this canonical encoding. The parser's formula and line budgets are both derived from actual input length, not from supplied unary padding or an unbounded oracle. `rawFregeCandidate` returns p exactly when the input parses and the trace passes with p among its lines; otherwise it returns the fixed tautology bottom→bottom. In particular malformed words and a forged bottom proof cannot introduce false output. The checker recognizes concrete valid and invalid traces by definitional Boolean evaluation.

The two quantified theorems are literal:

```
theorem rawFregeCandidate_sound (w : List Bool) :
    (rawFregeCandidate w).Tautology

theorem rawFregeCandidate_complete (p : Formula) (h : p.Tautology) :
    ∃ w : List Bool, rawFregeCandidate w = p
```

The surjectivity proof uses LXV's `plainFrege_complete`; it does not choose a proof in the executable function. Classical computation of the proposed checker is polynomial in raw input length: it parses at most L bits and L nodes, comparisons are structural on encodings of length ≤ L, and at most L lines each scan ≤ L² earlier-line pairs. Even conservative repeated copying and stack traversal can be budgeted by a fixed polynomial. **This prose argument is not a kernel-checked TM2 time proof.** The remaining specific obligation is a native polynomial-time machine witness computing this very Boolean-word-to-formula function with canonical output bits on *all* inputs. Executability, semantic surjectivity, and polynomial certificate syntax alone do not establish it. Unlike an arbitrary semantic enumeration, the actual checked algorithm is now fixed; only its machine realization and simulation cost remain.

## 5. Conditional simulation hierarchy, without vacuous conjectures

The eventual faithful definition will require simultaneously (i) native polynomial-time P with identity proof-word input and canonical formula output, (ii) every P(w) tautological, (iii) every tautology p has P(w)=p. Polynomial boundedness means a single polynomial B bounding proof length by conclusion **bit** length. Length simulation of Q by P is one polynomial bound in the competitor's proof-word length; p-simulation requires an actual native polynomial-time translation f with P(f(w))=Q(w) for every w. Negate existence of a p-bounded / optimal / p-optimal member of this nonempty class, respectively. Do not conflate optimal with p-optimal or give the translator arbitrary nonuniform advice.

The elementary transfers are already kernel theorems (without asserting a new class is inhabited):

- `polybounded_proofs_simulate_native`: given a sound native competitor Q and any P which has a polynomial proof-length bound B for all tautologies, the output length of Q is bounded by polynomial L, so every Q proof of word length n has a P counterpart of length ≤ (B.comp L).eval n. Monotonicity of natural-coefficient polynomial evaluation is proved. The result covers all raw words and requires an actual native time witness for Q.
- `native_translation_implies_length_simulation`: from a genuine native polynomial-time f with P(f(w))=Q(w), bound |f(w)| by the native output theorem and take f(w) as the simulation witness.

Once the inhabited specification is available these yield `NoOptimalProofSystem → NoPolyBoundedProofSystem` and `NoOptimalProofSystem → NoPOptimalProofSystem` by contrapositive. The generic quantified theorems `no_length_optimal_implies_no_polybounded` and `no_length_optimal_implies_no_native_poptimal` also implement both contrapositives for any class S satisfying the displayed sound/native-time premises (the second needs only the native translators). These are conditional hierarchy theorems, not a new admitted proposition register. The textbook TAUT/coNP-completeness bridge and the full EF bonus would additionally require the corresponding native machine reductions and proof-name normalization; no external result is silently added as a Lean assumption. See the [priority and semantics firewall](firewall.md).

## 6. Exact library obstruction and repair roadmap

The pinned source [`Wanted/Computability/TuringMachine/Computable.lean`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Wanted/Computability/TuringMachine/Computable.lean#L23) explicitly lists `proof_wanted TM2ComputableInPolyTime.comp`, not a theorem exported by the actual [`Mathlib/Computability/TuringMachine/Computable.lean`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/TuringMachine/Computable.lean) import. This tiny diagnostic reproduces the gap (its intentionally failing command is separate from the clean package build):

```lean
import Mathlib.Computability.TuringMachine.Computable
open Turing
example (f g : List Bool → List Bool)
    (hf : TM2ComputableInPolyTime id id f)
    (hg : TM2ComputableInPolyTime id id g) :
    Nonempty (TM2ComputableInPolyTime id id (g ∘ f)) :=
  TM2ComputableInPolyTime.comp hf hg
```

The dot form resolves to the unrelated `Function.comp`, causing an application type mismatch (exact exit/output in `verification.txt`). This is a real missing programming lemma, not a logical contradiction in TM2. The native `idComputableInPolyTime`, forgetful maps and statement semantics do exist. There are external compositional-machine projects, described in the firewall; they are not dependencies of this package, and their correctness, pin compatibility and kernel audit have not been independently replayed here. A generic `Computable` theorem, Type-level recursive function, or different cost model is not a native polynomial clock.

Minimal next engineering steps:

1. A verified compiler for finite control, disjoint work stacks, copying/transferring/reversing words preserving order, branch and loop macros, with clean entry/halt conventions and explicit step counts. Derive native sequential composition using the output-length theorem above; charge all transfers and cleanup.
2. Compile the already fixed canonical parser into this machine language (including malformed words, binary index comparisons, exact delimiter validation, parse stack memory and bounded control). Prove successful parse and rejection on every raw word, not only a subset supplied as a subtype.
3. Compile the frozen Frege rule checker with actual bit equality and backwards membership search, preserve conclusion bits, output the checked conclusion or fixed fallback, and prove a single native polynomial clock. Match the executable `rawFregeCandidate` exactly using its checked parser/semantic equivalences.
4. Only then state `IsProofSystem`, certify an actual inhabitant and register the three open conjectures. Attach the native hierarchy transfers; for the EF bonus separately implement extension checking and compact variable-index renaming in the frozen system. A longer proof-checker library is acceptable outside the compact specification, but no clock or soundness proxy is acceptable.

The key non-vacuity gate is not negotiable. The theorem `rawFregeCandidate_complete` is genuine mathematical completeness but the native witness remains unproved here. An abstract impossibility of establishing one is **not** asserted. Do not import an unchecked external machine library or declare the open propositions under an unverified inhabitance assumption merely to achieve Outcome A.

## 7. Reproduction and scope

See [ProofSystemFoundations.lean](../../../lean4_challenge/NextRiemannChallenge/ProofSystemFoundations.lean) for the helper-only proofs, [firewall.md](firewall.md) for exact sources and claim collisions, and [verification.txt](verification.txt) for clean pinned build and audit logs. No new Century Challenge open proposition is introduced; no frozen proposition is strengthened or weakened.

The helper file has 1,646 physical lines and 114 new named theorem declarations. Total named audit coverage: 500 (52 core + 89 QuantumPCP + 50 PolyUFZTF + 56 Schinzel + 72 QLPE + 67 ExtendedFrege + 114 foundations). The frozen 185-line Challenge and 116-line QuantumPCP remain unchanged; the requested <200-line new specification is intentionally absent.
