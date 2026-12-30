# Round LXVII — Full native TM2 composition and a reusable finite-bit parser library

**Outcome B: Stage-1 milestone achieved.** The exact unweakened Mathlib v4.37.1 Wanted `Turing.TM2ComputableInPolyTime.comp` is kernel-verified locally, with distinct external/internal alphabets, empty intermediate alphabet, finite control, and exact clean-halting semantics. We independently replayed Brian Bernard Taylor's Apache-2.0 Mathlib PR #47216 and adapted the resource proof to the frozen Round LXVI length and monotonicity theorems; this is an attributed version-pinned port, not a claim of invention of mathematical composition. The round also proves genuine native finite machines for reversal, bitwise mapping, word duplication, canonical framed equality **on every raw bit word**, canonical natural-number validation, and **full recognition of the exact frozen binary formula language** on every raw word. All nine frozen proof/specification modules and all historical rounds I–LXVI remain byte-identical. The complete native Frege certificate verifier is not yet proved: no `OptimalProofSystem.lean` or new universal proof-system conjecture is admitted. This resolves the precise composition bottleneck and syntax/comparison stages, but not the final Cook–Reckhow inhabitance gate or any complexity separation.

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

Baseline: main `e12b8582a22042f37bc1a8531372591544b5e02f` (v2.2.0 release). Lean `6be762c4573d467cf3159beda61a8e74cc269a36` (v4.37.1), Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (v4.37.1).

## 1. Counterexample-first: genuine finite-machine hazards

The previous round already proved the constant-empty encoding trap and the exact finite reachable alphabet invariant. We now avoid a subtler mistake: an intermediate alphabet can be **empty**. `FinTM2` requires `Fintype` only of its input alphabet, finite stack indices, finite labels and finite internal states. In composition the second machine's input alphabet is finite; the matching external intermediate alphabet and the first machine's output alphabet are equivalent to it, without an additional assumption in Wanted. Finite does not mean inhabited. A purported transfer statement `push k (fun v => default)` cannot be defined for an empty target type even if the branch is never executed. The real compiler instead carries an optional symbol and optional default, and proves that a transfer of a genuine symbol makes that default present. When the intermediate alphabet is empty, both transfer loops complete without pushing an element. No `Inhabited βΓ`, `Nonempty βΓ`, or additional Fintype premise is imposed.

An independent native calibration proves `comp_empty_actual`: erase every arbitrary Boolean word into a **genuinely empty output alphabet**, then run a second actual TM2 with empty input alphabet and output `[true,false]`. This is not a vacuous empty-domain example. The erasure clock is X+1, the emitter's fixed clock is 1. Composition through an empty alphabet works even for arbitrary nonempty source words. `comp_heterogeneous_alphabet` separately uses actual Bool and Fin 2 stack alphabets linked by an explicit equivalence. The external output words retain the input order. A single transfer stack that pushes in the wrong order would reverse the intermediate word; two passes are essential.

Nor does a machine producing valid formula syntax thereby certify truth. `syntax_recognition_not_tautology_check` proves that the exact native syntax recognizer accepts the canonical encoding of bottom, while bottom is not a tautology. This explicitly prevents rebranding a syntactic validator as the Cook–Reckhow inhabitant.

## 2. Exact composition theorem

[LXVII's composition module](../../../lean4_challenge/NextRiemannChallenge/NativeTM2Composition.lean) proves the literal native signature:

```lean
theorem Turing.TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (h1 : Turing.TM2ComputableInPolyTime ea eb f)
    (h2 : Turing.TM2ComputableInPolyTime eb ec g) :
    Nonempty (Turing.TM2ComputableInPolyTime ea ec (g ∘ f))
```

The definition references the actual native `TM2.Stmt` syntax, not a proxy instruction-count model. Let M1 and M2 be the machines in h1 and h2. Their stacks form the dependent alphabet over `M1.K ⊕ (M2.K ⊕ Unit)`; their program labels form `M1.Λ ⊕ (M2.Λ ⊕ Bool)`. The last stack is the temporary transfer stack; the last two labels implement the two transfer passes. Internal control is the product `M1.σ × M2.σ × Option (M2.Γ M2.k₀)`. All new control/index types are finite. Combined input/output stack indices are the first machine's input and second machine's output. The alphabet conversion is exactly h2.inputAlphabet.symm ∘ h1.outputAlphabet.

The first lifted halt is redirected to the first transfer entry. Every lifted statement preserves the other bank and inactive control. The `liftS_upd1`, `liftS_upd2`, `liftS_updT`, `stepAux_lift1/2` and `iter_lift1/2` theorems prove the full actual step simulation. The first transfer (`tr1_run`) converts the intermediate output symbols into the temporary stack, reversing them while emptying the first output stack. The second (`tr2_run`) reverses into the second input stack and clears the temporary stack. The lifted final halt matches **exactly** `haltList` of the whole native machine, since the original two `haltList` specifications require all nonoutput work stacks empty and the state reset. This is not merely a claim that an output can be found in one of the stacks.

For raw input length N, first and second clocks P1, P2 and intermediate bit length B, the exact counted run has n1 + (B+1) + (B+1) + n2 steps. Let C be the first machine's constant from LXVI's `tm2_output_length_bound`. Then B ≤ N+C·P1(N), and monotonicity of P2 (the frozen `natPolynomial_eval_monotone`) yields the explicit polynomial clock

    P = P1 + 2·(X+C·P1+1) + P2.comp(X+C·P1).

`composition_clock_majorant` separately certifies this time accounting in the native polynomial semiring. The result handles all supplied encodings uniformly and does not require that the encodings be injective. Injectivity is an independent semantic requirement for using an encoding in a proof-system specification. In particular this theorem cannot repair an arbitrary dishonestly chosen encoding.

### Provenance and precise closure scope

The exact proof is publicly developed in unmerged [Mathlib PR #47216](https://github.com/leanprover-community/mathlib4/pull/47216); the [source firewall](firewall.md) specifies the head commit and SHA-256, and discusses related repositories and licensing. Taylor's original 706-line source compiled unchanged under our pins. The local 714-line derived module retains the copyright and uses our LXVI theorems for the final bound. The full Apache-2.0 license is shipped in the package. The upstream Wanted file is not modified or imported. The result closes its exact type inside this package, **not a claim that this upstream PR has merged**. All 20 named composition theorems are audited; no priority over Taylor or other classical/Lean composition results is claimed.

## 3. Actual native finite machines and exact clocks

The following are concrete `TM2ComputableInPolyTime` witnesses (not polynomial-time claims about arbitrary Lean recursion). Let N denote the length of the encoded input word.

| Machine | Actual result | Native clock |
|---|---|---:|
| `reverseMap_native f` | `(w.map f).reverse`, for every Boolean word and fixed Boolean map | N+1 |
| `reverseWord_native` | `w.reverse` | N+1 |
| `mapWord_native f` | `w.map f`, with two physical stack passes restoring order | 2N+2 |
| `duplicateWord_native` | `w ++ w`, each source symbol copied into two scratch stacks and restored | 3N+3 |
| `rawPairEqual_native` | canonical, doubly-terminated framed-word equality, with malformed/trailing rejection | N+3 |
| `framedDigitsOK_native` | exact frozen natural-number word recognition, canonical binary digits | N+1 |
| `prefixShapeOK_native` | rooted binary-tree arity validation (tokenized false=leaf, true=binary node) | 3N+5 |
| `rawFormulaOK_native` | exact frozen formula-word recognition, on **all raw bit strings** | 4N+6 |

The native proof is in [NativeTM2Primitives.lean](../../../lean4_challenge/NextRiemannChallenge/NativeTM2Primitives.lean). Each witness has finite alphabets and control, physical native stacks, an explicit step-iteration theorem including input exhaustion, and a native `TM2OutputsInTime` proof matching the prescribed clean halt. The duplication machine genuinely preserves two copies and handles empty words, rather than only renaming or transferring an existing stack. The composition calibration `reverse_twice_native` composes the two actual reversal machines via the new generic native composition theorem; `reverse_shape_native` and `reverse_formula_native` compose reverse with actual native recognizers. These are complete native executable stages, not a menu of proposed types awaiting a proof.

### Raw equality of two arbitrary words

Use the frozen `encodeBitDigits x`, with the tag 1 before each bit and delimiter 0. The new `encodeRawPair (x,y)` is `encodeBitDigits x ++ encodeBitDigits y.reverse`. Both frames are terminated. The reversal is part of the explicit injective encoding, not an approximation. `encodeRawPair_injective` uses exact frozen frame prefix cancellation, and encoded length is 2(|x|+|y|)+2. The actual native equality function is defined on *every* raw Boolean word; `rawPairEqual_iff` proves

    rawPairEqual w = true ↔ ∃ x, w = encodeBitDigits x ++ encodeBitDigits x.reverse.

The comparison loads the first frame into a scratch stack and compares the second frame against it. It never trusts a supplied length or silently truncates unequal words. `rawPairEqual_encoding` specializes to x=y on canonical pair input. At invalid or truncated input, it consumes residual input, clears the scratch stack and resets control before halting false. The exact raw correctness and one explicit terminating delimiter per field reject trailing junk and ensure the machine's proof is uniform on all raw words, not only well-formed subtypes.

### Full raw canonical formula recognition

The frozen formula code is 00 for bottom, 01 followed by canonical framed least-significant-first binary variable digits, 10 followed by two recursive formulas for implication, and forbidden tag 11. The validator runs a pending-slot count starting at one. A leaf consumes a slot, a binary node consumes one and creates two. The separate token shape theorem `prefixShapeOK_iff` characterizes exactly the shapes of frozen Formula trees, without treating token-level shape as raw parsing.

The full `rawFormulaOK_native` machine uses three Boolean stacks and five labels. It reads actual raw tag bits, stores unfinished slots as a unary work stack, validates framed variable digits with the exact canonical end flag (zero has the empty digit sequence; nonempty digits end in 1), accepts only at a completed root and exhausted input, and explicitly drains the input and pending slots on every failure. The complete kernel theorem is

```
rawFormulaOK_iff (w : List Bool) :
    rawFormulaOK w = true ↔ ∃ p : Formula, w = encodeFormula p
```

and `rawFormulaOK_decode_iff` proves exact equivalence with the frozen `decodeFormula`, not a different grammar. `rawFormulaOK_reject_trailing` universally rejects any nonempty suffix after a valid formula. Concrete illegal tags, truncated children, noncanonical zero, and valid var0/identity strings are checked as well. `formulaEncoding_native_recognizer` packages a genuine existence proof for a sound and complete **syntax** recognizer in the native model. This is the important new positive non-vacuity milestone, but the target language of a proof system is **tautologies**, not all formulas.

## 4. The remaining native proof-verifier gate

The frozen LXVI `rawFregeCandidate` is already executable, total, sound and complete as a Lean function. Its unannotated proof-list decoding, Frege rule checks, and semantic proof are unchanged. We attempted to lower the checker into actual native machines by first establishing robust input-language recognition, true equality and duplication, and compositional closure. These are now verified. One option for the next stage is a rule-annotated certificate with explicit framed formula blocks and earlier-line indices; each reference must be checked against the stored preceding trace, not an oracle-supplied equality bit. A correct verifier must check canonical parsing and rejection on all raw input, compare repeated subformulas in the three frozen Hilbert schemas, check both earlier premises for modus ponens, preserve and output exactly the encoded checked conclusion, and return a fixed encoded tautology on every malformed or invalid certificate. The variable-size scan/lookup and repeated subroutine invocation require a uniform bound in total input **bit** length, including copying, work-stack cleanup and output. The generic composition theorem supplies fixed sequential uses, not a theorem automatically compiling arbitrary input-dependent loops, functions over formula trees, or arbitrary Lean terms.

We do not currently have a single native `TM2ComputableInPolyTime id id P0` whose image is precisely all frozen tautology words. Thus the gate remains closed: **do not admit** the proposed OptimalProofSystem propositions. A semantic surjection plus a syntax validator is insufficient. There is no mathematical impossibility claim; the exact remaining engineering is a native variable-length proof-record/inference scanner and trace-index verification with polynomial cost. Once this is proved, the LXVI hierarchy theorems and the native composition/output-length infrastructure can be used without adding an unverified or vacuous conjecture. No result on NP versus coNP, optimality, or p-optimality is established.

## 5. Verification

The composition helper has 714 physical lines (20 named theorems); the primitive helper has 2,183 lines (125 named theorems). Total: **645 audited named theorems** (500 frozen + 145 new). The frozen Challenge remains 185 lines, QuantumPCP 116 lines; no new <=180-line conjecture specification has been shipped. The exact native theorem signatures and complete replay logs are in [verification.txt](verification.txt); the [firewall](firewall.md) records provenance and the limits of the claims. The package audit locks all nine frozen module SHA-256 hashes, forbids all requested proof-oracle tokens including `trustCompiler`, and checks the full named theorem register across both Turing and NextRiemannChallenge namespaces.
