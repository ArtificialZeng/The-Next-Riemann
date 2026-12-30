# Round LXVIII — Postfix Hilbert certificates and the exact native inference-dispatch frontier

**Outcome B: verified partial milestone, with the remaining gate reduced to a single explicit raw-word transition.** The complete executable Tree-Hilbert candidate is kernel-proved sound on every raw bitstring and surjective onto every frozen tautology. Native input initialization, bounded repeated native subroutine invocation, and exact final output extraction are now proved. Actual finite-stack machines implement the three frozen Hilbert schema emitters, modus ponens prefix matching, formula-prefix extraction with unread suffix, and raw formula syntax guarding. We prove the exact conditional theorem `treeHilbertCandidate_native_of_step`: a genuine polynomial-time native witness for the single function `treeHilbertSerializedStep` would give the full raw-word Cook–Reckhow inhabitant, with all other pipeline stages and the uniform polynomial workspace bound discharged. That native dispatcher is not yet implemented; **no `OptimalProofSystem.lean` or new universal proof-system target is admitted**. The eleven frozen Lean modules, the third-party license and every historical conjecture file remain byte-identical. This is not a mathematical impossibility claim, or a solution to NP vs coNP or optimal proof systems.

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

Baseline main: `9b461fc1ee5be6b64c0fefd095daa745d4567706`. Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`; Mathlib v4.37.1 commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

## 1. Counterexample-first and semantic contract

A syntax recognizer is not a proof verifier (LXVI–LXVII). An emitter over a typed, canonically framed input tuple is not automatically sound over all raw words. `emitAx1_empty_invalid_witness` gives a particularly sharp actual native countermodel: applying the unguarded schema-1 emitter to the raw empty input halts within 15 steps, emitting `[true,false,true,false]`, which is not any frozen formula encoding. Similarly `rawMP_malformed_boundary` certifies that the unguarded raw MP matcher on `[false,true,false]` emits the empty word, not a canonical formula. These are native/semantic boundary tests, not counterexamples to the typed emitter or typed MP correctness theorems. They prohibit treating either witness as already the complete raw proof system.

The proposed tree grammar follows the user's postfix architecture exactly. Opcodes are 00, 01, 10 and 11; ax1 consumes two formula words, ax2 three, ax3 two and MP none. The exact frozen formula prefix grammar is used. The stack is newest-first: MP first sees antecedent A, then A'→B, checks structural equality A=A', then pushes B. A well-formed completed proof has a single stack formula and no unread input; every failure returns the fixed encoded tautology `bot.imp bot`. There is no trace-index oracle, extra axiom, truth-table promise, or DAG-sharing requirement.

There is a second critical complexity trap: polynomial-time **one-step** computation does not imply polynomial-time unary iteration without a uniform workspace bound. The frozen native duplication machine takes 3N+3 steps. New `iterate_duplicate_length` proves that k iterations of duplication give exactly 2^k |w| bits. `unary_duplicate_exponential` specializes to a unary-fuel input of length n+2 with one initial data bit; `unary_duplicate_not_native_polytime` proves no native polynomial-time machine can compute its total raw iteration function, by the frozen output-length power majorant and the standard exponential-versus-polynomial limit. This is why the loop theorem below explicitly requires a polynomial orbit bound, rather than counting one opaque subroutine call as a constant-cost step.

## 2. Complete logical Tree-Hilbert verifier on raw words

[TreeHilbertSemantics.lean](../../../lean4_challenge/NextRiemannChallenge/TreeHilbertSemantics.lean) defines the actual executable opcode syntax, `treeHilbertDecodeOp`, `treeHilbertDecode`, stack transitions `treeHilbertStep`, and `treeHilbertCandidate`. Roundtrip and successful-parse soundness are exact on canonical frozen encodings. The candidate only returns a non-fallback formula after a successful complete decode and a singleton terminal stack. The closed Hilbert invariant is proved inductively using the exact frozen three rules and MP. Completeness is a structural induction on `Hilbert [] p`: each axiom node emits its opcode and operands, each MP combines two tree subproofs in stack order. Frozen `hilbert_complete` supplies the derivation for every tautology; the certificate length may be large, as Cook–Reckhow does not demand polynomially short proofs.

The literal checked theorems are:

```
treeHilbertCandidate_sound (w : List Bool) :
  ∃ p : Formula, p.Tautology ∧ treeHilbertCandidate w = encodeFormula p

treeHilbertCandidate_complete (p : Formula) (h : p.Tautology) :
  ∃ w : List Bool, treeHilbertCandidate w = encodeFormula p
```

Empty, underflow, malformed, truncated and trailing one-bit junk are explicitly checked. A valid proof followed by a complete extra instruction is not indiscriminately required to fail: the semantics is the specified complete postfix grammar and final singleton check, not a claim that no longer valid certificate could exist.

A second streaming implementation avoids materializing the instruction list. The serialized state is `[false]` for error, or `true :: (encodeFormulaList stack ++ unread)` for a live state. The first field uses the exact frozen framed formula-list encoding. `treeHilbertSerializedStep : List Bool → List Bool` decodes this state, executes one complete opcode (or remains finished), updates the stack, and re-encodes it; malformed encodings move to the absorbing error. `treeHilbertSerializedRun_iterate` identifies the actual recurrence with Function.iterate, and `treeHilbertSerializedCandidate_eq` proves identity with the original all-raw candidate. Thus the streaming candidate has the same literal soundness and completeness, without assuming well-formed input states.

Resource accounting is quantitative. Let S be the sum of actual formula-code bit lengths stored on the stack. An opcode increases S by at most four times its actual input bit length; an MP success strictly reduces total formula bits. Each formula has positive code length, so the extra delimiter per stack entry contributes at most another S. `treeHilbertSerializedRun_all_workspace` bounds **every** iterate, including arbitrary malformed initial state words and not just initialized certificates, by 8|initial word|+2. In particular the exact polynomial hypothesis in the native loop compiler holds with Q = 8X+2 (`treeHilbertSerializedOrbit_polynomial`). This proves the workspace part of the user's quadratic-runtime intuition. It does **not** certify a polynomial native clock for the step map itself.

## 3. Actual finite-stack native inference and framing primitives

[NativeTM2Inference.lean](../../../lean4_challenge/NextRiemannChallenge/NativeTM2Inference.lean) contains all the genuine native subroutines in this round.

### 3.1 Prefix extraction, not just validation

`rawFormulaSplit` returns the exact first canonical formula word q and the entire unread suffix t. Its iff is

```
rawFormulaSplit w = some (q,t) ↔ w=q++t ∧ ∃ p : Formula, q=encodeFormula p.
```

`rawFormulaSplit_decode` proves agreement with the actual frozen `decodeFormulaPrefix w.length` parser. Thus trailing data is not consumed as part of a formula or silently discarded. Failure returns none, not a guessed prefix. The native machine `splitTM` uses three Bool stacks and seven labels. A unary pending-slot stack implements the frozen canonical prefix grammar, including actual framed variable digits; the output accumulator records consumed bits in reversed framed order. On success it records the delimiter and then the entire suffix; on failure it drains every stack, including accumulated output, and returns `[false]`. `splitLoop_nonempty` proves the native iterations including cleanup, with work already accumulated charged. `splitNativeRev` has clock 6N+9. Composing with actual native reversal produces `splitRawPacket_native`, a native polynomial witness for the total packet function:

    valid prefix: [true] ++ encodeBitDigits q ++ encodeBitDigits t;
    invalid prefix: [false].

The exact success/failure iff, concrete truncated implication and noncanonical variable rejection, and arbitrary-suffix preservation are certified. This is an actual raw-to-raw machine with fixed identity encodings.

### 3.2 Finite template emission

The actual `emitTemplate_native` realizes a fixed finite template of literal bits and occurrences of three framed input words. It reads an operand once and copies each bit to a genuine finite set of occurrence stacks, then drains them in reverse template order so the final output has the correct order. For m template atoms the native bound is (m+1)N+2m+4. This covers every operand tuple (each word explicitly framed); stack cleanup and exact output are proved. Instantiating the template at each frozen Hilbert schema gives literal encoded ax1, ax2 and ax3 results. The ax1 and ax3 interfaces still have three framed operands with a third unused field; that field is not a hidden proof or decision oracle. `emitFormulaFrame` is an injective tuple encoding of three frozen formulas. The certified clocks are 8N+18, 20N+42 and 19N+40 respectively, and the results are frozen Hilbert theorems and genuine tautologies. This is a **typed canonical input** contract: the empty raw counterexample in §1 is intentionally included.

### 3.3 MP, validation and final packet extraction

`rawMP_native` has a total actual raw-word matcher with N+4 native steps; `mpPair_native` specializes it to the injectively framed pair of actual Formula operands. It loads the reversed framed antecedent, compares the beginning of the implication operand bit-for-bit, and extracts the exact remaining consequent. For a canonical matching pair `(A,A.imp B)` the output is exactly `encodeFormula B`; for unequal antecedents or a nonimplication it returns the identity fallback. If both operands are tautologies then the resulting formula is a tautology. The malformed raw countermodel above means the raw matcher is **not** by itself a proof system; canonical formula operands and the closed-Hilbert stack invariant are genuine prerequisites for this inference rule.

`rawFormulaGuard_native` is a separate all-raw syntax guard, 7N+10 native steps on four physical Bool stacks, including preservation/restoration and lifting the frozen recognizer. It preserves each valid canonical formula word; invalid words become the fixed tautology encoding. Its guarantee is syntax, not truth. `stripFinalHeader_native` peels the two true status/list tags, otherwise drains the input, with N+2 steps. `finishPacket_native` has N+3 steps and accepts exactly the packet suffix corresponding to the singleton-list terminator, `[true,false,false]` in the second frame; it returns the first field on success and the identity fallback otherwise. The first field could be arbitrary in an arbitrary packet; composing with the certified prefix splitter is what makes the final formula canonical. All these statements refer to actual native FinTM2 output witnesses and clean halting configurations.

## 4. Generic native bounded iteration (new reusable compiler)

[NativeTM2BoundedLoop.lean](../../../lean4_challenge/NextRiemannChallenge/NativeTM2BoundedLoop.lean) proves a generic closure theorem stronger than fixed sequential composition. Input is raw unary fuel (leading true bits until a false delimiter) followed by a persistent working word; a missing delimiter means the remaining word is empty. Let f be any function with an actual native `TM2ComputableInPolyTime id id f` witness of clock P. Suppose Q is a natural-coefficient polynomial satisfying, for every raw initial word w and all k≤n,

    |f^[k] w| ≤ Q(n+|w|).

Then `NativeLoop.boundedIterate_native_clock` constructs an actual native computation for `NativeLoop.iterateRaw f` with exact announced clock polynomial

    X * (P.comp Q + 4*Q + 5) + X + 2.

The compiled machine contains the subroutine's own disjoint stack bank, with separate persistent-word, fuel and temporary stacks; the original machine's state and one optional Boolean transfer register are finite. All source/input and target/output alphabet conversions use the given native equivalences. The initial unary prefix scan charges one step per fuel bit and a final delimiter/exhaustion step. The four physical word moves each have a certified exact run and two-pass reversal preserves order. The called program is structurally lifted; its halt is redirected to the return loop, and its prescribed initial/halting configurations require clean work stacks and restored state. One call costs at most P(B)+4B+5 at workspace B; repeated-call induction consumes one fuel symbol per call, never an uncharged binary-encoded count. The final emitted word is the only nonempty stack at the clean halt. The theorem is uniform over every raw unary-prefix input, including empty and unterminated inputs. None of this machinery executes an arbitrary Lean `f` without a supplied actual native witness.

`NativeLoop.linear_workspace_native_clock` also derives an explicit Q from a fixed additive one-call growth bound. A native reversal loop is instantiated as a nontrivial actual computation with length-preserving Q=X; two calls return the original word. The rigorous exponential duplication obstruction in §1 demonstrates why the orbit hypothesis cannot be dropped. This proof is separate from the inherited attributed generic two-machine composition and adds no new external dependency.

## 5. Native initialization and exact finalization; one remaining native step

[NativeTM2TreePipeline.lean](../../../lean4_challenge/NextRiemannChallenge/NativeTM2TreePipeline.lean) integrates the stages. The initializer `treeHilbertInitWord_native` is actual 3N+3 native computation: duplicate the input bit count in unary while reversing the raw word, restore the word's order, prepend the fixed empty-stack status and terminator, and prepend the fuel. Its literal output is `replicate |w| true ++ [false,true,false] ++ w`. No proof validity bit is smuggled into the input.

The input to the finalizer is the raw serialized state. `treeHilbertFinalState_iff` proves that it decodes to exactly `[p]` and empty unread suffix iff it equals `true::true::(encodeFormula p ++ [false])`. `treeHilbertFinalState_split_iff` then links that state exactly to prefix extraction of `encodeFormula p` with suffix `[false]` after header stripping. The native composition of the header-strip machine, total prefix packet extractor, and total packet finisher gives `treeHilbertFinishWord_native` on all raw words, with exact agreement to `treeHilbertStreamFinish (treeHilbertStateDecode w)` and fallback on failed state. This is not merely an informal plan for composition.

The loop proof and Q=8X+2 orbit bound are already discharged. `treeHilbert_pipeline_eq` proves exact identity to the semantic candidate, and the central conditional theorem is now:

```
theorem treeHilbertCandidate_native_of_step
    (hs : Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertSerializedStep) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertCandidate)
```

`treeHilbertLoop_native_clock_of_step` supplies the exact loop polynomial for a native step clock. The initializer and finisher are not additional hypotheses of this implication. The still-unsolved obligation is **one actual native all-raw serialized inference dispatcher**: validate the encoded stack state and opcode/operand prefixes, arrange the correct framed operand tuples, invoke the existing emission/comparison semantics, preserve the rest of the live formula stack and unread certificate suffix, and canonicalize every failure to `[false]`. Each of these manipulations must be a real finite-machine transformation with a uniform polynomial clock and clean work stacks. Typed emitter or MP witnesses do not by themselves compose on an arbitrary raw state. The logical step and orbit theorem are complete, but the step's native computation witness has not been proved. This is precisely why we do not publish the proposed open propositions or assert a full inhabitant on the strength of a conditional theorem.

## 6. Verification and boundaries

All four new modules are in the package audit, together with exact locks on every previously accepted module and the third-party license. `TreeHilbertSemantics.lean` has 878 physical lines (47 named theorems); `NativeTM2Inference.lean` 2,292 (131); `NativeTM2BoundedLoop.lean` 617 (36); `NativeTM2TreePipeline.lean` 377 (20). Total **879 named theorem audits (234 new)**. The proof-system propositions remain withheld, the specification core is unchanged at 185 lines, the Quantum PCP companion unchanged at 116 lines. See [verification.txt](verification.txt) for the clean build, kernel whitelist, SHA-256 manifest, and exact pipeline signatures, and [firewall.md](firewall.md) for provenance and the unresolved boundary. We seek no priority claim over classical Hilbert completeness, Cook–Reckhow or Krajíček–Pudlák.
