# Round LXIX — native proof-system closure

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Outcome A — full native inhabitant and modular specification.** Base `121a2ebfc3bd10bdd2a2a9b115a3609a69de5e76`; Lean and Mathlib v4.37.1. The literal frozen all-raw transition `treeHilbertSerializedStep` is witnessed by native `Turing.TM2ComputableInPolyTime id id`; the complete frozen `treeHilbertCandidate` therefore has the same native witness. The Cook–Reckhow class is inhabited, with exactly the frozen canonical encoded tautology image. The 67-line companion specification admits the three open proof-system conjectures as propositions only. No assertion of their truth is made. All fifteen inherited modules, historical round files and third-party license remain untouched.

## Counterexample-first checks and architecture

The critical distinction is syntax validation versus sound inference. The previous typed template emitter accepted a malformed empty operand word and could emit a nonformula; the unguarded raw MP matcher could also output a malformed word. Neither is allowed to serve as the proof-system verifier. An arbitrary state can contain an invalid formula in a later stack entry even when its top entries and next opcode appear valid. Accordingly the entire state must be validated *before* dispatch. An absent or truncated opcode is distinct from the absorbing error status; a failed MP must produce the single false bit, not the encoded identity tautology as an ambiguous successful conclusion.

1. **Whole-state parser.** An actual eight-label, three-stack scanner consumes the status bit and every formula in the delimited stack. The pending unary node-slot counter and canonical binary digit state enforce the frozen grammar. Successful output is `true :: (encodeBitDigits (encodeFormulaList s) ++ encodeBitDigits unread)`; every malformed input gives `[false]` after complete cleanup. Exact proof ties the machine to `treeHilbertStateDecode`, not an alternative encoding. Clock 8N+11.
2. **Raw packet algebra.** Native word framing is the frozen suffix scanner followed by native reversal. A totalized interpretation of the frozen three-field template emitter uses a permissive frame parser only for its actual raw behavior; exact canonical-frame identities are proved separately. The totalization is not a validator and is never treated as one. A length-N input with m fixed template occurrences has clock (m+3)N+2m+7. Native header prefix/drop/opcode classification use one compound finite statement each.
3. **Subroutine compiler.** For any native raw machine f, `mapHead f` updates one canonical digit frame and preserves every remaining bit; `keepHead f` keeps the first frame and runs f on the suffix. Malformed first frames return the empty word. Fixed-index `mapNth` iterates keepHead over the fixed field index. `taggedApply` and `taggedIf` implement real branch-specific subroutine execution, transferring the actual raw word into a disjoint submachine and cleaning all scratch stacks. If P is the called clock and Q bounds its output length, the proved clocks are P+2X+2Q+5 (mapHead), P+2X+2Q+6 (keepHead/taggedApply). Q comes from the frozen native output-length theorem.
4. **Operand loop.** A guarded, single-formula prefix scan extracts precisely one canonical operand and keeps the unread suffix. The successful packet is rotated into unread, extracted formula, untouched earlier operands and stack. Two or three compositions parse exactly the required number of operands. The `parseOne_decode` lemma uses the frozen prefix decoder with any fuel dominating the unread length, accounting for why later operands may use the original fuel. Rejection is absorbing.
5. **Axiom and MP branches.** Three fixed templates consume reversed-order operands without reinterpreting them, then repacket the emitted canonical formula and put it at the front of the original stack. Exact ax1, ax2, ax3 branch theorems establish equality to the frozen typed stream step for arbitrary unread words, including malformed operands. A dedicated three-stack MP matcher reads the two top formulas, compares the antecedent bit-for-bit, and rejects underflow, a nonimplication, or a mismatch as `[false]`; success preserves the entire residual stack and unread bytes. Its packet clock is 2N+8.
6. **All-input dispatch.** Native opcode classification distinguishes idle, truncated and all four valid opcodes. The native composition of the parser, packet router and selected branch is `treeHilbertNativeStep`. `treeHilbertNativeStep_eq` proves pointwise equality to the exact frozen `treeHilbertSerializedStep` for *every* raw word. This includes malformed states nowhere reachable from normal initializers. Transporting the native computation across function equality proves `treeHilbertSerializedStep_native`. No typed-domain promise replaces the raw theorem.

The frozen bounded-loop compiler already proves the uniform workspace polynomial Q=8X+2 on **every** raw orbit. Combining the just-verified step with `treeHilbertCandidate_native_of_step` runs the actual unary-budget initializer, native bounded loop and native finalizer. The loop construction has clock X·(P.comp Q+4Q+5)+X+2 for its actual native step clock P. Every composition uses the frozen native composition theorem and its explicit polynomial clock. These are constructive polynomial witnesses in the pinned machine model; no optimal exponent or shortest proof bound is claimed here.

## The closed gate

```lean
theorem treeHilbertSerializedStep_native :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun w : List Bool => w) id treeHilbertSerializedStep)

theorem treeHilbertCandidate_native :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun w : List Bool => w) id treeHilbertCandidate)

theorem treeHilbert_isProofSystem : IsProofSystem treeHilbertCandidate

theorem proofSystem_exists : ∃ P, IsProofSystem P
```

The exact image equality is `Set.range treeHilbertCandidate = {u | ∃ p : Formula, p.Tautology ∧ u = encodeFormula p}`. It is not merely completeness on a restricted family of formulas, and soundness covers all raw words. The already frozen tree-Hilbert completeness proof follows from the closed Hilbert deduction and truth-table completeness, not a completeness oracle. Expanded tree certificates may be exponentially larger than shared DAG proofs; polynomial-time Cook–Reckhow verification measures the actual input certificate length, so this is sufficient for inhabitation, not a claim about efficient proof discovery.

## Open-specification and sanity results

The 67-line companion uses source-first `Simulates Q P`: P simulates Q. A native polynomial raw proof translator implies the length simulation by actual native polynomial output-length bounds. Both simulation relations are reflexive and transitive, the latter by frozen native composition. Polynomially bounded proof systems simulate any native proof system by composition of proof-length and output-length polynomials. Hence
`noOptimalProofSystem_implies_noPOptimalProofSystem` and
`noOptimalProofSystem_implies_noPolyBoundedProofSystem` hold without extra hypotheses. Native constant tautology (sound, incomplete), bottom (unsound), and the frozen infinite-image chain (sound, incomplete) are explicit rejected candidates. The closed native proof-system inhabitant prevents empty-class vacuity.

| New module | Named theorems |
|---|---:|
| NativeTM2Headers | 9 |
| NativeTM2Packet | 9 |
| NativeTM2Register | 50 |
| NativeTM2StateParser | 36 |
| NativeTM2MPBranch | 38 |
| NativeTM2Dispatch | 60 |
| OptimalProofSystem | 0 (definitions, 67 physical lines) |
| OptimalProofSystemSanity | 43 |
| **Total new** | **245** |
| **Cumulative** | **1,124** |

See [the complete verification log](verification.txt) and [the priority and scope firewall](firewall.md). The fifteen SHA-256 freeze checks, exact 185-/116-line cores, new 180-line cap, all named theorem audits, and complete manifest are enforced by the package audit. The branch is offered for independent arm64 replay; no self-merge or release tag is performed.

Fresh x86_64 package replay: 6,933 build jobs, 0 warnings, 0 errors; 1,124/1,124 named theorem dependency audits strictly within `{propext, Classical.choice, Quot.sound}`; 31/31 SHA-256 entries; 1,128 inherited historical conjecture blobs verified unchanged.
