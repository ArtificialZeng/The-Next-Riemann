# Round LXV — Complete frozen EF calculus and exact Boolean DAG extension semantics

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

**Outcome A: full soundness/completeness, non-vacuity, and wire-reusing Tseitin compilation proved for the actual frozen types.** Baseline a65df0f008444e8e48031309c0d33f1cfe903d05; all seven accepted Lean modules remain byte-identical. The new [ExtendedFregeCompleteness.lean](../../../lean4_challenge/NextRiemannChallenge/ExtendedFregeCompleteness.lean) proves the exact user-facing theorem

    theorem efrege_sound_and_complete (p : Formula) :
        p.Tautology ↔ (∃ Γ : List Formula, EFProof p Γ)

and certifies a linear-symbol-size definitional extension sequence for every frozen BoolCircuit. These are semantic and proof-theoretic completeness results, not an Extended Frege lower bound. The [priority firewall](firewall.md) records an overlapping unverified NP≠coNP claim; it is not a declaration that the classical problems are claim-free.

## 1. Adverse cases and exact object being verified

The frozen formula language has only variables, bottom, and implication. Negation means implication into bottom. Truth is defined on arbitrary propositional valuations ℕ→Prop, not an externally supplied truth oracle. The frozen axioms are precisely
- A1: p→(q→p)
- A2: (p→(q→r))→((p→q)→(p→r))
- A3: (¬p→¬q)→(q→p)
- MP from prior lines.

A proof trace is a reverse-chronological list, so MP references already emitted lines. Each extension line introduces exactly the next unused variable, and its definition is bounded by the earlier variable budget. The final EFProof conclusion is a member of the actual trace and is bounded by the original variable budget.

Three traps had to be excluded:
1. If a tautology had no proof, the lower-bound conjecture could quantify over an empty proof fiber. Soundness alone, even the previously checked model-extension theorem, does not exclude that defect.
2. An extension equivalence is not a tautology under arbitrary valuations of its fresh variable. Compilation is a proof-context construction with existential model extension, not a claim that all extension lines are valid independently of their definitions.
3. Two satisfying valuations can differ on unused variables at or above the next unused index. Full uniqueness on ℕ without a normalization is false; uniqueness of the original and fresh active variables is the meaningful statement. The module proves an exact counterexample to global uniqueness for every bounded trace, and gives a unique full canonical assignment when inactive variables are fixed false.

None of these traps requires editing the frozen specification.

## 2. Hilbert deduction and extension-free traces

The auxiliary inductive Hilbert Γ p is a syntactic derivability judgement with assumptions from the finite list Γ and exactly the frozen A1, A2, A3 and MP rules. It adds no truth, oracle, or arbitrary-tautology constructor. It is used as an intermediate proof representation only.

The proof of the deduction theorem is induction on a derivation from a::Γ. In the assumption case, either the assumption is a (use the checked five-line identity derivation) or it is already in Γ (prefix it by A1). Axioms are prefixed by A1; MP uses A2 on the two induction hypotheses. The converse follows by weakening and one MP. The checked theorem hilbert_deduction_iff is the full equivalence between derivability from a::Γ and derivability of a→b from Γ. Because the frozen EF type has no arbitrary assumption constructor, the ordinary assumption deduction theorem is proved here and explicitly compiled back to frozen EFProof, rather than silently treating assumptions as valid EF lines.

Explosion and double-negation elimination are derived within these exact schemata. The latter does not rely on a semantic completeness theorem: under p.neg followed by its negation obtain bottom, discharge both assumptions, and use A3 to derive ¬¬p→p. This prevents circular use of excluded middle or a new classical inference rule.

PlainFrege is the ordinary trace relation using nil and the frozen FregeRule, with no extension constructor. Hilbert derivations from the empty context are converted into actual reverse-chronological plain traces by concatenating traces and weakening MP references. Conversely every plain trace line has a closed Hilbert derivation. A finite maximum of all variable bounds supplies a single budget n for the whole trace. Replaying each line as ExtendedFrege.frege at index n gives an actual ExtendedFrege n n Γ, with no .extend calls and no changed symbols.

The direct contextual theorem hilbert_deduction_replay_context is stronger than closed embedding alone: given an existing frozen derivation ExtendedFrege n k Θ containing Γ and a Hilbert proof from a::Γ of b with bounded conclusion a→b, it appends ordinary rule lines to obtain an actual ExtendedFrege n k Ω containing a→b and every old Θ line. The current and original variable budgets remain exactly k and n. If internal Hilbert formulas mention higher indices, the proved syntactic substitution clipVars replaces those variables by bottom and fixes all bounded premises/conclusions; each frozen axiom and MP is preserved under this substitution. Thus intermediate variables do not secretly force new extensions. This is a direct checked deduction bridge into an arbitrary existing EF context, including contexts with previous extension variables.

## 3. Constructive finite truth-table completeness and non-vacuity

For a valuation v and variable budget n, the signed context lists exactly one literal for each variable i<n, positive if v(i) and negative otherwise. Prefix invariance is proved: agreement on i<n implies equality of the signed contexts. Each literal evaluates to true under the valuation.

Structural induction proves the signed formula lemma:
- If p is true under v and bounded by n, derive p from the signed context.
- If p is false under v, derive p.neg from that context.

For variables use literal membership. For bottom use identity. For p→q, a true consequent gives truth by A1; a false antecedent gives it by deduction and explosion. If the implication is false, use the true antecedent and false consequent, assume the implication, obtain bottom by MP, and discharge it. These are actual Hilbert derivations, not truth-table values used as proof leaves.

Classical cases is independently derived: if Γ proves p→r and ¬p→r, assume ¬r, derive ¬p from the first implication, then r from the second, hence bottom, and derive r by double-negation elimination. For a tautology in a bounded budget, both assignments to the greatest variable produce signed derivations. The older prefix is unchanged. Discharge each highest-variable literal by deduction and apply the cases lemma; induction eliminates every variable. Formula.exists_bounded supplies a finite bound for every formula, including constants and arbitrary variable indices.

This proves hilbert_complete, plainFrege_complete and the literal

    theorem efrege_complete (p : Formula) (h : p.Tautology) :
        ∃ Γ : List Formula, EFProof p Γ

with the previously frozen efrege_sound proving the reverse implication. The new finite-premise strong-completeness theorem also verifies Hilbert Γ p iff every propositional valuation satisfying Γ satisfies p, using a right-associated implication chain and the closed completeness result.

The lower-bound conjecture is consequently proved **equivalent** to the witness formulation that explicitly includes proof existence. Under the conjecture's hypothesis, each hard tautology has a finite actual EF proof and every such proof satisfies the same strict size lower bound. Also every extension-free trace is an EF trace of identical size, hence ExtendedFregeLowerBound implies the ordinary PlainFregeLowerBound, with actual plain proof existence as well. No shortest-proof estimate, no EF-vs-Frege simulation lower bound, and no superpolynomial lower bound independent of the conjecture is asserted.

## 4. Exact BoolCircuit-to-ExtendedFrege compilation

The frozen BoolCircuit is a dependent register DAG: a snoc gate may read original inputs or the finite indices of earlier wire outputs. The translated gate body is a constant-size primitive implication/bottom formula. Input i becomes var i, earlier wire i becomes var(n+i), false is bottom, true is ¬bottom, negation is p.neg, conjunction is ¬(p→¬q), and disjunction is ¬p→q. A generic gate-evaluation theorem proves exact semantics for any translated input and wire formulas with the corresponding Boolean interpretation.

For a size-s circuit c, the actual reverse-chronological list c.tseitin recursively adds the extension line var(n+k).equiv(body of gate k). The body is proved bounded by n+k, so this is a legal frozen ExtendedFrege.extend step, not a new definitional rule. The kernel proves

    ExtendedFrege n (n+s) c.tseitin
    c.tseitin.length = s
    (c.tseitin.map Formula.size).sum ≤ 23*s

The maximum gate body size is 7 in the frozen primitive language. The exact equivalence size is 7+2*size(p)+2*size(q); with one fresh variable of size 1, at most 23 symbols are charged per wire. This is linear in the frozen occurrence-count measure; conventional binary encodings of variable indices give O(s log(n+s+1)) bits, still polynomial.

For every x:Fin n→Bool, existence is obtained by actual frozen model_extension; every satisfying valuation agreeing with x on original variables has

    w (n+i.val) ↔ c.eval x i = true

for every wire i:Fin s. The proof uses the newest defining equivalence, the induction hypotheses on all older wires and the generic gate-evaluation theorem. Any two satisfying models therefore agree on all i<n+s. The explicit computational model assigns each input its supplied bit, each wire its actual circuit value and all other indices false; its satisfaction and unique normalized-model property are proved. Nothing depends on a hidden assignment oracle for the fresh variables.

## 5. Actual linear-versus-exponential tree-expansion witness

The recursive treeFormula unrolls the actual frozen DAG by substituting every earlier wire's formula into each reference, deliberately duplicating shared subtrees. It is proved semantically equal to the circuit for every input valuation and bounded by the original input budget, so it uses no extension variables.

Let the circuit have one input wire, followed by k conjunction gates each reading the preceding wire twice. The exact checked symbol-size recurrences are:
- Unrolled output formula size T₀=1, T_(k+1)=2T_k+5, hence T_k+5=6·2^k.
- Actual legal extension context size S_k=11+23k (input equivalence costs 11, each following conjunction equivalence costs 23).

Thus the exact same circuit's definitional extension list has linear size while the naive expanded tree has size at least 2^k. The combined theorem repeatedConjCircuit_tseitin_compression proves both size statements and actual ExtendedFrege derivability of the context. This witnesses exponential sharing compression, **not** an exponential lower bound on the shortest Boolean formula computing that function: the example's output function is just the input bit, also proved. Nor is the extension list by itself an EF proof of a tautological output. These distinctions avoid confusing circuit definitions, formula-size compression, and proof-length lower bounds.

## 6. Priority and open boundary

Classical Kalmár completeness, Hilbert deduction and Tseitin encodings have published mathematical and Lean antecedents. See firewall.md. The targeted gln and OpenAI source scan finds no direct resolution of the exact frozen EF lower bound. The Formal Conjectures scan is limited rather than a repo-wide absence certificate. The October 2026 Lin NP≠coNP claim overlaps this research area and, if valid, would establish EF non-polynomial boundedness by the classical Cook–Reckhow implication. Earlier revision v13 has a documented mathematical critique; no acceptance of the current revision is inferred. The no-optimal-proof-system conjecture has a distinct quantifier structure and does not follow merely from EF lower bounds or NP≠coNP.

The present module closes the specified calculus and wire-semantics defects; it does not prove ExtendedFregeLowerBound, NP≠coNP or no-optimal-system. It also does not certify a polynomial-time proof checker for an explicit binary encoding or formally prove classical complexity-theoretic equivalences. Frozen Formula.size is a stated symbol-count convention, not a measured bit-cost theorem. The new proof-strength and compilation statements are exact kernel proofs of the frozen objects.

## 7. Verification

See [verification.txt](verification.txt) for the full pinned build and axiom-audit output.

- New proof module: 874 physical lines and 67 named theorem declarations.
- Full fresh x86_64 Linux build on Lean 4.37.1 and Mathlib v4.37.1: 6,903 jobs, zero warnings/errors.
- All 386 theorem audits pass (52 core + 89 QuantumPCP + 50 PolyUFZTF + 56 Schinzel + 72 QLPE + 67 EF); every axiom set is a subset of {propext, Classical.choice, Quot.sound}.
- All 15 SHA256 manifest entries pass; seven prior Lean proof/specification files are byte-identical.
