# Round LXXII — Campaign XXI phase 1: rational-DAG certificate crucible

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: NO-GO / REFUTED (explicit exact rational-tableau certificate principle).** The actual finite-dimensional rational straight-line semantics and native proof-system interfaces yield a rigorous counterexample. Neither free-skew-field RIT, its NP/coNP status, succinct modular or symbolic certificates, nor any of the frozen conjectures is thereby refuted or resolved. No SSS+ nomination; no existing seat changes.

Parent: `24398aad2918f52d82212363e9d6ace172d6dc46`. The 25 inherited Lean modules, their historical research files, the Apache license, and the root README are frozen. The new [CampaignXXIPhaseOne.lean](../../../lean4_challenge/NextRiemannChallenge/CampaignXXIPhaseOne.lean) is a research crucible, not a new frozen challenge proposition.

## 1. Counterexample-first semantics

The typed DAG `NCDAG n s` (alias `NCRatDAG`) has n input matrices and s gates. Every arithmetic operand is a genuine earlier register `Fin k`; constants are rational multiples of the identity. Addition, subtraction, multiplication and inverse are actual Mathlib matrix operations. Every inversion checks `IsUnit` before using the inverse; a failed gate makes the entire sequential evaluation undefined (including an unused failed gate). This is the domain of the given program, not automatically the maximal domain of the represented rational function.

- `commutator_scalar`: XY−YX is zero for all 1×1 rational matrices. `commutator_matrix2_nonzero`: E12 E21−E21 E12=diag(1,−1).
- `hall_identity_matrix2`: for ALL rational 2×2 matrices, [[X,Y]²,Z]=0, by entrywise polynomial identities. `hall_matrix3_entry` gives an exact 3×3 counterexample with (0,2)-entry 1. `hallDAG_eval` verifies the literal ten-gate computation.
- `inverseCommutator_scalar_undefined` vs `inverseCommutator_matrix2_defined`: the commutator-inverse program has empty scalar domain but is defined on the specified 2×2 tuple. `ncGate_inverse_certificate` verifies both left and right inverse equalities.
- `invZeroDAG_vacuous_but_not_identity`: the naive universal zero predicate on defined outputs accepts the never-defined inverse of zero. `NCDAG.ZeroIdentity` therefore includes a nonempty positive-dimensional domain. `inverseProduct_not_same_partial_map`: XX⁻¹ and I agree wherever the first is defined, but not as partial maps. These are separate predicates, not an assertion of a complete formal model of the free skew field.
- `repeatedSquareDAG_input_tree_size`: actual shared-wire squaring has k+1 gates but its literal tree unfolding has 2^(k+1)−1 nodes. `repeatedSquareDAG_output` gives the matrix power 2^k. This is an unfolding-size witness, not a lower bound on every equivalent formula. Hrubeš–Wigderson's much stronger rational circuit/formula results remain prior art.

## 2. One precise candidate: PolynomialExplicitTableau

For each rational DAG c, let `ncDAGCode c` be its binary tape with self-delimiting n,s headers, six three-bit gate tags, binary operand indices and signed reduced rational constants. The certificate `ncWitnessTape env r` lists positive matrix dimension, every input matrix, and every wire matrix in row-major order. Rational entries use one sign bit, the frozen self-delimiting binary magnitude of the reduced numerator, and the positive reduced denominator. The signed rational and individual gate codes satisfy prefix-injectivity with arbitrary suffix; the typed DAG code is injective at fixed n,s (the header itself distinguishes n,s). No full generic native parser is claimed. No symbolic arithmetic-expression compression is allowed **in this explicit-certificate experiment**; that is the exact distinction being tested.

The selected law, `PolynomialExplicitTableau`, states:

> There exist A,D : ℕ such that for every n,s and c : NCDAG n (s+1), if c has a positive-dimensional exact nonzero defined evaluation, then there exist d>0, a rational matrix environment env and a complete register file r with c.registers env = some r, final register nonzero, and the length of ncWitnessTape env r at most A·(length(ncDAGCode c)+1)^D.

Thus the witness dimension is unrestricted. The law is one uniform bound on an exact evaluation certificate, not a pair of independent conjectures. Its intended use was an explicit bit-level certificate path from rational DAG nonidentity to polynomial-time native verification. We do not assume that native checking or a free-field/Boolean reduction has already been implemented. Counterexample screening precedes those engineering obligations.

**Exact falsifier.** `doubleSquareDAG k` contains a literal constant-one wire, addition of that wire to itself, then k self-products. In every dimension d≥1 (there are no input variables):

    last = 2^(2^k) I
    gate count = k+2
    length(ncDAGCode c) ≤ 26(k+1)^2
    length(ncWitnessTape env r) ≥ length(ncRegisterTape r) ≥ 2(2^k+1)+1

The last inequality comes from the exact frozen binary numerator length of *one* diagonal entry, not a unary encoding, output rank or a matrix-dimension blowup. Each circuit has a defined nonzero value; choosing a different positive dimension cannot shrink that diagonal. The theorem `polynomialExplicitTableau_refuted : ¬ PolynomialExplicitTableau` closes the candidate for every pair A,D via exponential domination. `doubleSquareDAG_short_nonidentity` supplies a 16-bit explicit register tape at k=0: the failure is asymptotic, not an uninhabited verifier or a malformed instance.

The genuine inverse gate supplies an independent height stress within the same experiment: `inverseDoubleSquareDAG_eval` gives 2^(−2^k) I using k+3 gates, every final entry of absolute value at most one, yet the exact positive reduced denominator of each diagonal entry is 2^(2^k). `inverseDoubleSquareDAG_tableau_length` gives the identical binary-length lower bound from the denominator alone. Thus a bound on the norm of the final output does not fix height.

Native consequence: for every fixed d>0, even a raw-bit machine that is required to materialize the actual register tape only on this polynomial-length family (the dimension is in the input header) cannot inhabit `TM2ComputableInPolyTime id id f`. `no_native_exact_register_materializer` uses the frozen TM2 output-length theorem, without any unit-cost arithmetic or hypothetical proof system. It makes no lower bound on merely *deciding* RIT. A proof or expression of a huge exact value can be short while its explicit numeral is long.

## 3. Genuine bridges and anti-wrapper boundaries

### Arithmetic subfamily

`intSLPEmbed_registers`, `intSLPEmbed_eval`: every frozen integer SLP gate is translated once into the rational DAG, preserving all register values as scalar matrices, with exactly the original arithmetic gates plus the initial one wire. `intSLPEmbed_zero_iff` is an actual zero equivalence at every d>0; dimension zero is degenerate. The restricted modular semantics `closedIntModGate` evaluates exactly the constant-one,+,−,× subcarrier in matrices over `ZMod p` and rejects general rational constants, inputs and inversion. `qlpe_intSLPEmbed_modular_zero_test` transfers QLPE's actual quasipolynomial prime scale to an exact matrix zero-test witness; `qlpe_intSLPEmbed_half_modular_nonzero` transfers the dyadic half bound. This is a conditional projection onto the already-frozen M3, not a theorem about inversion or general matrix RIT. Modulo a prime, a rational denominator can become noninvertible; the restricted evaluator is not silently used on such expressions. The separate full `NCGate.primeEval` rejects both a zero reduced coefficient denominator and any singular inverse. For every prime p, `invertPrimeDAG p` is defined over Q in every dimension but undefined over ZMod p in every positive dimension. This formalizes a domain-loss trap, not a general reduction theorem from rational nonidentity to modular witnesses.

### Boolean side

`algebraicBoolRegisters_on_bits` proves exact induction over every frozen wire-reusing BoolCircuit with 0/I inputs and actual ring operations for NOT, AND, OR. The all-bit matrix lower-bound rendering `CentralBitCliqueLowerBound dim` is **equivalent** to the frozen `CliqueLowerBound` for every dim>0 by `centralBitCliqueLowerBound_iff`. This equivalence is a boundary theorem, not a second nomination.

Dropping the bit restriction is unsound. `arithmeticImp_self_iff` proves that the natural arithmetic image of p→p equals 1 precisely when p²=p; it already fails at scalar 2. More strongly, two idempotent rational 2×2 inputs A=diag(1,0) and B=(1/2)·all-ones have non-idempotent product. The actual seven-gate `productReflexivityDAG` maps (p∧q)→(p∧q) to 1−AB+(AB)², equal to I for commuting idempotents but not for these individually idempotent inputs. `productReflexivityDAG_bad_idempotents` rejects the attempted transfer to arbitrary noncommuting matrix assignments, despite the original propositional tautology. Thus a generic Boolean-to-matrix wrapper needs substantive guard semantics, not just the words “matrix proof.”

### Native proof-system side

`paddedProofMap t P` strips exactly the fixed-length sidecar t and then invokes P on the remaining word. On ALL raw inputs this is a total map. Adding a constant independent identity tag cannot supply a joint invariant: native prepend/drop translation machines give mutual p-simulation, identical image, and preservation of `IsProofSystem` (equivalence in both directions). `independent_sidecar_optimality_collapse` and `independent_sidecar_pOptimality_collapse` identify precisely the corresponding universal padded-system statements with the already-frozen Krajíček–Pudlák propositions. These theorems concern ignored fixed-length sidecars, not arbitrary proof-dependent arithmetic certificates. No new proof-system lower bound is inferred.

## 4. Scientific boundary

There are three logically different obstacles: (i) the exact explicit-bit certificate law is false, already on division-free closed DAGs; (ii) restricting to Boolean central bits or independent native proof tags yields existing problems, not new independent open continents; (iii) removing those restrictions requires a new, semantically correct bridge, which this round does not supply. A polynomial dimension upper bound does not bound exact bit height; conversely, an output-size obstruction does not rule out a polynomial-size compressed, modular or interactive certificate, nor a polynomial-time decision algorithm. Noncommutative rational DAG RIT remains separate from its formula restriction and from unrestricted EF proof length.

The [primary-source firewall](firewall.md) records both earlier results and late-2026 claim collisions, including Ran Raz's division-free circuit result and Grochow's PIT/IPS-to-Cook–Reckhow equivalence. [Six-gate audit](six-gate-audit.md) records the NO-GO decision. No two independent firewall-clean open pillars have been established here.

**Next single research direction (Campaign XXII, preliminary only):** compressed group-word separation certificates in finitely presented residually finite groups, measured by actual finite-quotient bit descriptions and native verifier complexity, not uncompressed word length or merely the order of a quotient. This tests a different structural link, geometric group theory vs certificate complexity. First screen residual-finiteness growth, compressed word problems, effective finite-quotient separability and Dehn-function comparators; seek a counterexample or sharp genuine mixed law before adding any target. This is a proposed crucible, not a priority claim.
