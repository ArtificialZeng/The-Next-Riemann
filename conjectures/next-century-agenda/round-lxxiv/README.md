# Round LXXIV — Campaign XXIII Phase 1: compressed simultaneous conjugacy

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: NO-GO / SUBSUMED (Gates 4–5), with an exact local–global obstruction.** The selected non-strawman simultaneous rational GL-orbit density law survives elementary counterexamples, yet is **equivalent to frozen QLPE** even when both tuples are pairwise distinct, every matching pair is individually rationally conjugate, and no single conjugator exists. The stronger integral-congruence route fails unconditionally on explicit SL3 examples. No SSS+ seat is nominated. Neither QLPE nor general conjugacy separability is resolved.

Parent: `8c365b069cd1e450ef293d8a7bcb8451748e8869`. All 27 inherited Lean modules, historical files, root README and license remain frozen. See [CampaignXXIIIPhaseOne.lean](../../../lean4_challenge/NextRiemannChallenge/CampaignXXIIIPhaseOne.lean), [dated firewall and mandatory pre-screen](firewall.md), [six-gate audit](six-gate-audit.md).

## 1. Actual local-global and permutation calibrations

### 1.1 Integral and congruence orbits are different

The literal integer matrices

    A = [[4,15],[1,4]],   B = [[3,7],[2,5]]

have trace 8 and determinant 1. Every integral intertwiner AC=CB has form

    C = [[2v-u,v+7u],[u,v]],
    det C = 2v²-2uv-7u².

At modulus 5 this determinant lies in {0,2,3}, so cannot be ±1. `local_pair_no_integral_unit` proves that there is no GL2(Z) conjugator. The specialization u=0,v=1 gives determinant 2 and a rational conjugator. For every positive integer N, write N=2^k u with u odd and choose v=1. The absolute determinant 7u²+2u−2 is odd and coprime to every odd prime dividing N, hence coprime to N. `local_pair_every_modulus` proves an actual GL2(ZMod N) unit intertwiner for **every N>0**. This is GL2 local, not SL2 local (indeed determinant one fails at modulus 5). The external Stebe/Funar examples with determinant-one local conjugators are credited separately.

### 1.2 A stronger native SL3 obstruction

Embed into the actual determinant-one matrices A3=A⊕1 and B3=B⊕1. Any integer intertwiner has zero off-diagonal blocks: the corresponding linear equations use A−I/B−I with nonzero determinant −6; the entry equations are proved explicitly in Lean. A globally invertible 3×3 intertwiner would then give an invertible 2×2 block, contradiction.

Locally, any unit GL2 conjugator C extends by adjoining the scalar det(C)⁻¹, making a determinant-one 3×3 conjugator. The module proves:

- `local_block_pair_no_integral_unit`: no GL3(Z) intertwiner.
- `local_block_SL_no_integral_conjugator`: actual native SL3(Z) nonconjugacy.
- `local_block_SL_conjugacy_rational`: conjugate in actual SL3(Q).
- `local_block_SL_all_reductions_conjugate`: conjugate after actual Mathlib reduction into SL3(ZMod N) for **every positive modulus N**, not just prime N.
- `local_block_factored_quotient_blind`: every group homomorphism factoring through such a congruence reduction is blind to this pair.

The classical Bass–Milnor–Serre CSP (external cited theorem; not re-formalized) with surjectivity of congruence reductions for SL3(Z) implies the familiar non-conjugacy-separability consequence. This is a source-based deduction, not a claim that the new module implements an unproved arithmetic theorem. SL2(Z) is conjugacy separable via arbitrary finite quotients, but naive congruence-only separation is false. The selected field-level candidate deliberately excludes rationally conjugate examples, so this is a *pre-screen*, not a strawman refutation of the selected law.

### 1.3 Simultaneous quotient geometry is not componentwise

The actual GroupSLP words (x,y) and (x,zyz⁻¹) in FreeGroup(Fin 3) have componentwise conjugate entries and the same images under every abelian homomorphism. Under the fixed S4 assignment x=(01), y=(23), z=(13), the first pair commutes but the second does not. `permTuple_no_common`, `freeTuple_no_common`, and `freeTuple_all_abelian_homs` prove the obstruction using the genuine frozen GroupSLP evaluation. `permTupleQuotient_surjective` verifies S4 is actually a finite quotient, by 24 explicit words, not a guessed abstract homomorphism. Native `commonConj_map` and `commonConj_obstruction` prove arbitrary homomorphism soundness.

The succinct permutation certificate uses only generator images (n permutations on m points), never a full quotient Cayley table. The canonical binary permutation table is injective and has at most (2·m.size+1)+n·m·(2·m.size+1) bits, including the dimension header. Thus the quotient metric is polynomial in permutation degree, separate from order of the quotient. Classical free/hyperbolic polynomial compressed conjugacy decision is already known; this calibration alone is not a new complexity pillar.

## 2. Selected candidate — RationalOrbitEscape

Fix d,n, an integer SL_d generator tuple env and ε>0. A shared s-gate GroupSLP on env and two index functions u,v:Fin t→Fin s give ordered t-tuples A,B, t≥2, as actual matrices. Require that over Q, A and B are each injective tuples and each A_i is individually GL_d(Q)-conjugate to B_i, but they are **not simultaneously GL_d(Q)-conjugate**. Conjugators are units, not determinant exactly one: `MatrixTupleConj A B` means ∃ T, IsUnit(det T) and ∀ i, A_i T=T B_i, with literal equivalence to a Mathlib matrix unit (`matrixTupleConj_iff_units`). For Q and F_p, this is exactly invertibility. Over Z it means determinant ±1, not merely nonzero.

The single law says there exists C>0 (depending only on fixed data and ε) such that in every closed real dyadic interval [X,2X], X≥2, with

    X ≥ exp(C(log(s+t+2))^(2+ε)),

at least half of its primes still have no common invertible intertwiner over F_p. The tuple length t is charged. The standard congruence homomorphism of frozen LXXIII reduces simultaneously every selected register. The certificate is one binary prime p and actual fixed-dimensional matrices; use the frozen canonical prime tape. No exponentially long exact numerals, expanded words, large quotient tables, or prescribed common prime for all programs.

The question is plausible beyond simple coordinate differences because the witness must certify nonexistence of **one common matrix** in the full field orbit problem. It survives local-genus traps by excluding rationally conjugate tuples. The anti-subsumption test is now decisive.

## 3. New constructive transfer: fraction-free kernel certificate and integer lifting

Set N=d². Flatten the matrix unknown T to a vector x in Fin N. The actual integer row `interRow` of A_iT−TB_i has entries

    M_(i,a,b),(j,k) = [k=b] A_i(a,j) − [j=a] B_i(k,b).

`interRow_dot`, `interRows_length`, `interRows_kernel_iff` prove exact entrywise equivalence over every commutative coefficient ring after integer casting. There are exactly t d² rows. No rank assumption is imposed.

### 3.1 Row update without divisions, minors or determinant expansion

For a row list L, maintain a nonzero integer D and N×N integer K satisfying:

    for every a in L: a K = 0;
    for every commutative ring R, every x with L_R x=0: K_R x=D_R x.

Initialize D=1,K=I. Add a new row a. Set v=aK. If v=0, nothing changes. Otherwise choose j with v_j≠0 and put

    K'_(ik) = v_j K_(ik) − K_(ij) v_k,
    D' = v_j D.

The new row annihilates K' by v_j v_k−v_j v_k=0; all old equations remain annihilated. If x solves the expanded system over R, then v_R x=a_R K_R x=D_R a_R x=0; hence K'_R x=D'_R x. D' remains nonzero over Z. The identity stays valid even at bad characteristics where D'=0. `kernelCert_cons_pivot`, `kernelCert_exists`, and `bank_kernelCert` verify the full induction, no black-box maximal-rank theorem.

### 3.2 Exact integral lift rather than finite-grid polynomial reasoning

For a prime p∤D, suppose x represents an invertible common F_p intertwiner. Choose ordinary integer representatives w of each coordinate x_i. Let y=Kw over Z. The integral annihilation ensures y solves all integer equations. Rational nonconjugacy implies det(reshape y)=0 over Z: otherwise it is an invertible rational intertwiner. Reduction gives y_R=K_R x=D_R x. Thus

    0 = det(reshape y mod p) = D^d det(T).

Because D≠0 modulo p, det(T)=0, contradiction. `kernelCert_image_mod` and `kernelCert_nonconjugacy_transfer` prove this rigorously for all primes p∤D, including small primes. In particular we need neither a symbolic determinant identity over finite fields nor a false assumption that polynomial values on a small field uniquely identify its coefficients. This is an unconditional all-but-finitely-many-primes transfer from rational nonconjugacy.

### 3.3 Exact shared scalar resource accounting

Carry the inverse-aware bank of LXXIII. Fixed initial generator entries, their inverses and identity contribute k gates once. The complete s-gate group circuit takes at most k+2d²(2d+1)s scalar gates. Add one zero and at most one subtraction per entry of each row. The new pivot update needs at most N dot products costing 2N+1 each, N² entries each costing 2 multiplications + 1 subtraction, and one multiplication for D. Hence the exact per-row budget

    P(N)=N(2N+1)+3N²+1.

`orbit_scalar_certificate` produces a nonzero actual IntSLP output w=D with size

    l ≤ k+2d²(2d+1)s+2+(t d²)(d²+P(d²)),

such that each prime not dividing w separates the entire field orbit. This is affine in s+t for fixed dimension/generator tuple. Choice of j is proof-side existence; no explicit expanded integer input or enumerated matrix table. QLPE gives the half-good primes with exact transported 2+ε exponent by frozen `gate_threshold_transport`. `qlpe_implies_rationalOrbitEscape` proves the forward implication **even though it does not need the extra individual-conjugacy or tuple-injectivity assumptions**.

`rational_orbit_some_prime` supplies a separating prime unconditionally, without small-prime density. `qlpe_rational_orbit_common_prime` uses the half bound and Bertrand to give a genuine witness in every eligible real dyadic interval.

## 4. Strict simultaneous reverse bridge — no duplicate or identity wrapper

Use frozen fixed three-generator SL3 embedding. Extend any nonzero s-gate IntSLP with three scalar operations to retain 1, 2 and 2+a², where a is its output. The resulting single group DAG uses exactly 5+9(s+3)=32+9s gates. In any field R let E(b)=I+b e12. The two selected pairs are

    A=(E(1),E(2)),    B=(E(1),E(2+a²)).

Over Q both tuples are pairwise distinct since a²≥0, and every corresponding component is individually similar: for nonzero b,c the diagonal (b,c,1) is an actual invertible intertwiner between E(b),E(c). But A_2=A_1², so any common conjugator forces B_2=B_1², hence a²=0. Over **every field** this proves

    MatrixTupleConj A B <-> a=0.

The converse is immediate by identity conjugator. This is the genuine simultaneous relation across distinct entries, with no single nonidentity-vs-identity query. In prime characteristic the exact condition becomes p|a, and over Q a≠0 proves nonconjugacy. `orbitGroupProgram_A`, `orbitGroupProgram_B`, and `orbitPair_conj_iff` certify all concrete arithmetic and tuple predicates. The charged resource is 32+9s+2≤34(s+1); exact threshold transport preserves exponent and half fraction. Applying the selected law yields the frozen QLPE nondivisor inequality, and therefore the precise kernel theorem:

    theorem rationalOrbitEscape_iff_qlpe :
        RationalOrbitEscape ↔ QLPE

This is a genuinely quantified-orbit collapse, not a proof of QLPE or a trivial explicit size blowup.

## 5. Scope and adjudication

For fixed d, a candidate prime is succinct in log p. Ordinary finite-field linear elimination computes the intertwiner subspace; existence of an invertible matrix can be checked by a constant-dimensional determinant polynomial (e.g. grid {0,…,d} for p>d; small p finite). We do not claim to have compiled that generic polynomial-time verifier into FinTM2, nor proved a new arbitrary native propositional proof system. The bridge is through the literal frozen arithmetic and group SLPs. No generic integral orbit/conjugacy-separability law or proof compression implication follows.

Both the congruence local-global route (explicit SL3 countermodel) and rational orbit-density route (exact QLPE equivalence) are now exhausted as nomination candidates. The previously screened HLS/CWP and ordinary ConjRF results are separate. Retire this linear/group-quotient corridor as an SSS+ nomination route; the results do not settle every new conjugacy-related question.

**Single recommended Campaign XXIV frontier (radically distinct, preliminary):** quantum Hamiltonian spectral gap × local-to-global quantum marginal/extension rigidity, anchored to frozen QuantumPCP.lean. Investigate a structurally restricted, genuine noncommuting local-density consistency law that links finite local data to global frustration energy without pretending arbitrary locally consistent marginals have a global state. Pre-screen quantum marginal QMA-completeness, monogamy/fractional-frustration counterexamples, quantum PCP/NLTS/qLTC and known commuting/Markov consistency theorems before choosing one precise candidate. Do not nominate another seat based on known hardness or elementary monogamy alone.
