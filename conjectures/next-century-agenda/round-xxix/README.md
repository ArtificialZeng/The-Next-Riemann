# Round XXIX — Campaign II / Phase 1: Complexity–geometry

**New architecture nominee: Circuit–Frobenius Discrepancy Architecture (CFDA).** Original proposed research formulation (built on classical inversive generators and Artin–Schreier geometry). **Architectural target: SSS+ Campaign #2 nominee. Certified maturity: provisional Open *.** Not yet admitted to the seven-seat Master Open Flagship Portfolio. AMCA is locked; the ranking of all seven prior flagships remains unchanged.

## One law, several consequences

For a field of size $q=2^d$, mark distinct points of the projective line by rational functions with exactly one simple pole, and push uniform points on the punctured line to their absolute-trace bit vectors. The difference from uniform on $N$ bits has a canonical signed character/Frobenius transform. CFDA conjectures discrepancy at most $2^{-d^{1/4}}$ against every gate-budgeted quantum experiment of size $2^{d^{2/3}}$, uniformly for $N\le2^{\sqrt d}$. The finite-field geometry is classical; the proposed uniform high-complexity trace law is not known and must survive the public-parameter cryptanalytic firewall.

| Study | Main result | Manuscript and related files |
|---|---|---|
| Canonical architecture | Simultaneous Artin–Schreier cover, full labeled signed Frobenius transform, exact PGL2/field operations, typed deletion and collision, circuit observation norm and single core axiom | [Architecture](architecture.md) |
| Strict conditional reductions | Explicit NP geometric range outside P/poly and BQP; deterministic quasipolynomial general integer and fixed finite-field PIT; explicit finite-field VNP witness-count polynomial separation by gate-factor encoding and exact hashing | [Reductions](reductions.md) |
| Unconditional positive models | Hasse–Weil individual trace and full-range collision entropy bound; dense adaptive parity-decision trees; genuine Clifford+T multi-qubit interference with growing magic budget | [Calibration](calibration.md) |
| Unconditional barriers | Coincident-mark parity, total-variation/range-recognizer scale; sparse all-parities-tiny yet easy nonlinear distinguishers; strictly separated range/hitting vs circuit-discrepancy model properties; **distinct-pole quadratic-subfield collapse at $N=\sqrt q$** and exact general additive-coset block-quotient law | [Calibration](calibration.md) |
| Hard screening and next phase | All I–XXVIII traps, 2025–26 literature and Valiant announcements, three attack vectors, C1–C5 limitations | [Audit](phase-one-audit.md) |
| 2027–2127 map | Response curves, optimal seed/circuit exponents, nonabelian extensions, inverse observation geometry | [Century map](century-map.md) |
| Reproduction | Exact finite-field point counts, cohomological trace identities, subfield and non-subfield projection, exact Pauli matrices, witness isolation checks | [Script](verify.py), [new checks](verification.txt), [all rounds](verification-all-rounds.txt), [hash manifest](SHA256SUMS) |

## What is and is not new

The conditional Boolean and derandomization implications are classical PRG mechanisms proved explicitly here for a single geometric object. The new research focus is the concrete, PGL2-invariant, signed circuit–cohomology scaling law and its exact geometric boundaries, not the invention of pseudorandomness. Two current open pillars are counted: strong Boolean/quantum circuit lower bounds and general PIT derandomization. General VP != VNP has already been announced with formalizations in November 2026; we neither claim priority nor rely on these manuscripts. Our different, explicit finite-field polynomial witness is an additional conditional result.

The model-level non-conjunction test is rigorous, but actual logical independence and decisive non-equivalence to existing subexponential-security inverse-generator hypotheses are unproved. The user-defined SSS+ label is an architectural **target**, not a prize or theorem rating. No claim of Quantum PCP, NP != coNP, BPP=P, a solved circuit lower bound or physical phase classification is made.

Next phase must directly attack the explicit source via additive-subspace quotient structure, classical and quantum decoding, and a deep cryptographic overlap/anti-collapse audit. An actual counterexample must trigger precise repair or withdrawal, even if the implied lower bounds would be spectacular.

Reproduce with Python 3 and SymPy (exact algebraic matrices); run `python verify.py`. The finite checks are supporting identities, not a proof of CFDA.
