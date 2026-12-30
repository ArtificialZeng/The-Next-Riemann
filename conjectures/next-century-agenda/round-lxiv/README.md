# Round LXIV — QLPE exponent firewall and kernel-verified complexity consequences

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

**Outcome A: no direct counterexample to the exact frozen QLPE located; all requested conditional implication and constructive sanity suites verified.** Baseline a0227a7147502613df743cff2f381de4e8f7d1d2; all six existing Lean proof/specification modules remain byte-identical. The new [QLPEImplications.lean](../../../lean4_challenge/NextRiemannChallenge/QLPEImplications.lean) is a formalization of precise consequences of QLPE and unconditional circuit identities, not a proof of QLPE. The exact source screen is [firewall.md](firewall.md).

## 1. Counterexample-first: the post-Zhang exponent boundary

Let μ(k) be the least constant-free division-free gate count of a nonzero integer multiple of k!. The sign is immaterial, at a constant gate overhead if needed. Gate count means an arithmetic DAG with wire reuse, not formula length, bit complexity of its enormous output, or a gate charged one unit for an arbitrary integer constant.

The exact frozen QLPE states that for every ε>0 there is Cε>0 such that for every nonzero size-s integer SLP output and every real X≥2, X≥exp(Cε(log(s+2))^(2+ε)) implies that at most half the primes in [X,2X] divide the output. Larger threshold exponent β makes an escape statement weaker. Its inverse factorial-complexity lower exponent is 1/β.

Primary sources (claims screened, not independently proved here):

| Construction | Claimed upper bound on μ(k) | Consequence for fixed escape exponents β |
|---|---|---|
| Zhang [2610.28338v2](https://arxiv.org/html/2610.28338v2), October 2026 | exp(O((log k)^(2/3)(log log k)^(1/3))) | If the proof holds, refutes any β<3/2 |
| Zhang [2610.36588v1](https://arxiv.org/html/2610.36588v1), Theorem A | exp(Oδ(sqrt(log k log log k))) under a fixed zero-free strip for ζ | If the proof and strip hold, refutes any β<2 |
| Frozen QLPE | **Lower** bound exp(cε(log k)^(1/(2+ε)))−2 | Compatible with both upper bounds |

To verify the direction rather than compare informal exponent names, put L=log k and X=k/2. Every prime in the real interval [X,2X] divides every nonzero multiple of k!, and the window is nonempty by Bertrand. In the fixed-strip case log(s+2)=O(sqrt(L log L)). For β<2, (log(s+2))^β/L=O(L^(β/2−1)(log L)^(β/2)) tends to zero. Thus any putative escape threshold with that β and any fixed C would eventually apply to this all-divisor window, a contradiction. In the unconditional Zhang bound the corresponding ratio is O(L^(2β/3−1)(log L)^(β/3)), tending to zero for β<3/2.

At β=2 the conditional upper bound gives only O(L log L) for the squared logarithm of the circuit size. It does not ensure the escape threshold is below k/2. In particular it does not refute β=2, much less β=2+ε. The extra log log term matters. If the gln RH claim were accepted it would supply Zhang's fixed-strip premise (δ=1/2), not the universal upper density bound required by QLPE. This is an obstruction to smaller exponents, not proof of the exact critical exponent. No theorem here proves that exponent 2 or 2+ε suffices.

The firewall separately covers Strassen, Cheng, Markström, Shub–Smale, cyclotomic and multiplicative-order examples, Chebyshev/Lucas and genus-two/elliptic constructions, and the December gln/OpenAI/FC search. Basic factorial complexity and integer identity testing have longstanding literature; no first-formalization or world-first novelty claim is made.

## 2. Exact inverse law and genuine factorial/primorial/LCM lower bounds

The kernel proves that the finite Mathlib dyadicPrimes set enumerates exactly the primes of the closed real interval, and is nonempty for every real X≥2: apply Bertrand at floor X, since a prime p>floor X is at least X, and p≤2 floor X≤2X.

The strict majority condition is necessary. The finite witness X=2, N=2 has exactly one of the two primes {2,3} dividing N. Equality is permitted by the frozen conjecture, so it must not be silently treated as a violation.

The exact theorem qlpe_inverse_threshold gives, under QLPE, for nonzero integer SLP output divisible by strictly more than half the primes in a real dyadic window X≥2,

\[
 \exp((\log X/C)^{1/(2+\varepsilon)})<s+2.
\]

This is proved by contraposition of the frozen threshold, applying the logarithm, positive real power and exponential with every direction checked. It is not an asymptotic approximation. Nonemptiness allows all-prime coverage to imply strict majority.

For n≥4 put X=floor(n/2). Every prime in the window divides each of the native factorial, primorial and Nat.lcmUpto n, the latter defined in Mathlib as (Finset.Icc 1 n).lcm id. Divisibility transfers to a nonzero multiple by transitivity. The theorem qlpe_factorial_primorial_lcm_lower proves a single common c>0 for all three:

\[
 \exp(c(\log\lfloor n/2\rfloor)^{1/(2+\varepsilon)})<s+2.
\]

The three separate inverse theorems also use the exact real n/2, giving a slightly stronger endpoint. The conclusion holds for every n≥4, not merely along a subsequence or at some large n. The coefficient is c=C^(-1/(2+ε)). The checked qlpe_ultimate_cover_superpolylog strengthens the older superpolylogarithmic lower to s>K(log n)^d eventually for every real K,d for all three covering integers. In particular it supplies the ultimate factorial-complexity consequence, where a nonzero multiple rather than factorial itself is the crucial quantifier.

## 3. Unconditional wire-reuse synthesis and growth

The native frozen IntSLP starts with the sole register 1. The new signed binary synthesis constructs zero as 1−1, folds the Mathlib binary bits from the most significant end, uses one doubling and at most one addition of register zero per bit, and appends two gates for negation when needed. No arbitrary integers are free input registers. The kernel proves exact evaluation, size ≤2 Nat.size(n)+1 for natural n and ≤2 Nat.size(|z|)+3 for signed z. It also proves the real logarithmic bound

\[
 s\le 5+2\log(|z|+2)/\log 2 .
\]

Every intermediate register of a size-s integer SLP has absolute value at most 2^(2^s), hence so does the output. The induction bounds each sum/difference by twice the previous bound, and each product by its square, including zero and negative values. The exact tight-in-order frozen repeated-squaring witness demonstrates that enormous bit length is routine with a short DAG.

The new factorialSLPTrace n uses exactly 2n gates to compute (n+1)!, reusing an explicitly maintained counter and the previous product. Thus n! itself is computable with at most 2n gates. The proof certifies both register identities, not merely the existence of a mathematical product.

For a stronger prime-rich size witness, fermatProductSLP k takes k+2 gates and computes 2^(2^k)−1. The exact integer identity with the product of the first k Fermat factors is proved by induction; each factor divides the circuit output. At k=4 the six-gate DAG computes 65535 and captures the four genuine primes 3,5,17,257 (all four primality and divisibility assertions are kernel-checked). These factors need not occupy a common large dyadic window. More generally the firewall's multiplicative-order and primitive-divisor attacks show why total distinct-factor counts are not a substitute for a uniform dyadic density law.

The magnitude bound alone gives only divisor-count ≤log(|N|)/log X=O(2^s/log X) for a nonzero N and X>1. Since the dyadic prime count is asymptotically order X/log X, the resulting density bound is O(2^s/X). At quasipolynomial X=exp(C(log(s+2))^(2+ε)) it is vacuous for growing s. No bit-length-only argument of that form proves QLPE.

## 4. Polynomial SLPs: exact consecutive-root bridge

IntPolySLP s is a genuinely wire-reusing polynomial DAG: initial registers are 1 and X, a gate appends the sum, difference or product of two earlier indexed registers, and the last register is the output. The size is exactly the number of arithmetic gates; neither input register is charged. The native degree of every register is ≤2^s, and repeated squaring of X attains that bound.

Monic linear-factor division is over Polynomial ℤ. Vanishing at every integer i∈{1,...,n} implies divisibility by the product of the n monic factors X−i (pairwise nonassociate distinct prime factors). Upon evaluating at any integer t, the product of consecutive factors is divisible by n!, by Mathlib's factorial_coe_dvd_prod and reversal of the consecutive product. This establishes n!∣P(t) for **all integer t**, including negative inputs and t within the root set.

Counterexample to a naive reduction: the nonzero five-gate polynomial X(X−1)(X−2) vanishes at all of 0,1,2. A program with the one-root promise (root at 1) can therefore evaluate to zero at either 0 or n+1. The exact DAG and its nonzero and evaluation assertions are checked. Zero is excluded by QLPE, so guessing one evaluation is invalid.

Instead the native polynomial root-count theorem gives n≤deg P≤2^s for nonzero P, and an integer t with n<t≤n+deg P+1 and P(t)≠0. In particular t<2^(s+2). Natural binary synthesis uses ≤2s+5 gates for t, and the exact append-specialization theorem maps 1 to register 0, X to the seed's last register, and subsequent polynomial gate outputs to distinct appended integer registers. It proves equality of every mapped register and final evaluation in IntSLP. No gate is duplicated as a formula tree.

Consequently intPolySLP_factorial_multiple_witness constructs a nonzero multiple of n! in ≤3s+5 gates. This is an existential circuit reduction and does not assert an efficient search for the evaluation t. The factor-4 linear overhead is absorbed by halving the positive constant in the stretched exponential for sufficiently large n. The checked result qlpe_consecutive_root_polyslp_lower is, for every ε>0 and sufficiently large n,

\[
 \exp(c(\log\lfloor n/2\rfloor)^{1/(2+\varepsilon)})<s+2
\]

for every nonzero size-s polynomial SLP vanishing at 1,...,n. The explicit asymptotic lemma and qlpe_consecutive_root_polyslp_superpolylog give s>K(log n)^d for every real K,d eventually. This is an ultimate/consecutive-root Shub–Smale implication, not the full arbitrary-distinct-integer-roots τ-conjecture.

## 5. Deterministic quasipolynomial small-prime witness

The theorem qlpe_small_prime_witness increases the threshold constant C if needed to make X=exp(C(log(s+2))^(2+ε)) at least 2 even for size zero. The frozen inequality then proves that at least half the window primes fail to divide the given nonzero output, and supplies a prime p with X≤p≤2X and p∤N. No probabilistic sampling or distribution of circuits is assumed.

The formal qlpe_modular_zero_test is an if-and-only-if criterion: a frozen SLP has output zero exactly when all primes up to 2X have zero modular output. IntSLP.modRegisters evaluates the very same indexed DAG in Mathlib ZMod p; a proved cast identity on **every register** establishes that its last register vanishes iff p divides the original integer value. This is native modular semantics, not an opaque identity-testing oracle.

Classical complexity accounting: enumerate candidate moduli/primes up to a computable integer quasipolynomial upper envelope and evaluate the DAG once topologically with stored residues for each modulus. For example fix ε=1; a suitably large integer A and L=ceil(log₂(s+2)) give envelope 2^(A L³), avoiding any need to compute a conjectural real C or noninteger power in the algorithm. Trial division suffices for deterministic primality testing within that time scale (or primality testing can be dispensed with by checking all moduli). Each stored residue uses polylog(s) bits at this envelope, and each modular arithmetic gate has polynomial bit cost. Thus the existence of a deterministic exp(O(log³(s+2))) integer ACIT algorithm follows conditionally. Its integer cutoff coefficient is existential from QLPE and can be fixed in the algorithm; no effective numerical value is claimed. The kernel proof certifies the witness and exact modular correctness, not a separate TM running-time theorem. This does not assert general commutative polynomial PIT in polynomial time, nor any unconditional complexity-class separation.

## 6. Verification and open boundary

The package contains the exact inverse threshold, nonvacuity and half-equality tests, all three covering-integer lower bounds, binary synthesis and register magnitude proofs, factorial and Fermat constructions, genuine polynomial DAG and specialization, all-integer factorial divisibility, consecutive-root lower bounds, and native modular prime-witness equivalence. The QLPE hypothesis remains the only conjectural input to the conditional lower bounds and identity-test criterion. Constructive and arithmetic sanity lemmas are unconditional. See [verification.txt](verification.txt) for verbatim kernel output.

- New QLPE proof module: 1,054 physical lines, 72 named theorems.
- Fresh Linux x86_64 build on Lean 4.37.1 / Mathlib v4.37.1: 6,901 jobs, zero warnings and zero errors.
- All 319 named theorem audits pass (52 core + 89 QuantumPCP + 50 PolyUFZTF + 56 Schinzel + 72 QLPE), each within {propext, Classical.choice, Quot.sound}.
- All 14 SHA256 manifest entries pass; exact source hashes of all six frozen modules match.
