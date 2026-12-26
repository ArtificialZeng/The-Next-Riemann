# Finite-Relational Second-Order Law (FRSL)

**Proposed 26 December 2026 UTC; SSS-scale target, screened S* candidate only.** This is not a new name for Shannon capacity or asymptotic subrank. The proposed law is a single uniform **second-order bound** on convergence for all finite coordinatewise relational codes, without any degeneracy or structural certificate assumption. It is unproved.

[Round II overview](README.md) · [Adversarial screening](audit.md)

## 1. The conjecture

Fix a finite alphabet A, |A|=m≥2, arity r≥2, and an arbitrary relation R⊆A^r containing every diagonal tuple (a,…,a). No permutation symmetry or algebraic hypothesis is imposed. Coordinatewise product R^{×n} is a relation on r words of length n. Let

$$
a_n(R)=\max\{|S|:S\subseteq A^n,\ R^{\times n}\cap S^r=\operatorname{diag}(S)\},
\qquad C_R=\sup_{n\ge1}a_n(R)^{1/n}.
$$

The diagonal means the r words are all identical. The code property forbids **all** non-diagonal ordered r-tuples, including some repeated words. Cartesian products of codes are codes: a non-diagonal tuple of concatenated words has a non-diagonal tuple in at least one block, excluded by that block's code. Thus a_{n+k}≥a_na_k, 1≤a_n≤m^n, and Fekete gives a_n^{1/n}→C_R.

> **Conjecture (FRSL).** There exists an absolute positive integer K, independent of m,r,R,n, so that
>
> $$
> a_n(R)\ge\frac{C_R^n}{(n+1)^{(m^r)^K}}
> \qquad\text{for all admissible }R,n.
> $$
>
> Equivalently, the logarithmic finite-block defect is at most (m^r)^K log(n+1). The dependence is on the *dense* description size m^r, not succinct encodings. No finite attainment or exact formula for C_R is postulated.

There is a crucial nested research hierarchy: for a fixed R, merely polynomial loss with R-dependent exponent is already open in general; a uniform recursive modulus for approximation is a weaker effective target, and the proposed explicit polynomial-in-description exponent is much stronger.

## 2. Unconditional reduction atlas

### A. Zero-error communication and graph theory

For a finite simple graph G on A, take R={(a,b): a=b or {a,b}∈E(G)}. Two words are related exactly when they are identical or adjacent in the strong graph power. Therefore a_n(R)=α(G^{⊠n}) and C_R=Θ(G), the classical Shannon capacity.

For a directed reflexive relation the same formulation is the corresponding Sperner-type capacity with the specified ordered-tuple convention. No claim is made about entanglement-assisted Shannon capacities, which require different witnesses.

### B. Additive combinatorics

Take A=F₃ and R={(x,y,z): x+y+z=0}. The diagonal belongs to R; if an admissible triple has two equal entries, their sum equation forces the third equal. Thus independent sets for R^{×n} are exactly cap sets in F₃^n. FRSL proves a polynomial-loss approach to the true cap-set exponential growth constant and its effective approximation, not its numerical value.

The same construction treats 3-term progression-free sets over F_p for odd primes using x−2y+z=0, and other homogeneous linear configurations with diagonals satisfying the equations. For corner conventions allowing some coincident projections, choose the relation that encodes the entire corner and treats diagonal tuples as trivial; no arbitrary geometric pattern is claimed without the exact reduction.

### C. Algebraic complexity and tensors with fixed support

Let E⊆A₁×⋯×A_r be a nonempty tensor support (a finite r-partite r-uniform hypergraph). Take alphabet A=E. Define R(e₁,…,e_r) iff the cross tuple ((e₁)_1,…,(e_r)_r) belongs to E. The diagonal always belongs to R.

At length n the alphabet words correspond bijectively to edges of the grouped support E^{×n}. We prove exact equality of a_n(R) with the largest induced matching in that support. If two selected distinct edges share their j-th projected vertex, replacing the j-th occurrence in a diagonal tuple by the second edge yields a non-diagonal R-tuple, a contradiction. Thus selected edges have disjoint projected vertices in each part. Any additional support edge on the selected vertex sets corresponds to a non-diagonal selection of edge-words, also forbidden. Conversely an induced matching has distinct projections and no extra cross edge, so its selected edge-words are independent. This is precisely fixed-basis asymptotic monomial subrank (assuming all support coefficients nonzero; their values may be scaled on the diagonal).

Consequently FRSL would make the growth exponent of induced matchings in every finite product hypergraph computable and give a polynomial finite-block loss, including tensor extraction models in algebraic complexity. **It does not imply computability of arbitrary linear subrank of a tensor, ordinary tensor rank, or the matrix multiplication exponent.** The graph/cap-set/corner/tensor bridge is an established research area; the exact simple edge-alphabet reduction is given to clarify conventions, not claimed as a discovery of the topic. See [Christandl–Fawzi–Ta–Zuiddam, ITCS 2022](https://arxiv.org/abs/2111.08262).

### D. Effective consequences and why the increase is stronger than just computability

For every rational ε>0, choose n effectively with (m^r)^K log₂(n+1)/n≤ε. Exhaustive search computes the integer a_n and hence a certified interval of width ε for log₂ C_R, uniform over finite relations:

$$
\frac{\log_2 a_n}n\ \le\log_2 C_R\ \le\frac{\log_2 a_n}n+\frac{(m^r)^K\log_2(n+1)}n.
$$

An absolute K, even without a known value, would imply the existence of a uniform algorithm with K built in. The brute-force algorithm is enormous, not polynomial-time. For constant accuracy, one may choose n polynomial in the dense description size, up to logarithmic factors; this gives an elementary bound on the resulting exhaustive search. No symbolic formula or exact comparison to a threshold follows.

Conversely, if C_R is uniformly computable as a real to arbitrary precision then some recursive finite-block modulus exists. For each fixed m,r there are finitely many R. Approximate each log C_R, search for a block witnessing the appropriate lower bound (Fekete ensures termination), then take a common block length using lcm and concatenation. Repeating blocks plus bounded remainder gives an eventual all-length modulus. This does not give logarithmic loss or polynomial dependence. Thus FRSL is a true quantitative strengthening of a known computability frontier, not merely rephrasing it.

## 3. Adversarial and exact mathematical checks

### Partial theorem: degenerations give polynomial cost

Suppose there are integer weights w_j:A→Z such that Σ_j w_j(a)=0 for every a and Σ_j w_j(e_j)>0 for each non-diagonal (e_1,…,e_r)∈R. Use one common empirical type in A^n for every codeword. For an admissible tuple, the total charge summed over coordinates equals Σ_a count(a)Σ_j w_j(a)=0. Nonnegative coordinate charges then force every coordinate diagonal. The largest type class has size at least m^n/(n+1)^m, and hence C_R=m and logarithmic defect. The proof also applies after grouping a fixed block if a maximizing-capacity alphabet there admits this degeneration. This is the standard degeneration argument, notably [Christandl et al., Theorem 23 and Remark 27](https://arxiv.org/abs/2111.08262); it is not a new theorem claimed by the proposal. The challenge is to remove that structural condition.

### Unconditional obstruction to sublogarithmic defect

Let A={0,1}, R={(0,0),(0,1),(1,1)}. Then related binary words are comparable in the Boolean product order, and independent means antichain. Sperner's theorem gives

$$
a_n=\binom n{\lfloor n/2\rfloor}=\Theta(2^n/\sqrt n),\qquad C_R=2.
$$

Thus a bounded multiplicative loss, or a uniform o(log n) logarithmic defect, is false even for a two-letter directed relation. This is a classical exact boundary.

A genuinely algebraic test: W-support E={(1,0,0),(0,1,0),(0,0,1)}. Its edges in E^{×n} are triples of sets forming a partition of [n]. Every induced matching has distinct projected sets in each mode. Assign to each selected triple one part of size at most n/3. Counting in the assigned mode gives

$$
a_n\le 3\sum_{j\le n/3}\binom nj=O(2^{n h_2(1/3)}n^{-1/2}).
$$

The classical tight-support/Strassen hashing construction gives C_R=2^{h_2(1/3)} (see [asymptotic tensor theory](https://arxiv.org/abs/1609.07476)). The usual progression-free hashing lower bound can incur exp(−O(√n)) loss, not a proved necessary loss. The W matching is a serious first open test: prove a polynomial lower or exhibit a superpolynomial deficit. Present-day upper bounds on progression-free sets do not by themselves bound arbitrary W matchings from above; the construction only goes one way.

### Why all standard shortcuts fail

Supermultiplicativity and integrality alone are far too weak. For n≥1 the positive integers b_n=2^{n−⌈√n⌉} satisfy b_{n+k}≥b_nb_k by subadditivity of the ceiling of √n. The root limit is 2 but the base-two logarithmic defect is exactly ⌈√n⌉. This is not known to come from a finite relation; it pinpoints what a proof must exploit.

[Alon–Lubetzky (2006)](https://arxiv.org/abs/cs/0608021) show that fixed prefixes of graph-power independence numbers can mislead. [Chen et al. (15 December 2026)](https://arxiv.org/html/2612.24294v1) report matching short prefixes and Lovász numbers despite nearly square-root-in-order capacity separation, arbitrarily prescribed attainment-length monoids, and families with polynomial loss of arbitrary order (for growing graph size). These do not refute a polynomial exponent depending on the description size; they rule out much simpler fixed-prefix, finite-attainment and size-independent-exponent formulations. [Goel, December 2026 preprint](https://hexagonmath.org/pdf/2612.07224v1) reports undecidable finite attainment even for known integer capacity with very small relative deficit; exact attainment and approximate convergence are separate.

The direct falsifier is a **single finite relation** with a_n/C_R^n eventually smaller than every inverse polynomial along a subsequence. Even without such a relation, a family for which no absolute K works would refute the specified uniform polynomial-description bound. The focused search did not establish either. It would be irresponsible to infer truth merely from small cases.

## 4. Grade and research route

This is the strongest **positive universal-law** nominee of this round. It sits at the common finite-block obstacle underlying communication codes, additive patterns and tensor extraction. The conjecture aims at SSS-scale usefulness; current internal screening is **S***, not an SSS admission or independent proof. A major breakthrough would be a new structural theorem producing an inverse-polynomial fraction of asymptotic capacity across finite relations, or a counterexample revealing an intrinsic superpolynomial complexity of finite-to-infinite passage.

Priority: first attack the W support and small non-degenerate relational alphabets; audit the 2026 graph capacity constructions for unbounded loss with a fixed alphabet; then establish or refute a uniform effective approximation modulus. Do not merely enumerate further small graphs or claim these computations validate the conjecture.
